import Mathlib

theorem PEqualNP.Outside.L_goldbach_finite_phase_early_prefix_cost :
    let D := fun (q a n : ℕ) => (∑ k ∈ (Finset.range (n+1)).filter (fun k => k%q=a%q), ArithmeticFunction.vonMangoldt k) - (n:ℝ)/(Nat.totient q:ℝ); let J := fun (q a l u : ℕ) (β : ℝ) => 2 * Real.pi * |β| * (∑ m ∈ Finset.Ico l u, |D q a m|); let T : ℕ := 8000000000; ∀ (q a n : ℕ) (β : ℝ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → 4000000000000000000 ≤ n → |β| ≤ 105/((q:ℝ)*n) → J q a 0 T β ≤ (n:ℝ)/10^12 := by
  intro D J T q a n β hq _ _ _ hn hβ
  have hlog : Real.log ((10 : ℝ)^10) ≤ 100 := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (x := 10) (by norm_num)
    norm_num at *
    linarith
  have hΛ (k : ℕ) (hk : k < T) : ArithmeticFunction.vonMangoldt k ≤ 100 := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply le_trans _ hlog
    apply Real.log_le_log (by exact_mod_cast hpos)
    have hk' : (k : ℝ) ≤ 8000000000 := by exact_mod_cast hk.le
    linarith
  have hφ : (1 : ℝ) ≤ Nat.totient q := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q) : 1 ≤ Nat.totient q)
  -- Each residue-class prefix has at most T terms, each of weight at most 100.
  have hD (m : ℕ) (hm : m < T) : |D q a m| ≤ 100 * (T : ℝ) := by
    let s := (Finset.range (m+1)).filter (fun k => k%q = a%q)
    have hcard : s.card ≤ T := by
      have h := Finset.card_filter_le (Finset.range (m+1)) (fun k => k%q = a%q)
      exact h.trans (by simpa using hm)
    have hsum : (∑ k ∈ s, ArithmeticFunction.vonMangoldt k) ≤ 100 * (T : ℝ) := calc
      _ ≤ ∑ _k ∈ s, (100 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact hΛ k (by omega)
      _ = (s.card : ℝ) * 100 := by simp
      _ ≤ 100 * (T : ℝ) := by
        rw [mul_comm (100 : ℝ)]
        gcongr
    have hsum₀ : 0 ≤ ∑ k ∈ s, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hmean : (m : ℝ) / Nat.totient q ≤ T :=
      (div_le_self (by positivity) hφ).trans (by exact_mod_cast hm.le)
    have hmean₀ : 0 ≤ (m : ℝ) / Nat.totient q := by positivity
    change |(∑ k ∈ s, ArithmeticFunction.vonMangoldt k) - (m : ℝ) / Nat.totient q| ≤ _
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) T],
      (sub_le_self _ hmean₀).trans hsum⟩
  have hprefix : (∑ m ∈ Finset.Ico 0 T, |D q a m|) ≤ (T : ℝ) * (100 * T) := calc
    _ ≤ ∑ _m ∈ Finset.Ico 0 T, (100 * (T : ℝ)) :=
      Finset.sum_le_sum (fun m hm => hD m (Finset.mem_Ico.mp hm).2)
    _ = _ := by simp
  -- Bound the phase width at the smallest allowed denominator.
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (4000000000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hwidth : |β| ≤ 105 / (3 * (4000000000000000000 : ℝ)) := by
    refine hβ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_)
    exact mul_le_mul hq' hn' (by norm_num) (by positivity)
  change 2 * Real.pi * |β| * (∑ m ∈ Finset.Ico 0 T, |D q a m|) ≤ _
  calc
    _ ≤ 2 * 4 * (105 / (3 * (4000000000000000000 : ℝ))) * ((T : ℝ) * (100 * T)) := by
      gcongr
      exact Real.pi_lt_four.le
    _ ≤ (4000000000000000000 : ℝ) / 10^12 := by norm_num [T]
    _ ≤ _ := by gcongr
