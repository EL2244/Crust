import LowerBounds.Joint.Witness.ShortPieces

/-! # A simulator that outputs something: the error of short pieces has the order of `b`

Two signers draw pieces uniform on `0, …, n`, two keys shift the response by 0 or 1, and every attempt passes. The simulator
plays the key of shift 0. At `b = 1 / (2 (n + 1))` the premises of `ClaimShortPieces` and `ClaimOneCurious` hold with an `L¹`
error of at most `2 b`, while `ClaimShortPieces` asks for about `b / 26` at large `n`. -/

open Finset

namespace LowerBounds.Joint.Witness

/-- If a bijection that keeps the weights carries `f` to `g` off an event, their laws differ by at most twice its weight. -/
theorem costL_le {Ω X : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (f g : Ω → X) (e : Ω ≃ Ω) (he : ∀ ω, w (e ω) = w ω)
    (B : Ω → Prop) (h : ∀ ω, ¬ B ω → f ω = g (e ω)) :
    ∑ᶠ t, costL (pr w fun ω => f ω = t) (pr w fun ω => g ω = t) ≤ 2 * pr w B := by
  classical
  have hg : ∀ t, (pr w fun ω => g ω = t) = pr w fun ω => g (e ω) = t := fun t => by
    unfold pr; rw [← e.sum_comp]; simp only [he]
  simp only [hg]
  rw [finsum_eq_sum_of_support_subset (s := univ.image f ∪ univ.image (g ∘ e)) _ fun t ht => ?_]
  · have one : ∀ (k : Ω → X) (s : Finset X), (∀ ω, k ω ∈ s) →
        ∑ t ∈ s, ∑ ω, (if B ω ∧ k ω = t then w ω else 0) = pr w B := fun k s hs => by
      rw [sum_comm]; unfold pr
      refine sum_congr rfl fun ω _ => ?_
      by_cases hB : B ω <;> simp [hB, hs ω]
    calc _ ≤ ∑ t ∈ univ.image f ∪ univ.image (g ∘ e), (∑ ω, (if B ω ∧ f ω = t then w ω else 0) +
          ∑ ω, (if B ω ∧ (g ∘ e) ω = t then w ω else 0)) := sum_le_sum fun t _ => by
          unfold costL pr
          rw [← sum_sub_distrib, ← sum_add_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
          by_cases hB : B ω
          · by_cases h1 : f ω = t <;> by_cases h2 : g (e ω) = t <;> simp [hB, h1, h2, abs_of_nonneg (hw ω), hw ω]
          · simp [hB, h ω hB]
      _ = 2 * pr w B := by
          rw [sum_add_distrib, one f _ fun ω => mem_union_left _ (mem_image_of_mem _ (mem_univ ω)),
            one (g ∘ e) _ fun ω => mem_union_right _ (mem_image_of_mem _ (mem_univ ω)), two_mul]
  · by_contra hn
    rw [mem_coe, mem_union, not_or] at hn
    have h1 : ∀ ω, f ω ≠ t := fun ω e' => hn.1 (e' ▸ mem_image_of_mem _ (mem_univ ω))
    have h2 : ∀ ω, g (e ω) ≠ t := fun ω e' => hn.2 (e' ▸ mem_image_of_mem (g ∘ e) (mem_univ ω))
    exact ht (by simp [costL, pr, h1, h2])

/-- A value bounded by `c` has tails with any proxy of at least `c² v²`. -/
theorem tails_of_bound {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : IsProb w) (X : Ω → Fin 1 → ℝ) {c : ℝ} (hc : 0 < c)
    (hX : ∀ ω, |X ω 0| ≤ c) (Q : (Fin 1 → ℝ) → ℝ) (hQ : ∀ v, (c * v 0) ^ 2 ≤ Q v) : Tails w X 0 Q := by
  classical
  intro v hv
  have v0 : v 0 ≠ 0 := fun e => hv (funext fun i => by rw [Subsingleton.elim i 0, e]; rfl)
  have q : 0 < Q v := lt_of_lt_of_le (by positivity) (hQ v)
  refine ⟨q, fun r hr => ?_⟩
  by_cases hrc : c * |v 0| ≤ r
  · have : ∀ ω, ¬ r < |(X ω - 0) ⬝ᵥ v| := fun ω => not_lt.2 (by
      simp only [sub_zero, dotProduct, Fin.sum_univ_one, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hX ω) (abs_nonneg _)).trans hrc)
    simp only [pr, this, if_false, sum_const_zero]; positivity
  · have r2 : r ^ 2 ≤ Q v := by
      refine le_trans ?_ (hQ v)
      rw [mul_pow, ← sq_abs (v 0), ← mul_pow]
      exact pow_le_pow_left₀ hr (not_le.1 hrc).le 2
    have e1 : -(1 / 2 : ℝ) ≤ -r ^ 2 / (2 * Q v) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have e2 := (Real.add_one_le_exp (-(1 / 2 : ℝ))).trans (Real.exp_le_exp.2 e1)
    have e3 : pr w (fun ω => r < |(X ω - 0) ⬝ᵥ v|) ≤ 1 := by
      rw [← hw.2]; exact sum_le_sum fun ω _ => by split_ifs; exacts [le_rfl, hw.1 ω]
    linarith

/-- Two signers with uniform pieces, one coordinate, keys that shift by 0 or 1, and every attempt passes. -/
noncomputable def boxes (n : ℕ) : ShortRun (Fin 2) 1 Unit Bool (Fin 2 → Fin (n + 1)) where
  data _ := 1
  data_prob := ⟨by simp, by simp⟩
  key _ _ := 1 / 2
  key_prob _ := ⟨fun _ => by norm_num, by simp⟩
  shift _ a _ := if a then 1 else 0
  piece ω i _ := ω i
  before _ _ _ := 1 / (n + 1) ^ 2
  before_prob _ _ := ⟨fun _ => by positivity, by simp; field_simp⟩
  pass _ _ _ := 1 / (n + 1) ^ 2
  pass_nonneg _ _ _ := by positivity
  pass_le _ _ _ := le_rfl
  σ _ := 2 * (n + 1)
  σ_pos _ := by positivity

/-- **Witness.** All premises hold at `η = 1/2`, and the simulator that plays the first key errs by at most `2 b` against each
coalition that misses a signer `h`. With two signers these are the coalitions of both claims. -/
theorem boxes_meet (n : ℕ) : let R := boxes n; let b : ℝ := 1 / (2 * (n + 1))
    R.rate = 1 ∧ R.Long b (1 / 2) ∧
    (∀ c a i, Tails (R.before c a) (R.piece · i) 0 fun v => 1 / 2 * R.proxy v) ∧
    (∀ c a, Tails (R.before c a) (fun ω => ∑ i, R.piece ω i) (∑ _i : Fin 2, 0) R.proxy) ∧
    ∀ (S : Finset (Fin 2)) h, h ∉ S → R.err costL S (fun c => R.pass c false) (fun c => R.view S c false) ≤ 2 * b := by
  intro R b
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hb : ∀ x : Fin (n + 1), |((x : ℕ) : ℝ)| ≤ n + 1 := fun x => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast x.isLt.le
  refine ⟨?_, fun c a => ?_, fun c a i => tails_of_bound (R.before_prob c a) _ hn (fun ω => hb (ω i)) _ fun v => ?_,
    fun c a => ?_, fun S h hS => ?_⟩
  · simp [ShortRun.rate, R, boxes]; field_simp
  · have : b ^ 2 / 2 ≤ (1 / (2 * ((n : ℝ) + 1))) ^ 2 := half_le_self (by positivity)
    have p : 0 < b ^ 2 / 2 := by positivity
    cases a <;> simp [pr, R, boxes, not_le.2 p, neg_div] <;> simp_all
  · simp only [ShortRun.proxy, R, boxes, Fin.sum_univ_one]; nlinarith [sq_nonneg ((n + 1 : ℝ) * v 0)]
  · rw [sum_const_zero]
    refine tails_of_bound (R.before_prob c a) _ (c := 2 * (n + 1)) (by positivity) (fun ω => ?_) _ fun v => ?_
    · simp only [R, boxes, Fin.sum_univ_two, Pi.add_apply]
      exact (abs_add_le _ _).trans (by linarith [hb (ω 0), hb (ω 1)])
    · simp [ShortRun.proxy, R, boxes]
  · let e : (Fin 2 → Fin (n + 1)) ≃ (Fin 2 → Fin (n + 1)) :=
      Equiv.piCongrRight fun i => if i = h then finRotate (n + 1) else Equiv.refl _
    have t := costL_le (R.pass () true) (R.pass_nonneg () true) (R.view S () true) (R.view S () false) e (fun _ => rfl)
      (fun ω => ω h = Fin.last n) fun ω hω => by
        have eh : ((e ω h : ℕ) : ℝ) = ω h + 1 := by
          simp only [e, Equiv.piCongrRight_apply, Pi.map_apply, if_true, coe_finRotate_of_ne_last hω]; push_cast; rfl
        have eo : ∀ i, i ≠ h → e ω i = ω i := fun i hi => by simp [e, hi]
        refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
        · simp only [ShortRun.view]
          split_ifs with hi
          · funext k; simp only [R, boxes]; rw [eo i fun q => hS (q ▸ hi)]
          · rfl
        · simp only [ShortRun.view, ShortRun.resp, R, boxes, Pi.add_apply, Finset.sum_apply]
          have es : ∑ i ∈ univ.erase h, ((e ω i : ℕ) : ℝ) = ∑ i ∈ univ.erase h, ((ω i : ℕ) : ℝ) :=
            sum_congr rfl fun i hi => by rw [eo i (ne_of_mem_erase hi)]
          rw [← add_sum_erase _ (fun i => ((ω i : ℕ) : ℝ)) (mem_univ h),
            ← add_sum_erase _ (fun i => ((e ω i : ℕ) : ℝ)) (mem_univ h), eh, es]
          simp only [if_true, Bool.false_eq_true, if_false]; ring
    have pB : pr (R.pass () true) (fun ω => ω h = Fin.last n) = 1 / (n + 1) := by
      classical
      simp only [pr, R, boxes]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : #{ω : Fin 2 → Fin (n + 1) | ω h = Fin.last n} = n + 1 := by
        simpa using Fintype.card_filter_piFinset_const_eq_of_mem (ι := Fin 2) (univ : Finset (Fin (n + 1))) h (mem_univ (Fin.last n))
      rw [Finset.filter_congr_decidable] at *
      simp only [this]; push_cast; field_simp
    have z : ∑ᶠ t, costL (pr (R.pass () false) fun ω => R.view S () false ω = t)
        (pr (R.pass () false) fun ω => R.view S () false ω = t) = 0 := by simp [costL]
    rw [pB] at t
    simp only [ShortRun.err, univ_unique, sum_singleton, Fintype.sum_bool, PUnit.default_eq_unit, z]
    change 1 * (1 / 2 * _ + 1 / 2 * 0) ≤ _
    have : 2 * b = 1 / (n + 1) := by simp only [b]; field_simp
    rw [this, mul_zero, add_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left t (by norm_num)).trans_eq (by ring)

end LowerBounds.Joint.Witness
