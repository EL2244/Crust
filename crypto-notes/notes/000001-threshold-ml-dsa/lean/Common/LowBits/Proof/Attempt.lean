import Common.LowBits.Proof.AttemptLaw
import Common.LowBits.Proof.AttemptCount
/-! # One attempt cuts a given direction with a fixed share of its chance to sign

Two views of an attempt are compared with their ideal forms, in which a uniform vector stands for `A y`. The first view
decides whether the attempt signs. The second decides whether it signs with one chosen coefficient of the low bits at the
end of its range. In the ideal form both chances are counts of vectors. -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity Regularity.Ring
open scoped BigOperators

abbrev Cells := Vec 6 (ZMod 16)
abbrev Marks := Vec 6 (Option Bool)
/-- The test on a view: `z` passes, the challenge is not zero, and the marks of the low bits meet `P`. -/
def test (c : Cells → Fin 256 → ℤ) (P : Cells → Marks → Prop) (x : Cells × Vec 5 Bool × Marks) : ℝ :=
  ind (((∀ i, x.2.1 i = true) ∧ c x.1 ≠ 0) ∧ P x.1 x.2.2)

/-- A bound on counts, cell by cell, is a bound on chances under a uniform draw. -/
theorem cellwise {W κ : Type} [Fintype W] [Fintype κ] (cell : W → κ) (Z : κ → Prop) (Q Q' : κ → W → Prop) {K : ℝ}
    {_ : ∀ a, DecidablePred fun w => cell w = a ∧ Q a w} {_ : ∀ a, DecidablePred fun w => cell w = a ∧ Q' a w}
    (h : ∀ a, (#{w | cell w = a ∧ Q a w} : ℝ) ≤ K * #{w | cell w = a ∧ Q' a w}) :
    𝔼 w, ind (Z (cell w) ∧ Q (cell w) w) ≤ K * 𝔼 w, ind (Z (cell w) ∧ Q' (cell w) w) := by
  have split (Q : κ → W → Prop) (_ : ∀ a, DecidablePred fun w => cell w = a ∧ Q a w) :
      ∑ w, ind (Z (cell w) ∧ Q (cell w) w) = ∑ a, if Z a then (#{w | cell w = a ∧ Q a w} : ℝ) else 0 := by
    rw [← sum_fiberwise (s := univ) cell]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl (g := fun w => ind (Z a ∧ Q a w)) fun w hw => by rw [(mem_filter.1 hw).2]]
    split_ifs with z
    · simp only [ind, z, true_and, sum_boole, filter_filter]
      congr
    · simp [ind, z]
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, split Q _, split Q' _, ← mul_div_assoc, mul_sum]
  gcongr with a
  split_ifs
  · exact h a
  · simp

variable (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (i : Fin 6) (δ : Fin 256 → ℝ)
/-- A coefficient at which `c δ` does not vanish, if there is one. -/
def spot (c : Fin 256 → ℤ) : Fin 256 := if h : ∃ j, times c δ j ≠ 0 then h.choose else 0
def place (a : Cells) : Fin (6 * 256) := finProdFinEquiv (i, spot δ (cAt H mu a))
/-- The end of the range of the low bits that excludes the direction `δ`. -/
def edge (a : Cells) : ℤ := if times (cAt H mu a) δ (spot δ (cAt H mu a)) < 0 then 261691 else -261691
def zMarks (a : Cells) : Vec 5 (Fq → Bool) := fun k => zMark (e1 H s mu a k)
def lowMarks (a : Cells) : Vec 6 (Fq → Option Bool) := fun k => lowMark (e2 H s mu a k) (e0 H A s mu a k)
def endMarks (a : Cells) : Vec 6 (Fq → Option Bool) := fun k =>
  if k = place H mu i δ a then endMark (e2 H s mu a k) (edge H mu δ a) else lowMark (e2 H s mu a k) (e0 H A s mu a k)
theorem edge_cases (a : Cells) : edge H mu δ a = 261691 ∨ edge H mu δ a = -261691 := by
  unfold edge; split_ifs <;> simp

variable {H A s mu i δ} {y : Vec 5 Fq}
theorem cells_eq (w : Vec 6 Fq) : (fun k => hi (w k)) = highBits w := rfl

theorem lowMark_of {e e' w : Fq} (h : |lo (w - e)| < 261888 - 196) : lowMark e e' w = some (hint (-e') (w - e + e')) :=
  if_pos h

theorem signs_le : ind (∃ σ ∈ outcome H A s mu y, sampleInBall (H σ.ct) ≠ 0) ≤
    test (cAt H mu) (fun _ => Accepts) (view hi (zMarks H s mu) (lowMarks H A s mu) y (A.app y)) := by
  refine ind_mono ?_
  rintro ⟨σ, hσ, hc⟩
  rw [outcome] at hσ
  split_ifs at hσ with p
  · obtain rfl := Option.some.inj hσ
    have mark (k) := lowMark_of (e' := e0 H A s mu (highBits (A.app y)) k) (p.low k)
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_, ?_⟩
    · simp only [view, cells_eq, zMarks, zMark]
      exact decide_eq_true ((size_lt_iff (by norm_num)).1 p.1 k)
    · simpa only [view, cells_eq, cAt, sigOf] using hc
    · simp only [view, cells_eq, lowMarks, mark k]
      exact Option.some_ne_none _
    · refine le_trans (card_le_card fun k hk => ?_) p.2.2.2
      have hk := (mem_filter.1 hk).2
      simp only [view, cells_eq, lowMarks, mark k, Option.some.injEq] at hk
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simpa only [sigOf, makeHint_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply] using hk
  · exact absurd hσ (by simp)

theorem le_cuts (unit : NoZeroDivisor) (hδ : δ ≠ 0) :
    test (cAt H mu) (fun a => AtEnd (place H mu i δ a)) (view hi (zMarks H s mu) (endMarks H A s mu i δ) y (A.app y)) ≤
      ind (∃ σ ∈ outcome H A s mu y, Cuts (Common.low (image A s)) i δ (rowOf H A s σ)) := by
  refine ind_mono fun h => ?_
  simp only [view, cells_eq] at h
  obtain ⟨⟨hz, hc⟩, hn, hJ, hh⟩ := h
  set a := highBits (A.app y) with ha
  have low (k) : |lo (A.app y k - e2 H s mu a k)| < 261888 - 196 := by
    have := hn k
    by_contra c
    simp only [endMarks] at this
    split_ifs at this
    · exact this (if_neg c)
    · exact this (if_neg c)
  have hE : lo (A.app y (place H mu i δ a) - e2 H s mu a (place H mu i δ a)) = edge H mu δ a := by
    simp only [endMarks, if_true, endMark, if_pos (low _), Option.some.injEq, decide_eq_true_eq] at hJ
    exact hJ
  have p : Passes H A s mu y := by
    refine ⟨(size_lt_iff (by norm_num)).2 fun k => ?_, (size_lt_iff (by norm_num)).2 fun k => ?_,
      (size_lt_iff (by norm_num)).2 fun k => ?_, ?_⟩
    · have := hz k
      simp only [zMarks, zMark, decide_eq_true_eq] at this
      exact this
    · have := low k
      rw [Int.abs_eq_natAbs] at this
      rw [lowBits_apply, Pi.sub_apply, ← ha]
      omega
    · obtain ⟨m, hm, hb⟩ := small_low (H (ctAt H mu a)) (image A s) k
      obtain ⟨f0, f1⟩ := abs_le.1 hb
      rw [← ha, centred, e0, cAt, centred_of hm (by omega) (by omega)]
      omega
    · refine le_trans (card_le_card (t := insert (place H mu i δ a) _) fun k hk => ?_)
        ((card_insert_le _ _).trans (Nat.succ_le_succ hh))
      have hk := (mem_filter.1 hk).2
      by_cases c : k = place H mu i δ a
      · exact mem_insert.2 (.inl c)
      · refine mem_insert.2 (.inr (mem_filter.2 ⟨mem_univ _, c, ?_⟩))
        simp only [endMarks, if_neg c, lowMark_of (low k), Option.some.injEq]
        simpa only [sigOf, makeHint_apply, Pi.neg_apply, Pi.add_apply, Pi.sub_apply] using hk
  refine ⟨sigOf H A s mu y, by rw [outcome, if_pos p]; rfl, spot δ (cAt H mu a), ?_⟩
  have hr := p.row (place H mu i δ a)
  rw [← ha, Pi.sub_apply, hE, place] at hr
  have hc' : (rowOf H A s (sigOf H A s mu y)).c = cAt H mu a := by simp only [rowOf, Row.of, sigOf, cAt, ha]
  have ne : times (cAt H mu a) δ (spot δ (cAt H mu a)) ≠ 0 := by
    have ex := unit _ hc δ hδ
    rw [spot, dif_pos ex]
    exact ex.choose_spec
  rw [hr, hc', edge]
  split_ifs with neg
  · exact .inl ⟨rfl, neg⟩
  · exact .inr ⟨rfl, lt_of_le_of_ne (not_lt.1 neg) ne.symm⟩

theorem attemptCut (pieces : Pieces) (envY : EnvY) (envF : EnvF) (pos : ∀ A, 0 ≤ fine A) (unit : NoZeroDivisor)
    (ratio : Ratio) : AttemptCut := by
  intro H A s mu i δ hs hδ
  have ne : (span (-524287) 1048576).Nonempty := ⟨0, mem_span.2 ⟨0, by norm_num, by norm_num, by simp⟩⟩
  have s1 (a k) : Small (e1 H s mu a k) 196 := small_key _ hs.1 k
  have s2 (a k) : Small (e2 H s mu a k) 196 := small_key _ hs.2 k
  have s0 (a k) : Small (e0 H A s mu a k) 200704 := small_low _ _ k
  have first := pieces _ _ _ A _ hi (zMarks H s mu) (lowMarks H A s mu) psiY psiF (test (cAt H mu) fun _ => Accepts) ne
    (fun a k => z_envelope envY (s1 a k)) (fun a k => low_envelope envF (mem_cell hi (a k)) (s2 a k) (s0 a k))
    fun _ => ind_range _
  have second := pieces _ _ _ A _ hi (zMarks H s mu) (endMarks H A s mu i δ) psiY psiF
    (test (cAt H mu) fun a => AtEnd (place H mu i δ a)) ne (fun a k => z_envelope envY (s1 a k)) (fun a k => by
      simp only [endMarks]
      split_ifs
      · exact end_envelope envF (mem_cell hi (a k)) (s2 a k) (edge_cases H mu δ a)
      · exact low_envelope envF (mem_cell hi (a k)) (s2 a k) (s0 a k)) fun _ => ind_range _
  have ideal : 𝔼 y ∈ nonce, 𝔼 w, test (cAt H mu) (fun _ => Accepts) (view hi (zMarks H s mu) (lowMarks H A s mu) y w) ≤
      𝔼 y ∈ nonce, 19 * 523383 * 𝔼 w, test (cAt H mu) (fun a => AtEnd (place H mu i δ a))
        (view hi (zMarks H s mu) (endMarks H A s mu i δ) y w) := by
    refine expect_le_expect fun y _ => ?_
    have := cellwise (fun (w : Vec 6 Fq) k => hi (w k))
      (fun a => (∀ k, zMarks H s mu a k (y k) = true) ∧ cAt H mu a ≠ 0)
      (fun a w => Accepts fun k => lowMark (e2 H s mu a k) (e0 H A s mu a k) (w k))
      (fun a w => AtEnd (place H mu i δ a) fun k => (if k = place H mu i δ a then
        endMark (e2 H s mu a k) (edge H mu δ a) else lowMark (e2 H s mu a k) (e0 H A s mu a k)) (w k))
      fun a => count_ratio ratio (by simp) a (s2 a) (s0 a) (place H mu i δ a) (edge_cases H mu δ a)
    simpa only [test, view, lowMarks, endMarks] using this
  rw [← mul_expect] at ideal
  have up := expect_le_expect (s := nonce) fun y _ => signs_le (H := H) (A := A) (s := s) (mu := mu) (y := y)
  have down := expect_le_expect (s := nonce) fun y _ =>
    le_cuts (H := H) (A := A) (s := s) (mu := mu) (i := i) (y := y) unit hδ
  rw [chance_attempt, chance_attempt, sub_le_iff_le_add, div_le_iff₀ (by norm_num)]
  have f0 := pos A
  have h1 := (abs_le.1 first).2
  have h2 := (abs_le.1 second).1
  rw [show bound psiY psiF A = fine A from rfl] at h1 h2
  unfold nonce at *
  linarith
end Common.LowBits
