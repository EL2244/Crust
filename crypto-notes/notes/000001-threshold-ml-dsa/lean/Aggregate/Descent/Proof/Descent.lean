import Aggregate.Descent.Statement
/-! Proofs of the claims on the descent. -/
noncomputable section
namespace Aggregate.Descent.Proof
open Finset

section Pr
variable {α β : Type}

theorem measure_ne_top (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ := by
  have h : p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ s)
  have h1 : p.toOuterMeasure Set.univ = 1 := (p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)
  exact ne_top_of_le_ne_top (by simp) (h.trans h1.le)

theorem pr_nonneg (p : PMF α) (E : α → Prop) : 0 ≤ pr p E := ENNReal.toReal_nonneg

theorem pr_mono (p : PMF α) {E F : α → Prop} (h : ∀ a, E a → F a) : pr p E ≤ pr p F :=
  ENNReal.toReal_mono (measure_ne_top p _) (p.toOuterMeasure.mono fun a ha => h a ha)

theorem pr_le_add (p : PMF α) {E F G : α → Prop} (h : ∀ a, E a → F a ∨ G a) : pr p E ≤ pr p F + pr p G := by
  unfold pr
  rw [← ENNReal.toReal_add (measure_ne_top p _) (measure_ne_top p _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top p _, measure_ne_top p _⟩) ?_
  refine le_trans (p.toOuterMeasure.mono (s₂ := {a | F a} ∪ {a | G a}) fun a ha => h a ha) ?_
  exact MeasureTheory.measure_union_le (μ := p.toOuterMeasure) _ _

theorem pr_map (p : PMF α) (f : α → β) (E : β → Prop) : pr (p.map f) E = pr p fun a => E (f a) := by
  unfold pr
  rw [PMF.toOuterMeasure_map_apply]
  rfl
end Pr

/-- The triangle inequality for the vectors `(√x, √y)` and `(0, z)`. -/
theorem sqrt_add_sq_le {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (h : √w ≤ √y + z) :
    √(x + w) ≤ √(x + y) + z := by
  have h1 : w ≤ (√y + z) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg w) h 2
    rwa [Real.sq_sqrt hw] at this
  have h2 : √y ≤ √(x + y) := Real.sqrt_le_sqrt (by linarith)
  have h3 := Real.sq_sqrt hy
  have h4 := Real.sq_sqrt (add_nonneg hx hy)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right h2 hz]

variable {S : Shape}

theorem win_split (j : ℕ) (o : Out S) (h : Win S (j + 1) o) : FalseFold S j o ∨ Accepted S j o := by
  by_cases hc : S.level o.kid = j + 1 → S.claimsTrue o.kid
  · exact .inr ⟨h, hc⟩
  · exact .inl ⟨h, Classical.not_imp.1 hc⟩
theorem lower {j : ℕ} {o : Out S} (h : Win S (j + 1) o) (hl : S.level o.kid ≠ j + 1) : Win S j o :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by have := h.2.2.2.2.1; omega, h.2.2.2.2.2⟩

theorem win_step (hS : S.Lawful) (j : ℕ) (x : Out S × S.Node) (h : Opened S j x) : Win S j (step S j x) := by
  obtain ⟨⟨⟨hrel, htied, hacc, hmem, hlev, hbad⟩, hcl⟩, hop⟩ := h
  unfold step
  split_ifs with hl
  · obtain ⟨ho, hr⟩ := hop hl
    have ht := hS.tie hrel htied hmem ho
    obtain ⟨c, hc, hcb, hcl'⟩ := hS.down hr ht ho hbad (by omega)
    cases hf : (S.kids x.2).find? fun c => S.bad x.1.run c && decide (S.level c ≤ j) with
    | none =>
      have := List.find?_eq_none.1 hf c hc
      simp only [hcb, Bool.true_and, decide_eq_true_eq] at this
      omega
    | some d =>
      have hd := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      exact ⟨hr, ht, hS.acc ho (hcl hl), List.mem_of_find?_eq_some hf, hd.2, hd.1⟩
  · exact ⟨hrel, htied, hacc, hmem, by omega, hbad⟩

variable {Size : Type} [Preorder Size] (C : Programs S Size)

theorem size_descend {next} {grow : Size → Size} {J : ℕ} (h : ∀ j < J, Grows C (next j) grow) (g P) (hP : C.size P ≤ g) :
    C.size (descend C next J P) ≤ grow^[J] g := by
  induction J generalizing g P with
  | zero => exact hP
  | succ J ih => exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) _ _ (h J (Nat.lt_succ_self J) g P hP)

theorem unroll : Unroll C := by
  intro next grow ε a J h0 h g P hP
  refine ⟨size_descend C (fun j hj => (h j hj).1) g P hP, ?_⟩
  induction J generalizing g P with
  | zero => simp [descend]
  | succ J ih =>
    obtain ⟨hG, hstep⟩ := h J (Nat.lt_succ_self J)
    have h4 := sqrt_add_sq_le (h0 g).1 (add_nonneg (sum_nonneg fun k _ => (h0 _).1) (pr_nonneg _ _))
      (sum_nonneg fun k _ => (h0 _).2) (pr_nonneg _ _) (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) _ _ (hG g P hP))
    rw [sum_range_succ', sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, descend]
    rw [add_comm _ (ε g), add_assoc (ε g)]
    linarith [hstep g P hP]

theorem steps : Steps C := by
  refine fun εF εK a j => ⟨fun ext hS h g P hP => (h g P hP).trans ?_, fun next idle hi h g P hP => (h g P hP).trans ?_,
    fun next h0 hF h g P hP => ?_⟩
  · have : pr (C.lawExt (ext P)) (Opened S j) ≤ pr (C.law (C.down j (ext P))) (Win S j) := by
      rw [C.law_down, pr_map]; exact pr_mono _ (win_step hS j)
    gcongr
  · have : pr (C.law (next P)) (Win S j) ≤ pr (C.lawExt (idle (next P))) (Opened S j) := by
      rw [hi, pr_map]
      refine pr_mono _ fun o ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
      have hne : S.level o.kid ≠ j + 1 := by omega
      exact ⟨⟨⟨h1, h2, h3, h4, Nat.le_succ_of_le h5, h6⟩, fun hl => absurd hl hne⟩, fun hl => absurd hl hne⟩
    gcongr
  · have h1 : pr (C.law P) (Win S (j + 1)) ≤ εF g + pr (C.law P) (Accepted S j) :=
      (pr_le_add _ (win_split j)).trans (by linarith [hF g P hP])
    rw [Pi.add_apply, add_assoc]
    exact (Real.sqrt_le_sqrt h1).trans (sqrt_add_sq_le (h0 g).1 (add_nonneg (h0 g).2.1 (pr_nonneg _ _)) (h0 g).2.2
      (pr_nonneg _ _) (h g P hP))

theorem bound : Bound C := fun ext grow εF εK a J hS h0 h =>
  unroll C _ grow (εF + εK) a J (fun g => ⟨add_nonneg (h0 g).1 (h0 g).2.1, (h0 g).2.2⟩) fun j hj =>
    ⟨(h j hj).2.1, (steps C εF εK a j).2.2 _ h0 (h j hj).1 ((steps C εF εK a j).1 _ hS (h j hj).2.2)⟩

theorem boundAdditive : BoundAdditive C := by
  intro ext grow εF εK J hS h0 h g P hP
  have h := (bound C ext grow εF εK 0 J hS (fun g => ⟨(h0 g).1, (h0 g).2, le_rfl⟩) h g P hP).2
  simp only [Pi.zero_apply, sum_const_zero, add_zero] at h
  exact (Real.sqrt_le_sqrt_iff
    (add_nonneg (sum_nonneg fun k _ => add_nonneg (h0 _).1 (h0 _).2) (pr_nonneg _ _))).1 h

theorem hardness : Hardness C := by
  intro idle εK a j hi h0 hhard g P hP
  rw [hi, pr_map]
  have h1 := pr_le_add (C.law P) (E := Accepted S j) (F := fun o => Opened S j (o, o.node))
    (G := fun o => Accepted S j o ∧ S.level o.kid = j + 1) fun o ho => by
      by_cases hl : S.level o.kid = j + 1
      · exact .inr ⟨ho, hl⟩
      · exact .inl ⟨ho, fun h => absurd h hl⟩
  have h2 := sqrt_add_sq_le (pr_nonneg (C.law P) fun o => Opened S j (o, o.node)) (h0 g).1 (h0 g).2 (pr_nonneg _ _)
    (hhard g P hP)
  refine (Real.sqrt_le_sqrt h1).trans (h2.trans (le_of_eq ?_))
  rw [add_comm (εK g)]

theorem direct : Direct C := by
  intro εF εK a J h g P hP
  induction J with
  | zero => simp
  | succ J ih =>
    obtain ⟨hF, hH⟩ := h J (Nat.lt_succ_self J)
    have h1 := pr_le_add (C.law P) (win_split (S := S) J)
    have h2 := pr_le_add (C.law P) (E := Accepted S J) (F := fun o => Accepted S J o ∧ S.level o.kid = J + 1)
      (G := Win S J) fun o ho => (em _).imp (fun hl => ⟨ho, hl⟩) (lower ho.1)
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hH g P hP) 2
    rw [Real.sq_sqrt (pr_nonneg _ _)] at h3
    have := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have := hF g P hP
    push_cast; linarith

theorem linear [CommSemiring Size] : Linear C := by
  intro next χ g₀ J h g P hP
  refine (size_descend C h g P hP).trans (le_of_eq ?_)
  clear h
  induction J with
  | zero => simp
  | succ J ih =>
    have h : ∑ k ∈ range J, χ ^ (k + 1) = χ * ∑ k ∈ range J, χ ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [Function.iterate_succ_apply', ih, sum_range_succ', h]; ring

theorem join : Join := by
  refine fun ι κ _ P T => ⟨⟨rfl, Nat.zero_le _, Nat.zero_le _, 0, 0, by simp [Tuple.empty], fun _ => rfl,
    by simp [Tuple.empty]⟩, ?_⟩
  intro t₁ t₂ t ⟨hd, hs, hcs, hci, hph⟩ hS hI ⟨c₁, _, _, X₁, ν₁, g₁, z₁, r₁⟩ ⟨c₂, _, _, X₂, ν₂, g₂, z₂, r₂⟩
  refine ⟨by rw [hcs, hs, card_union_of_disjoint hd, c₁, c₂], hS, hI, X₁ + X₂, ν₁ + ν₂, ?_, ?_, fun k => ?_⟩
  · rintro ⟨i, hi, hst⟩
    rw [hs, mem_union] at hi
    rcases hi with hi | hi
    · have : X₂ = 0 := z₂ fun i' hi' h => by
        have : i = i' := Option.some.inj (hst.symm.trans h)
        exact disjoint_left.1 hd hi (this ▸ hi')
      simpa [this] using g₁ ⟨i, hi, hst⟩
    · have : X₁ = 0 := z₁ fun i' hi' h => by
        have : i = i' := Option.some.inj (hst.symm.trans h)
        exact disjoint_left.1 hd (this ▸ hi') hi
      simpa [this] using g₂ ⟨i, hi, hst⟩
  · intro h
    rw [z₁ fun i hi => h i (hs ▸ mem_union_left _ hi), z₂ fun i hi => h i (hs ▸ mem_union_right _ hi), add_zero]
  · obtain ⟨l₁, u₁, p₁⟩ := r₁ k
    obtain ⟨l₂, u₂, p₂⟩ := r₂ k
    rw [hs, sum_union hd, sum_union hd, hci, hph]
    simp only [Pi.add_apply, Nat.cast_add]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [p₁, p₂]; push_cast; ring

end Aggregate.Descent.Proof
