import GyreHelped.Engine.Proof.Deal.Masks
/-! # Lifts, forms and levels

`lift`, a share and a level are interpolations through distinct points: helpers and lanes, or helpers and 0. What a dealer
sends is a list of blocks of one length, one block for each value, so the point of a form stands at the value's block and the
form's place in it. A move of the forms is a shift of the seeds' points by the move's values and of the pads by their
negatives. -/
noncomputable section
namespace GyreHelped.Engine.Deal
open Classical Finset Function Common Polynomial
open scoped BigOperators

namespace Forms

theorem helper_lane_inj {M k : ℕ} (hM : M ≤ 1024) (hk : k ≤ 1024) :
    Injective (Sum.elim helperPt lanePt : Fin M ⊕ Fin k → Fq) := by
  rintro (a | s) (b | t) h
  · exact congrArg _ (helper_inj hM h)
  · exact absurd h (helper_ne_lane hM hk a t)
  · exact absurd h.symm (helper_ne_lane hM hk b s)
  · exact congrArg _ (lane_inj hk h)

theorem lane_helper_inj {M k : ℕ} (hM : M ≤ 1024) (hk : k ≤ 1024) :
    Injective (Sum.elim lanePt helperPt : Fin k ⊕ Fin M → Fq) := by
  rintro (s | a) (t | b) h
  · exact congrArg _ (lane_inj hk h)
  · exact absurd h.symm (helper_ne_lane hM hk b s)
  · exact absurd h (helper_ne_lane hM hk a t)
  · exact congrArg _ (helper_inj hM h)

theorem zero_helper_inj {M : ℕ} (hM : M ≤ 1024) : Injective (fun o : Option (Fin M) => o.elim 0 helperPt) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd h.symm (helperPt_ne_zero hM b)
  · exact absurd h (helperPt_ne_zero hM a)
  · exact congrArg _ (helper_inj hM h)

/-! ## Lists of blocks -/

theorem length_blocks {α : Type} (F : ℕ → List α) {m : ℕ} (hF : ∀ c, (F c).length = m) (n : ℕ) :
    ((List.range n).flatMap F).length = n * m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hF, Nat.succ_mul]

theorem getElem?_blocks {α : Type} (F : ℕ → List α) {m : ℕ} (hF : ∀ c, (F c).length = m) {n c k : ℕ} (hc : c < n)
    (hk : k < m) : ((List.range n).flatMap F)[c * m + k]? = (F c)[k]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    · have : (c + 1) * m ≤ n * m := Nat.mul_le_mul_right _ h
      rw [List.getElem?_append_left (by rw [length_blocks F hF]; rw [Nat.succ_mul] at this; omega), ih h]
    · rw [List.getElem?_append_right (by rw [length_blocks F hF]; omega), length_blocks F hF]
      simp

theorem length_forms (levels : List ℕ) : (forms levels).length = levels.length + 1 := by simp [forms]

theorem idxOf_lt {levels : List ℕ} {f : Form} (hf : f ∈ forms levels) : (forms levels).idxOf f < levels.length + 1 := by
  rw [← length_forms]; exact List.idxOf_lt_length_of_mem hf

theorem formIndex_lt {levels : List ℕ} {f : Form} (hf : f ∈ forms levels) {n c : ℕ} (hc : c < n) :
    formIndex levels c f < n * (levels.length + 1) := by
  have h1 := idxOf_lt hf
  have h2 : (c + 1) * (levels.length + 1) ≤ n * (levels.length + 1) := Nat.mul_le_mul_right _ hc
  rw [Nat.succ_mul] at h2
  unfold formIndex; omega

theorem formIndex_mod {levels : List ℕ} {f : Form} (hf : f ∈ forms levels) (c : ℕ) :
    formIndex levels c f % (levels.length + 1) = (forms levels).idxOf f := by
  unfold formIndex
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (idxOf_lt hf)]

theorem formIndex_div {levels : List ℕ} {f : Form} (hf : f ∈ forms levels) (c : ℕ) :
    formIndex levels c f / (levels.length + 1) = c := by
  unfold formIndex
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (idxOf_lt hf), Nat.zero_add]

variable {M : ℕ}

/-- The points of the forms before pads: block `c` holds those of value `c`. -/
theorem getElem?_points (levels : List ℕ) (G : ℕ → Form → Fq) {n c k : ℕ} (hc : c < n) (hk : k < levels.length + 1) :
    ((List.range n).flatMap fun c => (forms levels).map (G c))[c * (levels.length + 1) + k]? =
      some (G c ((forms levels).getD k .share)) := by
  rw [getElem?_blocks _ (fun c => by rw [List.length_map, length_forms]) hc hk, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_forms]; exact hk)]
  rfl

theorem getD_idxOf {levels : List ℕ} {f : Form} (hf : f ∈ forms levels) :
    (forms levels).getD ((forms levels).idxOf f) .share = f := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hf]
  rfl

theorem getD_mem (levels : List ℕ) {k : ℕ} (hk : k < levels.length + 1) : (forms levels).getD k .share ∈ forms levels := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_forms]; exact hk)]
  exact List.getElem_mem _

theorem level_mem {levels : List ℕ} {κ' : ℕ} (h : Form.level κ' ∈ forms levels) : κ' ∈ levels := by
  simpa [forms] using h

/-- A seed's stream holds its point of each form. -/
theorem formPoly_seed (hM : M ≤ 1024) {levels : List ℕ} (hl : ∀ κ' ∈ levels, 1 ≤ κ' ∧ κ' ≤ M) (S : Finset (Fin M))
    (v : ℕ → Fq) (st : Fin M → ℕ → Fq) (c : ℕ) {f : Form} (hf : f ∈ forms levels) {b : Fin M} (hb : b ∈ S) :
    (formPoly S v st c f).eval (helperPt b) = st b (place f.use c) := by
  cases f with
  | share =>
    exact Lagrange.eval_interpolate_at_node (i := some b) _ (zero_helper_inj hM).injOn (some_mem_insertNone.2 hb)
  | level κ' =>
    have := (hl κ' (level_mem hf)).2
    exact Lagrange.eval_interpolate_at_node (i := Sum.inr b) _ (lane_helper_inj hM (by omega)).injOn (inr_mem_disjSum.2 hb)

/-- The move of form `f` of value `c`. -/
def move (P : ℕ → Fq[X]) (P' : ℕ → ℕ → Fq[X]) (c : ℕ) : Form → Fq[X]
  | .share => P c
  | .level κ' => P' κ' c

/-- The shift of the streams for a move of the forms: the move at a form's place, and its negative at the pad's. -/
def shift (levels : List ℕ) (n : ℕ) (Ch : Finset (Fin M)) (P : ℕ → Fq[X]) (P' : ℕ → ℕ → Fq[X]) (b : Fin M) (x : ℕ) : Fq :=
  if b ∈ Ch ∨ x ∉ formPlaces levels n then 0
  else if x.unpair.1 = 3 then (P x.unpair.2).eval (helperPt b)
  else if x.unpair.1 = 4 then -(move P P' (x.unpair.2 / (levels.length + 1))
    ((forms levels).getD (x.unpair.2 % (levels.length + 1)) .share)).eval (helperPt b)
  else (P' (x.unpair.1 - 7) x.unpair.2).eval (helperPt b)

variable {levels : List ℕ} {n : ℕ} {Ch : Finset (Fin M)} {P : ℕ → Fq[X]} {P' : ℕ → ℕ → Fq[X]}

theorem shift_form (hz : ∀ c, ∀ f ∈ forms levels, ∀ b ∈ Ch, (move P P' c f).eval (helperPt b) = 0) {c : ℕ} (hc : c < n)
    {f : Form} (hf : f ∈ forms levels) (b : Fin M) :
    shift levels n Ch P P' b (place f.use c) = (move P P' c f).eval (helperPt b) := by
  have hx : place f.use c ∈ formPlaces levels n :=
    mem_union_left _ (mem_image.2 ⟨(c, f), mem_product.2 ⟨mem_range.2 hc, List.mem_toFinset.2 hf⟩, rfl⟩)
  unfold shift
  by_cases hb : b ∈ Ch
  · rw [if_pos (Or.inl hb), hz c f hf b hb]
  · rw [if_neg (by simp [hb, hx])]
    cases f <;> simp [place, Form.use, Use.tag, move]

theorem shift_pad (hz : ∀ c, ∀ f ∈ forms levels, ∀ b ∈ Ch, (move P P' c f).eval (helperPt b) = 0) {x : ℕ}
    (hx : x < n * (levels.length + 1)) (b : Fin M) : shift levels n Ch P P' b (place .formPad x) =
      -(move P P' (x / (levels.length + 1)) ((forms levels).getD (x % (levels.length + 1)) .share)).eval (helperPt b) := by
  have hx' : place .formPad x ∈ formPlaces levels n := mem_union_right _ (mem_image_of_mem _ (mem_range.2 hx))
  unfold shift
  by_cases hb : b ∈ Ch
  · rw [if_pos (Or.inl hb), hz _ _ (getD_mem levels (Nat.mod_lt _ (Nat.succ_pos _))) b hb, neg_zero]
  · rw [if_neg (by simp [hb, hx'])]
    simp [place, Use.tag]

end Forms
open Forms

theorem lift_holds : Lift := by
  intro M k C' ℓ hM hk
  refine ⟨?_, fun j hj => ?_, fun s => ?_⟩
  · refine natDegree_interpolate_le _ _ (helper_lane_inj hM hk).injOn _ ?_
    rw [card_disjSum, card_univ, Fintype.card_fin]; omega
  · exact Lagrange.eval_interpolate_at_node (i := Sum.inl j) _ (helper_lane_inj hM hk).injOn (inl_mem_disjSum.2 hj)
  · exact Lagrange.eval_interpolate_at_node (i := Sum.inr s) _ (helper_lane_inj hM hk).injOn (inr_mem_disjSum.2 (mem_univ s))

theorem formsFit : FormsFit := by
  intro M h n levels S self v st c hM hS hl
  refine ⟨?_, ?_, fun κ' hκ => ⟨?_, fun s => ?_⟩, fun b hc f hf => ?_⟩
  · exact natDegree_interpolate_le _ _ (zero_helper_inj hM).injOn _ (by rw [card_insertNone]; omega)
  · exact Lagrange.eval_interpolate_at_node (i := none) _ (zero_helper_inj hM).injOn none_mem_insertNone
  · have := hl κ' hκ
    refine natDegree_interpolate_le _ _ (lane_helper_inj hM (by omega)).injOn _ ?_
    rw [card_disjSum, card_univ, Fintype.card_fin]; omega
  · have := hl κ' hκ
    exact Lagrange.eval_interpolate_at_node (i := Sum.inl s) _ (lane_helper_inj hM (by omega)).injOn
      (inl_mem_disjSum.2 (mem_univ s))
  · unfold formTaken formSent
    by_cases hs : self = some b
    · rw [if_pos hs]
    rw [if_neg hs]
    by_cases hb : b ∈ S
    · rw [if_pos hb, formPoly_seed hM hl S v st c hf hb]
    rw [if_neg hb, if_neg (by simp [hb, hs]), List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
    have e := getElem?_points levels (fun c f => (formPoly S v st c f).eval (helperPt b)) hc (idxOf_lt hf)
    rw [getD_idxOf hf] at e
    rw [show formIndex levels c f = c * (levels.length + 1) + (forms levels).idxOf f from rfl, e]
    simp

theorem formMoves : FormMoves := by
  intro M h n levels S self Ch δ P P' hM hS hl hP hP'
  have hz : ∀ c, ∀ f ∈ forms levels, ∀ b ∈ Ch, (move P P' c f).eval (helperPt b) = 0 := fun c f hf => by
    cases f with
    | share => exact (hP c).2.2
    | level κ' => exact (hP' κ' (level_mem hf) c).2.2
  have hp : ∀ (v : ℕ → Fq) (st : Fin M → ℕ → Fq), ∀ c < n, ∀ f ∈ forms levels,
      formPoly S (v + δ) (st + shift levels n Ch P P') c f = formPoly S v st c f + move P P' c f := fun v st c hc f hf => by
    have hs := shift_form (n := n) hz hc hf
    cases f with
    | share =>
      refine Masks.interpolate_add _ _ (zero_helper_inj hM).injOn (P c)
        (degree_lt_of_natDegree_le (hP c).1 (by rw [card_insertNone]; omega)) ?_
      rintro (_ | b) _
      · simp [(hP c).2.1]
      · exact congrArg (st b (place .share c) + ·) (hs b)
    | level κ' =>
      have hκ := hl κ' (level_mem hf)
      have hκ' := hP' κ' (level_mem hf) c
      refine Masks.interpolate_add _ _ (lane_helper_inj hM (by omega)).injOn (P' κ' c)
        (degree_lt_of_natDegree_le hκ'.1 (by rw [card_disjSum, card_univ, Fintype.card_fin]; omega)) ?_
      rintro (s | b) _
      · simp [hκ'.2.1 s]
      · exact congrArg (st b (place (.level κ') c) + ·) (hs b)
  refine ⟨shift levels n Ch P P', fun b x hx => if_pos hx, fun v st => ⟨fun b => ?_, fun b _ got c hc f hf => ?_⟩⟩
  · unfold formSent
    split_ifs
    · rfl
    refine List.ext_getElem? fun x => ?_
    rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
    by_cases hx : x < n * (levels.length + 1)
    · have hk : x % (levels.length + 1) < levels.length + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      have hc : x / (levels.length + 1) < n := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2 hx
      have ex : x = x / (levels.length + 1) * (levels.length + 1) + x % (levels.length + 1) := (Nat.div_add_mod' _ _).symm
      have e1 := getElem?_points levels (fun c f => (formPoly S v st c f).eval (helperPt b)) hc hk
      have e2 := getElem?_points levels
        (fun c f => (formPoly S (v + δ) (st + shift levels n Ch P P') c f).eval (helperPt b)) hc hk
      rw [← ex] at e1 e2
      rw [e1, e2, hp v st _ hc _ (getD_mem levels hk)]
      simp only [Option.map_some, Pi.add_apply, shift_pad hz hx, eval_add]
      congr 1
      ring
    · have hlen : ∀ G : ℕ → Form → Fq, ((List.range n).flatMap fun c => (forms levels).map (G c)).length ≤ x := fun G => by
        rw [length_blocks _ (fun c => by rw [List.length_map, length_forms])]; omega
      rw [List.getElem?_eq_none (hlen fun c f => (formPoly S v st c f).eval (helperPt b)), List.getElem?_eq_none
        (hlen fun c f => (formPoly S (v + δ) (st + shift levels n Ch P P') c f).eval (helperPt b))]
      rfl
  · suffices key : formTaken levels S self (v + δ) (st + shift levels n Ch P P') b got c f =
        formTaken levels S self v st b got c f + (move P P' c f).eval (helperPt b) by cases f <;> exact key
    unfold formTaken
    split_ifs
    · rw [hp v st c hc f hf, eval_add]
    · simp only [Pi.add_apply, shift_form hz hc hf]
    · simp only [Pi.add_apply, shift_pad hz (formIndex_lt hf hc), formIndex_mod hf, formIndex_div hf, getD_idxOf hf]
      ring

end GyreHelped.Engine.Deal
