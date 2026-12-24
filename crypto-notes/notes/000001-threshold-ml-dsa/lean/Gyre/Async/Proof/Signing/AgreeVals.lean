import Mathlib
import Gyre.Async.Proof.Signing.ActsMem
noncomputable section
namespace Gyre.Async.Base
open Classical
set_option linter.unusedSectionVars false
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

section Lin
variable (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (Ds : List (Counted P A))

theorem rowVal_moved (pt d : ℕ → Header P A → Val → A) (a : K) (b r g : ℕ) :
    c.rowVal .none s ys Ds (fun i H v => pt i H v + a • d i H v) b r g =
      c.rowVal .none s ys Ds pt b r g + a • c.rowVal .none s ys Ds d b r g := by
  simp only [Ctx.rowVal]
  split_ifs
  · rw [List.smul_sum, List.map_map, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, mul_add, mul_smul_comm]
  · simp

theorem wire_moved (pt d : ℕ → Header P A → Val → A) (a : K) (w : Wire) :
    c.wire .none s ys Ds (fun i H v => pt i H v + a • d i H v) w = c.wire .none s ys Ds pt w + a • c.wire .none s ys Ds d w := by
  cases w with
  | a b r g => simp only [Values.wire_a, rowVal_moved]
  | key k =>
    by_cases hk : k < s.chunks
    · rw [Values.wire_key (c := c) (s := s) (ys := ys) (Ds := Ds) hk, Values.wire_key (c := c) (s := s) (ys := ys) (Ds := Ds) hk,
        Values.wire_key (c := c) (s := s) (ys := ys) (Ds := Ds) hk]
      rw [← interp_smul, ← interp_add]
      refine congrFun (interp_congr c.I fun i _ => ?_) 0
      cases (Ds.getD 0 []).lookup i <;> simp
    · rw [Values.wire_key_none (Nat.le_of_not_lt hk), Values.wire_key_none (Nat.le_of_not_lt hk),
        Values.wire_key_none (Nat.le_of_not_lt hk), smul_zero, add_zero]
  | pk k ps =>
    rw [Values.wire_pk, Values.wire_pk, Values.wire_pk]
    split_ifs
    · simp only [Ctx.fill, Values.wire_a, rowVal_moved, map_add, map_smul, List.smul_sum, ← List.sum_map_add, List.map_map]
      rfl
    · simp
end Lin

section Same
variable {c c' : Ctx K A P} {s : Sid P A}

theorem same_wire (h : Both.Same c c') (ys : List Shape) (Ds : List (Counted P A)) (pt : ℕ → Header P A → Val → A) :
    c'.wire .none s ys Ds pt = c.wire .none s ys Ds pt := by
  obtain ⟨d, rfl⟩ := h.eq
  funext w
  cases w with
  | a b r g => rw [Values.wire_a, Values.wire_a]; rfl
  | key k =>
    by_cases hk : k < s.chunks
    · rw [Values.wire_key hk, Values.wire_key hk]; rfl
    · rw [Values.wire_key_none (Nat.le_of_not_lt hk), Values.wire_key_none (Nat.le_of_not_lt hk)]
  | pk k ps =>
    rw [Values.wire_pk, Values.wire_pk]
    simp only [Ctx.fill, Values.wire_a]
    rfl
theorem same_shapes (h : Both.Same c c') : c'.shapes .none s = c.shapes .none s := by obtain ⟨d, rfl⟩ := h.eq; rfl
theorem same_shapeOn (h : Both.Same c c') : c'.shapeOn .none s = c.shapeOn .none s := by obtain ⟨d, rfl⟩ := h.eq; rfl
theorem same_myPt (h : Both.Same c c') : c'.myPt = c.myPt := by obtain ⟨d, rfl⟩ := h.eq; rfl
theorem same_wires (h : Both.Same c c') (pub : Pub P A) (pt : ℕ → Header P A → Val → A) :
    c'.wires .none s pub pt = c.wires .none s pub pt := by
  rw [Ctx.wires, Ctx.wires, same_wire h, same_shapes h]

variable {pub : Pub P A} {pt pt' : ℕ → Header P A → Val → A}
theorem onFirst_wires {D : Stmts P A} (hD : pub.deals = [D]) : onFirst (c.wires .none s pub pt) = c.wires .none s pub pt := by
  rw [Ctx.wires, Values.wire_first, hD]
  rfl
def formMsg (pub : Pub P A) : Step → Option ℕ | .pre _ => none | _ => pub.msg
theorem stepVals_forms {D : Stmts P A} (hD : pub.deals = [D]) {st : Step} (hst : (∃ k, st = .pre k) ∨ st.attemptNo ≠ none)
    (hm : c.modeOn .none s pub st ≠ .mul) : c.stepVals .none s pub st pt =
      (c.circ.forms s (c.shapeOn .none s pub) (formMsg pub st) pub.vals st).map (·.ev (c.wires .none s pub pt)) := by
  cases st with
  | pre k => simp only [Ctx.stepVals, Ctx.preVals, if_neg (show c.circ.mode s _ k ≠ .mul from hm), onFirst_wires hD, formMsg]
  | w r | psi r | lam r => rfl
  | _ => simp [Step.attemptNo] at hst

theorem patch_ev {ι : Type} (φ : Form K A ι) (a : K) (xj x0 d : ι → A) :
    (⟨φ.lin, φ.cst + a • (φ.ev x0 - φ.ev (x0 + d))⟩ : Form K A ι).ev (xj + a • d) = φ.ev xj := by
  simp only [Form.ev, map_add, map_smul, smul_sub, smul_add]
  abel

structure SameAt (c c' : Ctx K A P) (s : Sid P A) : Prop where
  same : Both.Same c c'
  strm : c'.strm = c.strm
  forms : c'.circ.forms s = c.circ.forms s
  prods : c'.circ.prods s = c.circ.prods s
  masked : c'.chkMasked s = c.chkMasked s
  ends : c'.chkForms s = c.chkForms s
theorem SameAt.stepVals (h : SameAt c c' s) (hw : c.wires .none s pub pt' = c.wires .none s pub pt) (k : ℕ) :
    c'.stepVals .none s pub (.pre k) pt' = c.stepVals .none s pub (.pre k) pt := by
  have hm : c'.circ.mode = c.circ.mode := by obtain ⟨d, rfl⟩ := h.same.eq; rfl
  simp only [Ctx.stepVals, Ctx.preVals, same_wires h.same, hw, same_shapeOn h.same, h.forms, h.prods, hm]
theorem SameAt.checkOn (h : SameAt c c' s) (hw : c.wires .none s pub pt' = c.wires .none s pub pt) (k j : ℕ) (dg : Digest P A) :
    c'.checkOn .none s pub (.pre k) j dg pt' = c.checkOn .none s pub (.pre k) j dg pt := by
  have h1 : c'.digestW = c.digestW := by obtain ⟨d, rfl⟩ := h.same.eq; rfl
  have h2 : c'.circ.nu = c.circ.nu := by obtain ⟨d, rfl⟩ := h.same.eq; rfl
  simp only [Ctx.checkOn, Ctx.chkOn, Ctx.mkCheck, Ctx.chkPoint, h.stepVals hw, same_wires h.same, hw, same_shapeOn h.same,
    h.masked, h1, h2]
theorem SameAt.refl : SameAt c c s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem partVals_keys {st : Step} {ds : List ℕ} {k j : ℕ} {xs : List A} {key key' : ℕ → ℕ → A}
    (h : ∀ y ∈ padPairs .none s.f ds k j, key' y.1 y.2 = key y.1 y.2) :
    c.partVals .none s st ds k j xs key' = c.partVals .none s st ds k j xs key := by
  simp only [Ctx.partVals]
  refine List.map_congr_left fun v _ => ?_
  congr 3
  refine List.map_congr_left fun y hy => ?_
  simp only [Ctx.padAt, h y hy]
end Same

section Started
variable {c : Ctx K A P} {s : Sid P A} {pub : Pub P A}

theorem wires_congr (h1 : pub.deals = [pub.deal]) {pt pt' : ℕ → Header P A → Val → A}
    (h : ∀ d ∈ Ctx.counted .none s 1 pub.deal, ∀ v ∈ c.layout s [], pt d.1 d.2 v = pt' d.1 d.2 v) :
    c.wires .none s pub pt = c.wires .none s pub pt' := by
  refine Values.wire_congr fun b d hd v hv => ?_
  rw [h1] at hd
  cases b with
  | zero => exact h d hd v hv
  | succ b => simp [Ctx.countedAll] at hd

end Started

end Gyre.Async.Base
