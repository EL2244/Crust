import Model.Program
import Model.Engine
import Model.Main
set_option exponentiation.threshold 400
set_option linter.unusedSectionVars false
namespace MM.Pg
open Lean.Grind Fields

/-- The relations have the widths of keySeg, and n columns hold them. -/
def InCols (n : Nat) (sh : List Sh) : Prop := sh.map (·.2) = Grid.spread keySeg ∧ Grid.width 972 keySeg ≤ n
attribute [local irreducible] keySeg in
theorem toLog_takes {F E V : Type} [Field F] [Field E] {Y : Layout F E V} (φ : Pl → V) {L : List (Ent F)} (zp : Nat → F) (e1 : Y.M1 = 972)
    (e2 : Y.seg = keySeg) (h : InCols Y.M2 (L.map Ent.sh)) : Y.Takes (toLog φ L zp) := by
  unfold Layout.Takes
  rw [e1, e2]
  refine ⟨by decide, h.2, ?_, (Grid.wide_spread keySeg 0).mono fun r _ => ?_⟩
  · rw [← Grid.spread_length, ← h.1, List.length_map, List.length_map]; rfl
  · rw [← h.1, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    cases e : L[r]? with
    | none => simp only [toLog, e]; exact Nat.zero_le _
    | some x => rw [toLog_rel φ zp e]; simp only [mapR, List.length_map, Ent.rel_prods]; exact Nat.le_refl _
attribute [local irreducible] List.replicate in
theorem keygen_spread : keygenShape.flatten.map (·.2) = Grid.spread keySeg := by
  have r : ∀ a b c x : Nat, a = b + c → List.replicate a x = List.replicate b x ++ List.replicate c x := fun a b c x h => by
    rw [h, List.replicate_append_replicate]
  simp only [keygenShape, keySeg, Grid.spread, W1, List.flatten_cons, List.flatten_nil, List.map_append, List.map_replicate, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [r 28092 18728 9364 1 rfl, r 9364 7800 1564 1 rfl, r 1380 736 644 1 rfl, r 644 368 276 1 rfl, r 276 184 92 1 rfl, r 165 92 73 0 rfl,
    r 4380 2336 2044 1 rfl, r 2044 1168 876 1 rfl, r 876 584 292 1 rfl]
  simp only [List.append_assoc]

structure Fits {F : Type} [Field F] (z : Sizes) (φ : Pl → Nat ⊕ Nat) (ns ni : Nat) (L : List (Ent F)) : Prop where
  chain : Chain ns ni (cnt3 0 0 0) L
  placed : Placed (Avail ns ni (after (cnt3 0 0 0) (L.map Ent.sh))) φ z.nsm z.nP
  R_le : L.length ≤ z.R
  M_le : InCols z.M2 (L.map Ent.sh)

section
variable {F : Type} [Field F]

theorem fits_of {z : Sizes} {φ : Pl → Nat ⊕ Nat} {ns ni r : Nat} {L : List (Ent F)} {sh : List Sh} {c : Cnt}
    (h1 : L.map Ent.sh = sh) (h2 : Chain ns ni (cnt3 0 0 0) L) (c2 : sh.length = r) (c3 : sh.map (·.2) = Grid.spread keySeg)
    (c4 : after (cnt3 0 0 0) sh = c) (pl : Placed (Avail ns ni c) φ z.nsm z.nP) (hr : r ≤ z.R) (hm : Grid.width 972 keySeg ≤ z.M2) :
    Fits z φ ns ni L := by
  subst h1 c2 c4
  exact ⟨h2, pl, by simpa using hr, c3, hm⟩

attribute [local irreducible] keygenShape keygen List.replicate in
theorem keygen_fits [DecidableEq F] (C : Consts F) (zp : Nat → F) :
    Fits Sizes.keygen keygenPlace 18728 0 ((keygen C).log zp) :=
  fits_of ((good_keygen C).log zp).1 ((good_keygen C).log zp).2.1 keygen_counts.2.1 keygen_spread keygen_counts.2.2.2
    keygen_placed.1 (by decide +kernel) (by decide +kernel)

/-- The opened values in one row, from the Sums xs of the rounds, whose lengths are ns. -/
def rowOf : List Nat → List (Nat → F) → Nat → F
  | n :: ns, x :: xs, t => if t < n then x t else rowOf ns xs (t - n)
  | _, _, _ => 0

theorem rowOf_take (ns : List Nat) (xs : List (Nat → F)) (r u : Nat) (h : u < (ns.take r).sum) :
    rowOf ns (xs.take r) u = rowOf ns xs u := by
  induction r generalizing ns xs u with
  | zero => simp at h
  | succ r ih =>
    cases ns with
    | nil => simp at h
    | cons n ns =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [List.take_succ_cons, List.sum_cons, rowOf] at h ⊢
        split
        · rfl
        · exact ih ns xs _ (by omega)

theorem Good.round_stable {α : Type} {ns ni : Nat} {P : Circ F α} {shs : List (List Sh)} {Q : α → Prop}
    (h : Good ns ni P (cnt3 0 0 0) shs Q) (xs : List (Nat → F)) (r : Nat) :
    (P.run (rowOf (shs.map List.length) (xs.take r)) 0 (cnt3 0 0 0)).1[r]? =
      (P.run (rowOf (shs.map List.length) xs) 0 (cnt3 0 0 0)).1[r]? := by
  have := P.causal (rowOf (shs.map List.length) (xs.take r)) (rowOf (shs.map List.length) xs) 0 (cnt3 0 0 0) r fun u hu => by
    apply rowOf_take
    rw [← (h.run (rowOf (shs.map List.length) (xs.take r)) 0).1, List.map_map, ← List.map_take]
    rw [Nat.zero_add, List.length_flatten] at hu
    simpa [Function.comp_def] using hu
  have e := congrArg (·[r]?) this
  simpa [List.getElem?_take] using e

end

end MM.Pg
