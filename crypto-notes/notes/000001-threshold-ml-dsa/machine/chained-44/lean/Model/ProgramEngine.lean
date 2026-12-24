import Model.Program
import Model.Engine
import Model.Main
set_option linter.unusedSectionVars false
namespace MM.Pg
open Lean.Grind Fields

structure Fits {F : Type} [Field F] (z : Sizes) (φ : Pl → Nat ⊕ Nat) (ns ni : Nat) (L : List (Ent F)) : Prop where
  chain : Chain ns ni (cnt3 0 0 0) L
  placed : Placed (Avail ns ni (after (cnt3 0 0 0) (L.map Ent.sh))) φ z.nsm z.nP
  R_le : L.length ≤ z.R
  M_le : ((L.map Ent.sh).map (·.2)).sum ≤ 972 * z.M2

section
variable {F : Type} [Field F]

theorem fits_of {z : Sizes} {φ : Pl → Nat ⊕ Nat} {ns ni r m : Nat} {L : List (Ent F)} {sh : List Sh} {c : Cnt}
    (h1 : L.map Ent.sh = sh) (h2 : Chain ns ni (cnt3 0 0 0) L) (c2 : sh.length = r) (c3 : (sh.map (·.2)).sum = m)
    (c4 : after (cnt3 0 0 0) sh = c) (pl : Placed (Avail ns ni c) φ z.nsm z.nP) (hr : r ≤ z.R) (hm : m ≤ 972 * z.M2) :
    Fits z φ ns ni L := by
  subst h1 c2 c3 c4
  exact ⟨h2, pl, by simpa using hr, hm⟩

attribute [local irreducible] keygenShape keygen List.replicate in
theorem keygen_fits [DecidableEq F] (C : Consts F) (zp : Nat → F) :
    Fits Sizes.keygen keygenPlace 13778 0 ((keygen C).log zp) :=
  fits_of ((good_keygen C).log zp).1 ((good_keygen C).log zp).2.1 keygen_counts.2.1 keygen_counts.2.2.1 keygen_counts.2.2.2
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
