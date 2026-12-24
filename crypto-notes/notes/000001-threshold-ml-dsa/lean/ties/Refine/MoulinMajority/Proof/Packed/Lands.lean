import Refine.MoulinMajority.Proof.Packed.Claims
open Moulin MoulinMajority MoulinMajority.Packed
/-! # The claims of a round land on the points that the reply gives -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Eng (RelationsIs Writing Pending PsAre)
variable {G : Setup} {t : MoulinMajority.Task G} {v : Bool → ℕ → Fp}

theorem psAre_of {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Fps l n f) : PsAre l ((List.range n).map f) :=
  PsAre.of_get (by simp [h.1]) fun i hi => by rw [List.getElem_map, List.getElem_range]; exact h.at hi
theorem fps_of {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : PsAre l ((List.range n).map f)) : Fps l n f :=
  Fps.of (by simpa using h.length) fun i hi => by have := h.get i hi; rwa [List.getElem_map, List.getElem_range] at this
variable {γ : ℕ → Broadcast G}
/-- What comes back for the claims of round m: nothing for those that lead, and a given point for each of the others. -/
def backAt (t : MoulinMajority.Task G) (v : Bool → ℕ → Fp) (m j : ℕ) : Fp :=
  if j < Packed.ahead t m then 0 else given t false m ((if m = 5 then polysPerVector t else 0) + (j - Packed.ahead t m)) v
/-- The claims of round m land. -/
theorem land_round (S : Packed.Shaped t γ) {m : ℕ} (h4 : 4 ≤ m) (h10 : m ≤ 10) {r : relations.Relations}
    (hr : RelationsIs r v (seenTo t γ (m - 1)) (waitAt t (γ 3) m) true) (back : Slice U64)
    (hb : Fps back.val (Packed.ahead t m + zeroed t m) (backAt t v m)) : relations.Relations.land r back ⦃ z =>
      Fps (show alloc.vec.Vec U64 from z.1).val (Packed.ahead t m + zeroed t m) (fun j => if j < Packed.ahead t m then 0 else out t m (j - Packed.ahead t m) v) ∧
      RelationsIs z.2 v (seenTo t γ m) [] false ⦄ := by
  have E := evals_at v
  have l1 := leading_length (t := t) (γ 3) m; have l2 := claims_length S h4 h10
  have ew : waitAt t (γ 3) m = leads t (γ 3) m ++ masked t (start t m) (claimsAt t m) := if_pos (by omega)
  have lw : (waitAt t (γ 3) m).length = Packed.ahead t m + zeroed t m := by simp [ew, leads, masked, l1, l2]
  have eo (j : ℕ) : out t m j v = plainValue t (start t m + j) v + given t false m ((if m = 5 then polysPerVector t else 0) + j) v := by
    rw [out]; split_ifs
    · rfl
    · rw [zero_add]; rfl
  refine spec_mono (Eng.land_spec hr back _ (psAre_of hb) (by simp [lw])) fun z ⟨h1, h2⟩ => ⟨fps_of (Eq.subst (motive := PsAre _) ?_ h1), seen_congr h2 ?_⟩
  · refine List.ext_getElem (by simp [lw]) fun j a b => ?_
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, ew, List.getElem_append, leads, masked, List.length_map, l1, backAt,
      List.getElem_zipIdx, zero_add]
    by_cases c : j < Packed.ahead t m
    · simp only [c, dif_pos, if_true]; exact add_zero _
    · simp only [c, dif_neg, if_false, not_false_eq_true, eo]
  · rw [show seenTo t γ m = seenTo t γ (m - 1 + 1) by congr 1; omega, seenTo_succ (by omega), show m - 1 + 1 = m by omega, List.map_append, List.map_append,
      checkedAt, if_neg (by omega), if_pos (by omega)]
    refine congrArg _ (List.ext_getElem (by simp [lw, less, l1, l2]) fun j a b => ?_)
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, ew, List.getElem_append, leads, masked, List.length_map, l1, backAt,
      List.getElem_zipIdx, zero_add, less]
    by_cases c : j < Packed.ahead t m
    · simp only [c, dif_pos, if_true, Pending.shown, landed, leading_l _ _ _ (List.getElem_mem _), sub_self]
    · simp only [c, dif_neg, if_false, not_false_eq_true, Pending.shown, landed, E.sub, eo]
      congr 1; ring
end Refine.Moulin.Packed
