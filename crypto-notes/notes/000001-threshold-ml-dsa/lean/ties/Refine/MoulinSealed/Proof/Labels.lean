import Refine.MoulinSealed.Statement.Labels
import Refine.MoulinSealed.Proof.Apart
import Refine.MoulinSealed.Proof.Base
/-! # The labels are spelled as in the model, and they differ -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority
variable {G : Setup} (R : Reading G)

theorem labels_differ : ∀ s ∈ layerLabels.map (·.2), ∀ t ∈ otherLabels.map (·.2), label s ≠ label t ∧ (label t).length ≤ 64 := by
  simp only [layerLabels, otherLabels, List.map_cons, List.map_nil]; decide +kernel
theorem view_short {th : Dig} {r} {l : Party G → Dig} (h : (R.common r).length < 2 ^ 60) (hl : R.listed.length ≤ 256) :
    Code.ShortParts [label "view", List.ofFn th, R.common r, R.listed.flatMap fun j => List.ofFn (l j : Dig)] := by
  have rows : (R.listed.flatMap fun j => List.ofFn (l j : Dig)).length ≤ 2 ^ 14 := by rw [List.length_flatMap]; simp; omega
  have lv : (label "view").length ≤ 64 := by decide +kernel
  simp only [Code.short_cons, List.length_ofFn]; exact ⟨by omega, by omega, by omega, rows.trans_lt (by norm_num), Code.short_nil⟩
theorem labels_spelled : ∀ x ∈ layerLabels ++ otherLabels, moulin_core.hash.labelled x.1 = label x.2 := by
  have one {l s} (h : Labels l s) : moulin_core.hash.labelled l = label s := h.labelled
  simp only [layerLabels, otherLabels, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨one (by unfold suite.SEALED_DRAW; exact names_toStr _ _), one (by unfold suite.SEALED_NONCE; exact names_toStr _ _),
   one (by unfold suite.SEALED_SECRET; exact names_toStr _ _), one (by unfold suite.SEALED_SEED; exact names_toStr _ _),
   one (by unfold suite.VIEW_TAG; exact names_toStr _ _), one (by unfold suite.FAILED_TAG; exact names_toStr _ _),
   one (by unfold suite.TAG_HASH; exact names_toStr _ _), one (by unfold suite.VIEW_STREAM; exact names_toStr _ _),
   one (by unfold suite.FAILED_STREAM; exact names_toStr _ _), one (by unfold suite.PRIVATE; exact names_toStr _ _),
   one (by unfold suite.VIEW; exact names_toStr _ _), one (by unfold suite.SOURCE; exact names_toStr _ _),
   one (by unfold suite.DRAW; exact names_toStr _ _), one (by unfold suite.COMMITTEE; exact names_toStr _ _),
   one (by unfold suite.RECORD; exact names_toStr _ _), one (by unfold suite.TASK; exact names_toStr _ _),
   one (by unfold suite.SESSION; exact names_toStr _ _), one (by unfold suite.SIGN; exact names_toStr _ _),
   one (by unfold suite.KEY_HASH; exact names_toStr _ _), one (by unfold suite.IMAGE; exact names_toStr _ _),
   one (by unfold suite.PAIR; exact names_toStr _ _), one (by unfold suite.SESSION_KEY; exact names_toStr _ _),
   one (by unfold suite.MESSAGE; exact names_toStr _ _), one (by unfold suite.ECHO; exact names_toStr _ _),
   one (by unfold suite.PAD; exact names_toStr _ _),
   one (by unfold suite.SEED; exact names_toStr _ _), one (by unfold suite.POINT; exact names_toStr _ _),
   one (by unfold suite.DEAL; exact names_toStr _ _), one (by unfold suite.OPEN_PAD; exact names_toStr _ _),
   one (by unfold suite.ROUND_PAD; exact names_toStr _ _), one (by unfold suite.FIELD_PAD; exact names_toStr _ _),
   one (by unfold suite.DITHER; exact names_toStr _ _), one (by unfold suite.AUDIT; exact names_toStr _ _),
   one (by unfold suite.TIE; exact names_toStr _ _), one (by unfold suite.SEALED_COINS; exact names_toStr _ _)⟩
theorem labels_distinct : ((layerLabels ++ otherLabels).map fun x => label x.2).Nodup := by
  rw [show ((layerLabels ++ otherLabels).map fun x => label x.2) = ((layerLabels ++ otherLabels).map (·.2)).map label from (List.map_map ..).symm]
  simp only [layerLabels, otherLabels, List.cons_append, List.nil_append, List.map_cons, List.map_nil]; decide +kernel
theorem labels_others (x f) (sx : Small R x) (hl : R.listed.length ≤ 256) (e : R.input x = some f) (w) (hw : w ∈ otherLabels) :
    (∀ k y, f ≠ .prf k (label w.2) y) ∧ (∀ y, f ≠ .g (label w.2) y) ∧
      ∀ parts : List Bytes, (∀ p ∈ parts, p.length < 2 ^ 60) → f ≠ .hash (encode (label w.2 :: parts)) := by
  have d (s) (hs : s ∈ layerLabels.map (·.2) := by simp [layerLabels]) := labels_differ s hs w.2 (List.mem_map_of_mem hw)
  rcases x with (_ | _ | _ | _ | ⟨h, t, s⟩) | ⟨k, _ | _ | ⟨_ | _, a, b, v⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ <;> cases e <;>
    refine ⟨fun _ _ u => ?_, fun _ u => ?_, fun parts hp u => ?_⟩ <;>
    simp only [reduceCtorEq, Fun.hash.injEq, Fun.g.injEq, Fun.prf.injEq, markLabel, coverLabel] at u <;>
    first | exact (d _).1 u.2.1 | exact (d _).1 u.1 | skip
  have short : ∀ l : List Bytes, (∀ p ∈ l, p.length < 2 ^ 60) → Code.ShortParts l := fun l => by
    induction l with
    | nil => exact fun _ => Code.short_nil
    | cons a l ih => exact fun h => Code.short_cons.2 ⟨by have := h a (by simp); omega, ih fun p m => h p (by simp [m])⟩
  have := (d "view").2
  exact (d "view").1 (List.cons.inj (Code.encode_inj (view_short R sx hl) (Code.short_cons.2 ⟨by omega, short _ hp⟩) u)).1
theorem labels_two (x) (v c : Bytes) (sx : Small R x) (hl : R.listed.length ≤ 256) (hv : v.length < 2 ^ 60) (hc : c.length < 2 ^ 60)
    (e : R.input x = some (.hash (encode [label "view", v, c]))) : False := by
  rcases x with (_ | _ | _ | _ | ⟨h, t, s⟩) | ⟨k, _ | _ | ⟨_ | _, a, b, v⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ <;>
    simp only [Reading.input, Option.some.injEq, reduceCtorEq, Fun.hash.injEq] at e
  have lv : (label "view").length ≤ 64 := by decide +kernel
  have := Code.encode_inj (view_short R sx hl) (by simp only [Code.short_cons]; exact ⟨by omega, by omega, by omega, Code.short_nil⟩) e
  simp at this
theorem labels_claim : LabelsClaim R := ⟨labels_spelled, labels_distinct, labels_others R, labels_two R⟩
end Refine.MoulinSealed
