import MoulinProg.OTags
import MoulinProg.SActs
import MoulinProg.SFrame
/-! Small facts for the entries begin and phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem nil_of_size {a : Vec} (h : a.size = 0) : a.toList = [] := List.eq_nil_of_length_eq_zero (length_toList'.trans h)
theorem state_rep {size plan first next : Lang.Proc} {E : Engine (fun _ => True) size plan first next} {W : Num → Com} {U : Setup} {o : Ops}
    {P : SP} {pub sec : Vec} (h : State E W U o P pub sec) : Rep E W U o (some P) (pub.toList, sec.toList) ∧ 0 < pub.size :=
  ⟨h, h.1.elim (·.1) fun g => Nat.lt_of_lt_of_le (by decide) g.1.size.1⟩
theorem encM_tags (l : List (Place × Bytes)) (v : E2E.Vec) :
    encM ({ ent := v }, l) = body v ++ tagBytes l ∧ encM ({ tell := v }, l) = body v ++ tagBytes l := by
  have e : ids.flatMap (fun _ => ([] : Bytes)) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  have n : body .nil = [] := rfl
  constructor <;> simp only [encM, n, e, List.nil_append, List.append_nil, tagBytes]
theorem at_signers {U : Setup} {P : SP} (h : P.hd.kind = .batch) : (P.at U).G = (U.par P.hd).S ∧ (P.at U).f = (U.par P.hd).f ∧
    (U.par P.hd).places.take (U.par P.hd).S.length = (U.par P.hd).S := by
  simp [SP.at, h, Par.places]
theorem Does.args {q : Lang.Proc} {xs : List Nat} {bs : List Vec} {R : Nat → (Nat → Vec) → Prop} (h : q.Does O xs bs R) :
    ∀ xs' bs', xs' = xs → bs' = bs → q.Does O xs' bs' R := fun _ _ a b => a ▸ b ▸ h
theorem word_slice {a : Vec} {x : Nat} : Num.le (slice a x 8).toList 0 8 = word a x :=
  le_keep fun k hk => by rw [Nat.zero_add, rd_slice_lt hk]
theorem signers_le {R : Par} (ok : R.Ok) : R.S.length ≤ R.places.length ∧ R.S.length ≤ 128 := by
  refine ⟨by simp [Par.places], ?_⟩
  have := List.Nodup.length_le_of_subset (show R.S.Nodup from ok.S_sorted.imp fun x => Fin.ne_of_lt x)
    (l₂ := (List.finRange 256).filter (·.val < 128)) fun x hx => List.mem_filter.2 ⟨List.mem_finRange x, by simpa using ok.S_old x hx⟩
  rwa [show ((List.finRange 256).filter (·.val < 128)).length = 128 by decide +kernel] at this
theorem encM_sum (v : E2E.Vec) (l : List Bytes) : outOf (.msg { sum := v, encResps := l } [] []) = body v ++ l.flatten := by
  have e : ids.flatMap (fun _ => ([] : Bytes)) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  have n : body .nil = [] := rfl
  simp only [outOf, encM, n, e, List.nil_append, List.append_nil, List.flatMap_nil, List.flatten_nil]
end Threshold.JPf
