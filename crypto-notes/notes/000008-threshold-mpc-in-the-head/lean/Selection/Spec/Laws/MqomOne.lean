import Selection.Spec.Laws.Mqom
import Selection.Spec.MqomOne.Signer
/-! The two laws that a selection signature must satisfy, for MQOM with one tree. -/
namespace Selection.MqomOne
open Faest Eval Selection.Mqom
variable {P : Params}

theorem place_link (j : Nat) (pub : Pub P) (v : Bits) : place P j (link j pub v) = v := by
  match j with
  | 0 =>
    apply List.drop_left'
    rw [length_flatMap_const _ _ 256 (by simp [pairBits, toBits])]; simp
  | 1 =>
    apply List.drop_left'
    rw [List.length_append, length_flatMap_const _ _ 256 (by simp [toBits])]; simp [PK.bits, toBits]; omega
  | _ + 2 => rfl

theorem det_deriveChallenge (id : BitVec 256) (nonce : BitVec 32) :
    Deterministic (deriveChallenge (P := P) id nonce) := det_bind (Mqom.det_deriveChallenge _ _) fun _ => trivial

theorem det_search (id : BitVec 256) (n : Nat) : Deterministic (search (P := P) id n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine det_bind (det_deriveChallenge _ _) fun r => ?_
    cases r
    · exact ih
    · trivial

end Selection.MqomOne
