import Selection.Spec.Laws.Deterministic
import Selection.Spec.Sdith.Signer
/-! The laws that the definitions for SDitH need. -/
namespace Selection.Sdith
open Faest Eval
variable {P : Params}

theorem place_link (pub : Pub P) (v : Bits) : (link pub v).drop 816 = v := by
  apply List.drop_left'
  simp [PK.bits, toBits]

theorem det_challengeAt (row : BitVec 256) (ctr : BitVec 32) : Deterministic (challengeAt (P := P) row ctr) := by
  unfold challengeAt
  split
  · refine det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => ?_
    split
    · exact det_bind (det_ask _) fun _ => trivial
    · trivial
  · exact det_bind (det_ask _) fun _ => trivial

theorem det_search (row : BitVec 256) (n : Nat) : Deterministic (search (P := P) row n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine det_bind (det_challengeAt _ _) fun r => ?_
    cases r
    · exact ih
    · trivial

theorem succ_ne_zero (P : Params) (x : Fin (2 ^ (P.tau * P.kappa) - 2 + 1)) :
    BitVec.ofNat (P.tau * P.kappa) (x + 1) ≠ 0 := by
  have h : 2 ≤ 2 ^ (P.tau * P.kappa) := by cases P <;> decide
  have := x.isLt
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this

end Selection.Sdith
