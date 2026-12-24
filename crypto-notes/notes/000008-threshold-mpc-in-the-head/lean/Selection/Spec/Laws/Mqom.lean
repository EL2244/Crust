import Selection.Spec.Laws.Deterministic
import Selection.Spec.Mqom.Signer
/-! The two laws that a selection signature must satisfy, for MQOM. -/
namespace Selection.Mqom
open Faest Eval
variable {P : Params}

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (n : Nat) (h : ∀ a, (f a).length = n) :
    (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; grind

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
    Deterministic (deriveChallenge (P := P) id nonce) := by
  refine det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => det_bind (det_ask _) fun _ => ?_
  split
  · exact det_bind (det_ask _) fun _ => trivial
  · trivial

theorem det_search (id : BitVec 256) (n : Nat) : Deterministic (search (P := P) id n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine det_bind (det_deriveChallenge _ _) fun r => ?_
    cases r
    · exact ih
    · trivial

end Selection.Mqom
