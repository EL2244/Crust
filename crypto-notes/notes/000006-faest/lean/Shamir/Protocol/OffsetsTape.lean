import Shamir.Protocol.OffsetsDefs
import Rep3.Protocol.Strings
/-! A change of streams is an xor with a constant. -/
namespace Faest.Shamir.Off
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat}

def enc (ids : List (StreamId n)) (B : Nat) (δ : Streams n) : BitVec (ids.length * B) :=
  bvOfFn _ fun m => (ids[m / B]?).elim false fun s => δ s (m % B)

theorem cut_enc (ids : List (StreamId n)) (B σ δ s k) (m : s ∈ ids) (h : k < B) :
    cut ids B (σ ^^^ enc ids B δ) s k = (cut ids B σ s k ^^ δ s k) := by
  have l := List.idxOf_lt_length_iff.2 m
  have p : 0 < B := by omega
  have q1 : (ids.idxOf s * B + k) / B = ids.idxOf s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt h, Nat.zero_add]
  have q2 : (ids.idxOf s * B + k) % B = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  have w : ids.idxOf s * B + k < ids.length * B := by
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this
    omega
  simp only [cut, h, decide_true, Bool.true_and, BitVec.getLsbD_xor, enc, getLsbD_bvOfFn, w, q1, q2,
    List.getElem?_eq_getElem l, List.getElem_idxOf, Option.elim]

theorem cut_out (ids : List (StreamId n)) (B σ σ' s k) (m : s ∉ ids) : cut ids B σ s k = cut ids B σ' s k := by
  have l : ids.length ≤ ids.idxOf s := Nat.le_of_not_lt fun x => m (List.idxOf_lt_length_iff.1 x)
  have w : ids.length * B ≤ ids.idxOf s * B + k := Nat.le_trans (Nat.mul_le_mul_right B l) (Nat.le_add_right ..)
  simp only [cut, BitVec.getLsbD_of_ge _ _ w]

end Faest.Shamir.Off
