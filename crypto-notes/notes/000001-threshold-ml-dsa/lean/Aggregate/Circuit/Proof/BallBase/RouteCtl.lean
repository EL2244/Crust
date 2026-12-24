import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.BallBase.RouteNet

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Route

def swAt (l v B : ℕ) : ℕ :=
  swOf l (8 * (if l < 3 then 2 * v + B / 2 ^ l % 2 else lowerPos (l - 3) v) + (if l < 3 then B - B / 2 ^ l % 2 * 2 ^ l else B))

end Aggregate.Circuit.Rounds.Circ.Route

namespace Aggregate.Circuit.Rounds.Circ.Route

theorem bool3 (D M X : Bool) : ((D && M) ^^ M ^^ (X && M)) = (M && (D ^^ true ^^ X)) := by
  cases D <;> cases M <;> cases X <;> rfl

end Aggregate.Circuit.Rounds.Circ.Route

namespace Aggregate.Circuit.Rounds.Circ.Route

theorem getLsbD_foldr_or_none {α : Type} (F : α → W) (y : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (F a).getLsbD y = false) → (l.foldr (fun a m => F a ||| m) 0).getLsbD y = false
  | [], _ => by simp
  | x :: l, h => by
      simp only [List.foldr_cons, BitVec.getLsbD_or, h x List.mem_cons_self, Bool.false_or]
      exact getLsbD_foldr_or_none F y l fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem mask8_bit (B' B i : ℕ) (hB' : B' < 8) (hB : B < 8) (hi : i < 8) :
    (0xff#64 <<< (8 * B')).getLsbD (8 * B + i) = decide (B' = B) := by
  rw [BitVec.getLsbD_shiftLeft]
  have h255 : (0xff#64).getLsbD (8 * B + i - 8 * B') = decide (8 * B + i - 8 * B' < 8) := by
    rw [BitVec.getLsbD_ofNat, show (0xff : ℕ) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases h : 8 * B + i - 8 * B' < 64 <;> simp [h] <;> omega
  rw [h255]
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

end Aggregate.Circuit.Rounds.Circ.Route
