import Sponge.Def
import Fips.Lanes
/-! The sponge over π, block by block. -/
namespace MlDsa.Sponge

def absorb (π : St → St) (r : Nat) : Nat → St → Bytes → St
  | 0, s, _ => s
  | n + 1, s, P => absorb π r n (π (mix s (P.take r))) (P.drop r)
def lanesOf (s : St) : Keccak.State := Keccak.xorBlock (Array.replicate 25 0) (List.ofFn fun i => (s i).val)
theorem absorb_eq (π : St → St) (r n : Nat) (s : St) (P : Bytes) : absorb π r n s P =
    (List.range n).foldl (fun s i => π (mix s ((P.drop (r * i)).take r))) s := by
  induction n generalizing s P with
  | zero => rfl
  | succ n ih => simp [absorb, ih, List.range_succ_eq_map, List.foldl_map, Nat.mul_succ, Nat.add_comm]
theorem sponge_eq (π : St → St) (d M j) (i : Fin 64) : sponge π (d, M, j) i =
    Nat.repeat π ((64 * j + i) / rate d) (absorb π (rate d) ((padded d M).length / rate d) (fun _ => 0) (padded d M))
      (.ofNat 200 ((64 * j + i) % rate d)) := by
  rw [absorb_eq]; exact Keccak.over_eq π (by cases d <;> decide) (by decide) ..
end MlDsa.Sponge
