import Kem.Standard
import Kem.ZeroSeed
/-! The premise on SampleNTT holds for the key of the seed of zeros. -/
namespace Threshold.Kem
open Standards Standards.Fips203 OnLists Threshold.Keccak
attribute [local instance] kem

/-- n blocks of output from the state A. -/
def blocks (rate : Nat) : Nat → State → Bytes
  | 0, _ => []
  | n + 1, A => (List.range rate).map (byte A) ++ blocks rate n (flatF A)
theorem blocks_eq {rate : Nat} (h : 0 < rate) (n : Nat) (A : State) :
    (List.range (rate * n)).map (fun p => byte (Nat.repeat flatF (p / rate) A) (p % rate)) = blocks rate n A := by
  have r (m) (A : State) : Nat.repeat flatF (m + 1) A = Nat.repeat flatF m (flatF A) := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg flatF ih
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, List.range_add, List.map_append, List.map_map, blocks, ← ih]
    refine congr (congrArg _ (List.map_congr_left fun p m => ?_)) (List.map_congr_left fun p _ => ?_)
    · rw [Nat.div_eq_of_lt (List.mem_range.1 m), Nat.mod_eq_of_lt (List.mem_range.1 m)]; rfl
    · simp only [Function.comp, Nat.add_div_left _ h, Nat.add_mod_left, r]
theorem rows {P : Nat → Prop} {n : Nat} (h : n ≤ 4) (a : ∀ i < n, i = 0 → P i) (b : ∀ i < n, i = 1 → P i) (c : ∀ i < n, i = 2 → P i)
    (d : ∀ i < n, i = 3 → P i) (i : Nat) (x : i < n) : P i :=
  (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega).elim (a i x) (·.elim (b i x) (·.elim (c i x) (d i x)))
set_option maxHeartbeats 4000000 in
theorem full_zero : Full (Fips203.G ((0 : 𝔹 32).toList ++ [BitVec.ofNat 8 k])).1 := by
  have x (M : Bytes) : flatSha 168 31 840 M = blocks 168 5 _ := blocks_eq (by decide) 5 _
  have g := (G_std ((0 : 𝔹 32).toList ++ [BitVec.ofNat 8 k])).1
  unfold Full
  simp only [← g, KemArrays.sha_G, KemArrays.sha_128, G, sha_flat, x]
  exact rows (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Threshold.Kem
