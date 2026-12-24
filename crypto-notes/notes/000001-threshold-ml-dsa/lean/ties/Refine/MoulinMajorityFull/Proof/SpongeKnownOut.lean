import Refine.MoulinMajorityFull.Proof.FipsPure
import Refine.MoulinMajorityFull.Proof.SpongeClaim
import Refine.MoulinMajorityFull.Proof.SpongeKnown
open Common.ExpandA
namespace Refine.MoulinMajorityFull.Keccak.Known
open Common (Bytes q)
open Shared.Games.Roster (field)
open Refine.MoulinMajorityFull.Keccak.Spec hiding State

def holdAll : List ℕ → (List ℕ → Bool) → Bool
  | [], k => k []
  | a :: l, k => hold a fun b => holdAll l fun m => k (b :: m)
theorem holdAll_eq : ∀ l k, holdAll l k = k l
  | [], _ => rfl
  | a :: l, k => by rw [holdAll, hold_eq, holdAll_eq l]
def run : ℕ → List ℕ → (List (List ℕ) → Bool) → Bool
  | 0, _, k => k []
  | n + 1, l, k => holdAll (fast l) fun s => run n s fun S => k (s :: S)
theorem run_eq : ∀ n l k, run n l k = k ((List.range n).map fun j => fast^[j + 1] l)
  | 0, _, _ => rfl
  | n + 1, l, k => by rw [run, holdAll_eq, run_eq n, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
def first (r : ℕ) (d : Fin 256) (M : Bytes) : List ℕ :=
  (xorBlock (Vector.replicate 25 0) (field (pad r d M) 0 r)).toList.map BitVec.toNat
def byteOf (r : ℕ) (S : List (List ℕ)) (i : ℕ) : ℕ :=
  ((S.getD (i / r) []).getD (i % r / 8) 0 % 2 ^ 64) >>> (8 * (i % r % 8)) % 256

theorem state_list (A : State) : state (A.toList.map BitVec.toNat) = A := Vector.ext fun i hi => by
  rw [state_get, List.getD_eq_getElem _ _ (by simpa using hi)]; simp
theorem iterate_eq (l : List ℕ) (h : l.length = 25) : ∀ n, keccakF^[n] (state l) = state (fast^[n] l) ∧ (fast^[n] l).length = 25
  | 0 => ⟨rfl, h⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (iterate_eq l h n).1]; exact fast_eq _ (iterate_eq l h n).2
theorem sponge_val {r n i : ℕ} (hr : r ≤ 200) (d : Fin 256) {M : Bytes} (hM : M.length < r) (hi : i < r * n) :
    (sponge r d M i).val = byteOf r ((List.range n).map fun j => fast^[j + 1] (first r d M)) i := by
  have hp : (pad r d M).length = r := by
    unfold pad
    rw [Nat.mod_eq_of_lt hM]
    dsimp only
    split <;> simp <;> omega
  have hq : i / r < n := by rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]; exact hi
  have hm : i % r < r := Nat.mod_lt _ (by omega)
  have ha : absorb r (pad r d M) = keccakF (state (first r d M)) := by
    rw [first, state_list, absorb, hp, Nat.div_self (by omega)]; rfl
  rw [sponge, ha, ← Function.iterate_succ_apply, (iterate_eq _ (by simp [first]) _).1, byteOf,
    List.getD_eq_getElem (List.map _ _) _ (by simpa using hq), List.getElem_map, List.getElem_range, readByte, lane,
    Vector.getElem?_eq_getElem (by omega), Option.getD_some, state_get, Fin.val_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]

def long (M : Bytes) : Bool := run 5 (first 168 0x1F M) fun S => Nat.ble 256 ((List.range 280).countP fun j =>
  Nat.blt (byteOf 168 S (3 * j) + 2 ^ 8 * byteOf 168 S (3 * j + 1) + 2 ^ 16 * (byteOf 168 S (3 * j + 2) % 128)) 8380417)
theorem of_long {p : Spot} (h : long (Tables.entryBytes p) = true) : 256 ≤ (taken (entryOut p)).length := by
  rw [long, run_eq, Nat.ble_eq] at h
  refine h.trans ?_
  have e : List.finRange 448 = (List.range 448).map (Fin.ofNat 448) := by decide +kernel
  rw [taken, ← List.countP_eq_length_filter, e, List.countP_map, show List.range 448 = List.range (280 + 168) from rfl, List.range_add,
    List.countP_append]
  refine (List.countP_congr fun j hj => ?_).le.trans (Nat.le_add_right ..)
  have hj := List.mem_range.1 hj
  have b (e : ℕ) (he : e < 3) := sponge_val (r := 168) (n := 5) (i := 3 * j + e) (by decide) 0x1F (M := Tables.entryBytes p)
    (by simp [Tables.entryBytes]) (by omega)
  rw [← b 1 (by decide), ← b 2 (by decide), ← Nat.add_zero (3 * j), ← b 0 (by decide)]
  simp only [Function.comp, triple, byte, entryOut, shake128, Fin.val_ofNat, Nat.mod_eq_of_lt (show j < 448 by omega),
    Nat.blt_eq, decide_eq_true_eq]
  rfl
def full (M : Bytes) : Bool := run 2 (first 136 0x1F M) fun S =>
  ((List.range' 8 248).map (byteOf 136 S)).foldl (fun i j => if i < 256 ∧ j ≤ i then i + 1 else i) 207 == 256
theorem of_full {M : Bytes} (hM : M.length < 136) (h : full M = true) : Fips.Full fun i => shake256 M i := by
  rw [full, run_eq, beq_iff_eq] at h
  unfold Fips.Full
  refine .trans ?_ h
  rw [Fips.rest_eq, List.foldl_map, List.foldl_map]
  refine List.foldl_ext _ _ _ fun a j hj => ?_
  rw [← sponge_val (by decide) 0x1F hM (by have := List.mem_range'_1.1 hj; omega), shake256]
end Refine.MoulinMajorityFull.Keccak.Known
