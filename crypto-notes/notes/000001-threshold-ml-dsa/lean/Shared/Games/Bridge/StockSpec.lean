import Common.MLDSA
import Common.Standard.Decode
open Common
noncomputable section
namespace Shared.Games.Groups.Stock
open Classical Finset Function
open Standards.Fips204 (ML_DSA_87)
abbrev Key := (Fin 32 → Fin 256) × (Fin 8 → Fin 7 → Fin 256 → Fq) × Vec 8 (Fin 1024)
/-- pkEncode (Algorithm 22). -/
def Key.encode (pk : Key) : Bytes := Standard.pkEncode ML_DSA_87 pk.1 pk.2.2
/-- SampleInBall (Algorithm 29) at τ = 60, on an answer of 256 bytes. -/
def ball (o : Out) : Fin 256 → ℤ := fun k => ((List.ofFn o).drop 8 |>.foldl (fun (c, i) (j : Fin 256) =>
  if i < 256 ∧ j.val ≤ i then (update (update c i (c j)) j (if (o (.ofNat _ ((i - 196) / 8))).val.testBit
    ((i - 196) % 8) then -1 else 1), i + 1) else (c, i)) (fun _ : ℕ => (0 : ℤ), 196)).1 k
/-- Verify_internal (Algorithm 8), for a key that carries its matrix. -/
def verify (pk : Key) (msg y : Bytes) : P Prop :=
  (Standard.sigDecode ML_DSA_87 y).elim (pure False) fun s => do
    let z : Vec 7 Fq := s.2.1
    let tr ← call pk.encode
    let mu := take 64 (← call (take 64 tr ++ msg))
    let c := ball (← call s.1)
    let az : Vec 8 Fq := fun i => ∑ j, ringMul (pk.2.1 i.divNat j) z j i.modNat
    let w1 := fun i => useHint (s.2.2 i) ((az - scale c fun i => ((pk.2.2 i).val * 2 ^ 13 : Fq)) i)
    pure (size (centred z) < 524288 - 120 ∧ s.1 = take 64 (← call (mu ++ Standard.w1Encode ML_DSA_87 w1)))
/-- The first `n` bytes, with zeros where the string is shorter. -/
def padded (n : ℕ) (x : Bytes) : Vector (BitVec 8) n := .ofFn fun i => .ofFin (x.getD i 0)

theorem Key.encode_form (pk : Key) : pk.encode = List.ofFn pk.1 ++ bitPack 10 fun i => pk.2.2 i := by
  unfold bitPack; exact Standard.pkEncode_eq ML_DSA_87 pk.1 pk.2.2
theorem w1_form (w1 : Vec 8 (ZMod 16)) : Standard.w1Encode ML_DSA_87 w1 = bitPack 4 fun i => (w1 i).val := by
  unfold bitPack; exact Standard.w1Encode_eq ML_DSA_87 w1 rfl
theorem sigDecode_head {y : Bytes} {s} (h : Standard.sigDecode ML_DSA_87 y = some s) : s.1 = y.take 64 := by
  rw [Standard.sigDecode_eq _ rfl] at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · cases h
theorem padded_self {n : ℕ} {x : Bytes} (h : x.length = n) : Standard.toBytes (padded n x).toList = x :=
  List.ext_getElem (by simp [Standard.toBytes, h]) fun i _ l => by simp [Standard.toBytes, padded, l]
theorem padded_head {n m : ℕ} {v : Vector (BitVec 8) m} {x : Bytes} (a : v.toList = (padded n x).toList.take m) (i : Fin m) :
    v[i].toFin = x.getD i 0 := by
  have := List.getElem_of_eq a (i := i) (by rw [Vector.length_toList]; exact i.isLt)
  simp only [padded, Vector.getElem_toList, List.getElem_take, Vector.getElem_ofFn] at this
  exact congrArg BitVec.toFin this
open Agree.MlDsa Standards Standard in
theorem field_padded {c n s a m j : ℕ} (x : Common.Bytes) (h : s + a + m ≤ n) (hj : j * c + c ≤ 8 * m) :
    field c (part (padded n x).toList (s + a) m) j =
      Nat.ofDigits 256 ((x.drop s).map Fin.val) / 2 ^ (8 * a + j * c) % 2 ^ c := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_ofDigits, field, testBit_natOfBitsLsb, List.getElem?_take]
  by_cases ht : t < c
  · rw [if_pos ht, List.getElem?_drop, getElem_bits, decide_eq_true ht, Bool.true_and]
    generalize j * c = u at *
    rw [part, List.getElem?_take, if_pos (by omega), List.getElem?_drop, List.getElem?_drop,
      show s + (t + (8 * a + u)) / 8 = s + a + (u + t) / 8 by omega, show (t + (8 * a + u)) % 8 = (u + t) % 8 by omega,
      padded, Vector.toList_ofFn, List.getElem?_ofFn, dif_pos (by omega), List.getD_eq_getElem?_getD]
    rfl
  · simp [ht]
end Shared.Games.Groups.Stock
