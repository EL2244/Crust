import Fips204.Witness.Keccak
import Fips204.Witness.Statement
/-! # cSHAKE256 and KMACXOF256 on NIST's samples, by the twin of the sponge -/
namespace Fips204.Witness
open Twin Keccak
set_option maxRecDepth 100000

theorem map_sponge (r : ℕ) (hr : 0 < r ∧ r ≤ 200) (d : Fin 256) (hd : d.val < 128) (x : Bytes) (n : ℕ) (hn : n ≤ r) :
    (List.range n).map (sponge r d x) = integerToBytes (stream r d x 1) n := by
  unfold integerToBytes
  refine List.map_congr_left fun i hi => Fin.ext ?_
  rw [sponge_eq r hr d hd x 1 i (by simp at hi; omega)]
  simp

theorem map_cshake (N S X : Bytes) (h : ¬ (N = [] ∧ S = [])) (n : ℕ) (hn : n ≤ 136) :
    (List.range n).map (cshake256N N S X) =
      integerToBytes (stream 136 4 (bytepad (encodeString N ++ encodeString S) 136 ++ X) 1) n := by
  rw [cshake256N, if_neg h]
  exact map_sponge 136 (by omega) 4 (by decide) _ n hn

theorem xofs : Xofs := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cshake256, map_cshake _ _ _ (by simp [email, unhex, unhex.go]) 64 (by omega), bytepad_fun, encodeString_fun,
      leftEncode_fun]; decide +kernel
  · rw [cshake256, map_cshake _ _ _ (by simp [email, unhex, unhex.go]) 64 (by omega), bytepad_fun, encodeString_fun,
      leftEncode_fun]; decide +kernel
  · rw [kmacXof256, map_cshake _ _ _ (by simp) 64 (by omega), bytepad_fun, encodeString_fun, leftEncode_fun,
      rightEncode_fun]; decide +kernel
  · rw [kmacXof256, map_cshake _ _ _ (by simp) 64 (by omega), bytepad_fun, encodeString_fun, leftEncode_fun,
      rightEncode_fun]; decide +kernel
  · rw [kmacXof256, map_cshake _ _ _ (by simp) 64 (by omega), bytepad_fun, encodeString_fun, leftEncode_fun,
      rightEncode_fun]; decide +kernel

/-! ## TurboSHAKE on one block: the last twelve rounds -/

theorem rep_turns12 {n A} (h : Rep n A) : Rep (turns (cs.drop 12) n) (keccakP 12 A) := by
  have e : cs.drop 12 = ((List.range 12).map fun i => constant (24 - 12 + i)).map (·.toNat) := by decide +kernel
  rw [e, keccakP_form (by decide)]; exact h.turns _

/-- A message shorter than the rate is absorbed in one block. -/
theorem turbo_eq (r : ℕ) (hr : 0 < r ∧ r ≤ 200) (d : Fin 256) (x : Bytes) (hx : x.length < r)
    (i : ℕ) (hi : i < r) : (spongeP r 12 d x i).val = turns (cs.drop 12) (mix (pad r d x) 0 0) / 256 ^ i % 256 := by
  have l : (pad r d x).length = r := by
    have hm : x.length % r = x.length := Nat.mod_eq_of_lt hx
    simp only [pad, hm, List.length_append]
    split_ifs <;> simp <;> omega
  have hP : part (pad r d x) (r * 0) r = pad r d x := by simp [part, List.take_of_length_le l.le]
  rw [spongeP, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Function.iterate_zero, id, absorbP, l, Nat.div_self hr.1,
    List.range_one, List.foldl_cons, List.foldl_nil, hP]
  exact (rep_turns12 (rep_zero.mix (pad r d x) (i := 0) (by omega))).read i (by omega)

theorem map_turbo (r : ℕ) (hr : 0 < r ∧ r ≤ 200) (d : Fin 256) (x : Bytes) (hx : x.length < r)
    (n : ℕ) (hn : n ≤ r) : (List.range n).map (spongeP r 12 d x) = integerToBytes (turns (cs.drop 12) (mix (pad r d x) 0 0)) n := by
  unfold integerToBytes
  refine List.map_congr_left fun i hi => Fin.ext ?_
  rw [turbo_eq r hr d x hx i (by simp at hi; omega)]
  simp

theorem turbos : Turbos := by
  refine ⟨?_, ?_⟩
  · rw [turboShake128, map_turbo 168 (by omega) _ [] (by simp) 32 (by omega)]; decide +kernel
  · rw [turboShake256, map_turbo 136 (by omega) _ [] (by simp) 64 (by omega)]; decide +kernel

end Fips204.Witness
