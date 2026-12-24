import Sylvanite.Spec.Lemmas.Code.Keccak
import Sylvanite.Gen.Shipped
import Sylvanite.Spec.Lemmas.Math.Fips202.IncrementalMore
import Sylvanite.Spec.Lemmas.Eqns.Spec.Hash
import Sylvanite.Spec.Lemmas.Eqns.Math.Fips202.Incremental
/-!
The Keccak code against the model of FIPS 202: the permutation on one and on four states, a byte xored into the state,
and bytes read from the absorbed state.
-/
open Aeneas Aeneas.Std sylvanite_core Shipped

namespace Sylvanite.Impl.Shake
open Fips202

@[step] theorem perm_spec (a : Array U64 25#usize) :
    Perm.f1600 a ⦃ r => wordsV r.val = keccakF (wordsV a.val) ⦄ := Keccak.f1600_spec a

@[step] theorem perm4_spec (a : Keccak.St4) :
    Perm.f1600x4 a ⦃ r => ∀ l < 4, laneV r.val l = keccakF (laneV a.val l) ⦄ := Keccak.f1600x4_spec a

theorem wordsV_getD (l : List U64) (i : ℕ) (hi : i < l.length) : (wordsV l).getD i 0#64 = U64.bv l[i] := by
  simp [wordsV, List.getD_eq_getElem?_getD, hi]

theorem set_xorByte (l : List U64) (n k : ℕ) (hk : k = n / 8) (hl : k < l.length) (x : Byte) (y : U64)
    (hy : y.bv = U64.bv l[k] ^^^ (x.setWidth 64 <<< (8 * (n % 8)))) :
    wordsV (l.set k y) = xorByte (wordsV l) n x := by
  subst hk
  rw [xorByte, wordsV_getD _ _ hl, ← hy, wordsV, wordsV, List.map_set]

/-- Byte `i` of the output for `m`. -/
def outByte (m : List Byte) (i : ℕ) : Byte :=
  (bytesOfState (iter (i / 136) (absorbed 136 0x1f#8 m))).getD (i % 136) 0#8

theorem slice_eq (m : List Byte) (i n : ℕ) :
    shake256Slice m i n = (List.range n).map fun j => outByte m (i + j) := by
  have hl : (shake256Slice m i n).length = n := length_slice (by omega) (by omega) ..
  apply ext_getD 0#8 (by simp [hl])
  intro j hj
  rw [hl] at hj
  rw [getD_map_range, if_pos hj]
  exact getD_slice (by omega) (by omega) _ _ _ _ _ hj

theorem cast_up (b : U8) : U64.bv (UScalar.cast .U64 b) = b.bv.setWidth 64 := UScalar.cast_bv_eq _ _
theorem cast_down (w : U64) : U8.bv (UScalar.cast .U8 w) = w.bv.setWidth 8 := UScalar.cast_bv_eq _ _

theorem laneOfBytes_bytesOfLane (w : Word) : laneOfBytes (bytesOfLane w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_laneOfBytes _ _ hz (by rw [length_bytesOfLane]), bytesOfLane, getD_map_range,
    if_pos (by omega), BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    show 8 * (z / 8) + z % 8 = z by omega]
  simp; omega

/-- The words of the first output block are the first words of the state after absorbing. -/
theorem shakeBlock_state (m : List Byte) (i : Fin 17) :
    Hash.shakeBlock m i = (absorbed 136 0x1f#8 m).getD i.val 0#64 := by
  have hi := i.2
  have hl : (shake256 m 136).length = 136 := by rw [shake256, Vector.length_toList]
  rw [← laneOfBytes_bytesOfLane ((absorbed 136 0x1f#8 m).getD i.val 0#64), Hash.shakeBlock, Hash.wordAt]
  congr 1
  apply ext_getD 0#8 (by rw [length_bytesOfLane, List.length_take, List.length_drop, hl]; omega)
  intro j hj
  have hj : j < 8 := by rw [List.length_take] at hj; omega
  rw [getD_take, if_pos hj, getD_drop, shake256_eq, getD_sponge (by omega) (by omega) _ _ _ _ (by omega),
    show (8 * i.val + j) / 136 = 0 by omega, iter, getD_bytesOfState, bytesOfLane, getD_map_range, if_pos hj,
    show (8 * i.val + j) % 136 / 8 = i.val by omega, show (8 * i.val + j) % 136 % 8 = j by omega]

theorem rate_words (s : Array U64 25#usize) :
    sponge.rate s ⦃ r => ∀ i : Fin 17, blockV r i = (wordsV s.val).getD i.val 0#64 ⦄ := by
  unfold sponge.rate
  step*
  intro i
  rw [wordsV_getD _ _ (by have := i.2; simp; omega)]
  subst_vars
  fin_cases i <;> simp [blockV]

end Sylvanite.Impl.Shake
