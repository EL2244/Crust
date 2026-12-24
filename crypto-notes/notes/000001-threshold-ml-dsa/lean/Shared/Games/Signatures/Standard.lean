import Fips204.Proof.Model
import Fips204.Proof.RoundTrips
import Shared.Games.Signatures.BytesOneRime
import Shared.Games.Signatures.FormatHint
import Shared.Games.Signatures.FormatZ
/-! # The bytes of a signature of the games -/
noncomputable section
namespace Shared.Games.SigBytes
section
open Classical Common Fips204
theorem number_drop : ∀ (y : Bytes) (a : ℕ), Pack.number (y.drop a) = Pack.number y / 2 ^ (8 * a)
  | _, 0 => by simp
  | [], _ + 1 => by simp
  | x :: y, a + 1 => by
    rw [List.drop_succ_cons, number_drop y a, Pack.number_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ _), ← Nat.div_div_eq_div_mul]
    congr 1; have := x.isLt; omega
theorem number_take : ∀ (y : Bytes) (n : ℕ), Pack.number (y.take n) = Pack.number y % 2 ^ (8 * n)
  | _, 0 => by simp [Nat.mod_one]
  | [], _ + 1 => by simp
  | x :: y, n + 1 => by
    rw [List.take_succ_cons, Pack.number_cons, number_take y n, Pack.number_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ _), Nat.mod_mul]
    have := x.isLt
    congr 1
    · omega
    · congr 2; omega
theorem cut_field (M a n c : ℕ) (h : a + c ≤ n) : M % 2 ^ n / 2 ^ a % 2 ^ c = M / 2 ^ a % 2 ^ c := Nat.eq_of_testBit_eq fun i => by
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases l : i < c <;> simp [l]; omega
theorem strong_decode {sig ct z h} (l : sig.length = 3309) (e : sigDecode ml65 sig = (ct, z, some h)) :
    Strong.sigDecode sig = some (toSig ct z h) := by
  simp only [sigDecode, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have m : 32 * (1 + bitlen (ml65.gamma1 - 1)) = 640 := by decide +kernel
  have p : Fips204.part sig (ml65.lambda / 4 + 32 * (1 + bitlen (ml65.gamma1 - 1)) * ml65.l) (ml65.omega + ml65.k) = sig.drop 3248 := by
    rw [m]; exact List.take_of_length_le (by show (sig.drop 3248).length ≤ 61; simp [l])
  rw [p] at e3
  obtain ⟨H, t⟩ := (hintBitUnpack_eq_some _ h).1 e3
  have u : Strong.unpackH true true (sig.drop 3248) = some (toVec h) := by
    refine (if_pos ⟨H.1, fun _ => H.2.1, fun _ => H.2.2⟩).trans (congrArg some (funext fun c => ?_))
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    refine Iff.trans ?_ (t c.divNat c.modNat).symm
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => Fin.ext_iff.symm
  rw [Strong.sigDecode_form, if_pos l, u, Option.map_some, toSig, ← e1, ← e2]
  refine congrArg some (congrArg₂ (Sig.mk · · _) rfl (funext fun i => ?_))
  have g : bitlen (ml65.gamma1 - 1 + ml65.gamma1) = 20 := by decide +kernel
  have k := i.modNat.isLt
  have d := i.divNat.isLt
  have v : i.val = 256 * i.divNat.val + i.modNat.val := by simp [Nat.div_add_mod]
  show _ = (((Vector.ofFn _)[i.divNat][i.modNat] : ℤ) : Fq)
  rw [Fin.getElem_fin (Vector.ofFn _), Vector.getElem_ofFn, bitUnpack_get, g, m, Fips204.part, number_take, number_drop, cut_field _ _ _ _ (by omega),
    Nat.div_div_eq_div_mul, ← pow_add]
  show (524288 : Fq) - ((Pack.number ((sig.drop 48).take 3200) / 2 ^ (20 * i.val) % 2 ^ 20 : ℕ) : Fq) = _
  rw [number_take, number_drop, cut_field _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add,
    show 8 * 48 + 20 * i.val = 8 * (ml65.lambda / 4 + 640 * i.divNat.val) + 20 * i.modNat.val by
      show _ = 8 * (48 + _) + _; omega]
  push_cast; rfl

end
section
open Common Finset Shared.Games.Strong.HintBytes Shared.GamesMoulin.Strong Shared.Games.Strong.Format
/-- The encoding in closed form: c~, the packed values 2^19 - z, and the hints. -/
def sigBytes (s : Sig) : Bytes :=
  s.ct ++ bitPack 20 (fun i => (524288 - centred s.z i).toNat) ++ bytes' (places' s.h)
theorem bitPack_z (a : Fin 1280 → ℕ) : bitPack 20 a = bytesOf' (fieldsOf' a) 3200 := by
  have : fieldsOf' a = ∑ i, a i * 2 ^ (20 * i.val) := by
    rw [fieldsOf', Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn]
    simp only [List.get_ofFn, ← pow_mul]
    exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i => by rw [finCongr_apply, Fin.val_cast]
  rw [this]; rfl
theorem sigBytes_length {s : Sig} (h : s.ct.length = 48) : (sigBytes s).length = 3309 := by
  simp only [sigBytes, List.length_append, h, bitPack, bytes', List.length_ofFn]
/-- Decoding reads the bytes of a signature back. -/
theorem decode_sigBytes {s : Sig} (h : s.ct.length = 48) (hz : ∀ i, -524288 < centred s.z i ∧ centred s.z i ≤ 524288)
    (hc : #{i | s.h i} ≤ 55) : GamesMoulin.Strong.sigDecode (sigBytes s) = some s := by
  obtain ⟨tests, hm⟩ := bytes_spec' _ (places_sorted' s.h) (fun _ => places_lt' s.h)
    ((length_places' s.h).le.trans hc)
  have lz : (bitPack 20 fun i => (524288 - centred s.z i).toNat).length = 3200 := List.length_ofFn
  have small (i) : (524288 - centred s.z i).toNat < 2 ^ 20 := by have := hz i; omega
  have ez : unpackZ (bitPack 20 fun i => (524288 - centred s.z i).toNat) = s.z := funext fun i => by
    rw [unpackZ, bitPack_z, ofDigits_bytesOf', Nat.mod_eq_of_lt (fieldsOf_lt' _ small), field_fieldsOf' _ small]
    exact (unpack_field' (hz i)).2
  rw [GamesMoulin.Strong.sigDecode_form, if_pos (sigBytes_length h), sigBytes, List.drop_left' (by rw [List.length_append, h, lz] : _ = 3248),
    Strong.unpackH_eq', if_pos tests, Option.map_some, List.append_assoc, List.take_left' h, List.drop_left' h, List.take_left' lz, ez,
    show Strong.marks' _ = s.h from funext fun c => Bool.eq_iff_iff.2 ((hm c).trans (mem_places' s.h c))]
end
open Classical Common Finset Fips204
theorem toVec_polys {n : ℕ} {α : Type} (v : Vec n α) : toVec (Standard.polys v) = v := funext fun i => by
  simp only [toVec, Standard.polys, Fin.getElem_fin, Vector.getElem_ofFn]
  exact congrArg v (finProdFinEquiv.apply_symm_apply i)
theorem encode_eq {s : Common.Sig} (h : s.ct.length = 48) (hz : ∀ i, -524288 < centred s.z i ∧ centred s.z i ≤ 524288)
    (hc : #{i | s.h i} ≤ 55) : sigEncode ml65 s.ct (Standard.polys (centred s.z)) (Standard.polys s.h) = sigBytes s := by
  obtain ⟨l, e⟩ := (roundTrips_hold ml65 (.inr (.inl rfl))).2.2 s.ct (Standard.polys (centred s.z))
    (Standard.polys s.h) h (fun i j => by
      simp only [Standard.polys, Fin.getElem_fin, Vector.getElem_ofFn]; exact hz _)
    (by rw [← weight_toVec, toVec_polys]; exact hc)
  have one := strong_decode l e
  rw [toSig, toVec_polys, toVec_polys, show Common.modq (centred s.z) = s.z from funext fun _ => ZMod.coe_valMinAbs _] at one
  exact GamesRime.Strong.oneString _ _ _ one (decode_sigBytes h hz hc)
theorem encode_length {ct : Bytes} (h : ct.length = 48) (z : Vector R 5) (x : Vector R2 6) :
    (sigEncode ml65 ct z x).length = 3309 := by
  have g : bitlen (ml65.gamma1 - 1 + ml65.gamma1) = 20 := by decide +kernel
  rw [sigEncode_form, List.length_append, List.length_append, h, hintBitPack_length, List.length_flatMap]
  simp only [bitPack_length, g, List.map_const', Vector.length_toList, List.sum_replicate]; rfl
end Shared.Games.SigBytes
