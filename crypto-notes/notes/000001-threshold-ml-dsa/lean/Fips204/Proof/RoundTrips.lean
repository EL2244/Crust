import Fips204.Proof.Canonical
/-! # Decoders undo encoders on the whole range of each encoding -/
namespace Fips204
variable {p : Params}

theorem skEncode_length (s : Secret p) (h1 : s.rho.length = 32) (h2 : s.K.length = 32) (h3 : s.tr.length = 64) :
    (skEncode p s).length = p.skLen := by
  have len (w : R) : (bitPack w p.eta p.eta).length = 32 * bitlen (2 * p.eta) := by rw [bitPack_length, two_mul]
  have len0 (w : R) : (bitPack w (2 ^ (d - 1) - 1) (2 ^ (d - 1))).length = 32 * d := by rw [bitPack_length, bitlens.2.2.2.2.2.2.1]; rfl
  simp only [skEncode, List.length_append, h1, h2, h3, length_flatMap_const _ _ _ len, length_flatMap_const _ _ _ len0,
    Vector.length_toList, Params.skLen]
  ring
theorem sigDecode_sigEncode (hp : Stock p) (ct : Bytes) (z : Vector R p.l) (h : Vector R2 p.k) (hl : ct.length = p.lambda / 4)
    (hz : Within (-p.gamma1) p.gamma1 z) (hw : weight h ≤ p.omega) :
    (sigEncode p ct z h).length = p.sigLen ∧ sigDecode p (sigEncode p ct z h) = (ct, z, some h) := by
  have b := zWidth hp
  have len (w : R) : (bitPack w (p.gamma1 - 1) p.gamma1).length = 32 * (1 + bitlen (p.gamma1 - 1)) := by rw [bitPack_length, b.1]
  have m := length_flatMap_const z.toList (bitPack · (p.gamma1 - 1) p.gamma1) _ len
  rw [Vector.length_toList] at m
  refine ⟨by rw [sigEncode, List.length_append, List.length_append, m, hl, hintBitPack_length, Params.sigLen]; ring, ?_⟩
  simp only [sigDecode, sigEncode, Prod.mk.injEq]
  refine ⟨by rw [List.append_assoc]; exact part_append_left _ _ hl, Vector.ext fun i hi => ?_, ?_⟩
  · rw [Vector.getElem_ofFn, List.append_assoc, part_append_right _ _ _ _ hl, part_flatMap _ _ _ len _ i (by simpa using hi),
      Vector.getElem_toList]
    refine bitUnpack_pack _ _ _ fun j => ?_
    have := hz ⟨i, hi⟩ j
    rw [b.2.1]
    simp only [Fin.getElem_fin] at this ⊢
    constructor <;> omega
  · rw [← Nat.add_zero (p.lambda / 4 + _), part_append_right _ _ _ _ (by rw [List.length_append, m, hl]), part, List.drop_zero,
      List.take_of_length_le (hintBitPack_length h).le, unpack_pack_hint b.2.2 h hw]

theorem roundTrips_hold : RoundTrips := fun _ hp =>
  ⟨fun rho t hl h => pk_trip rho t hl fun i j => by have := h i j; omega,
    fun s h1 h2 h3 n1 n2 h0 => ⟨skEncode_length s h1 h2 h3, skDecode_skEncode hp s ⟨h1, h2, h3⟩ n1 n2 h0⟩,
    sigDecode_sigEncode hp⟩
end Fips204
