import Refine.Seed.Proof.Hash
import Standards.Fips203.Lemmas
/-! The sampler on SHAKE128 is SampleNTT of FIPS 203 in note 000014. -/
namespace Refine.Seed.Hash
open Standards.Fips203

theorem kept_eq (M : Standards.Bytes) (t : ℕ) :
    kept (Fips204.Keccak.shake128 (M.map BitVec.toFin)) (2 * t) = (accepted M t).map (·.val) := by
  have s (i) : Fips204.Keccak.shake128 (M.map BitVec.toFin) i = (stream M i).toFin := by
    have e : Fips204.Adapt.bits (M.map BitVec.toFin) = Standards.bitsOfBytesLsb M :=
      congrArg Standards.bitsOfBytesLsb (by rw [Fips204.Adapt.bytesOut, List.map_map]; exact List.map_id M)
    have d : Fips204.Keccak.shake128 = fun M i =>
      Fips204.Adapt.last i (Standards.Fips202.SHAKE128 (Fips204.Adapt.bits M) _) := by with_unfolding_all rfl
    rw [d]
    beta_reduce
    rw [e, stream, SHAKE128, Vector.cast_rfl, Fips204.Adapt.last, Seal.wrap_eq, Standards.Fips202.Functions.text_SHAKE128]
  have a (l : List ℕ) : (l.filterMap accept).map (·.val) = l.filter (· < 3329) := by
    induction l with
    | nil => rfl
    | cons d l ih => by_cases h : d < 3329 <;> simp [accept, List.filter_cons, h, ih]
  rw [accepted, a, kept]
  congr 1
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.range_succ, List.flatMap_append, ← ih]
    simp [cand, candidates, s, show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1) / 2 = t by omega, Nat.mul_comm _ 256,
      Nat.mul_comm _ 16]

/-- On 34 bytes, the first 256 candidates below 3329 in the output of SHAKE128 are the result of SampleNTT. -/
theorem sample_standard (B : 𝔹 34) (l : List ℕ) :
    (∃ c, sample (Fips204.Keccak.shake128 (B.toList.map BitVec.toFin)) 256 c = some l) ↔
      ∃ â, SampleNTT B = some â ∧ l = â.toList.map (·.val) := by
  constructor
  · rintro ⟨c, h⟩
    have h := (sampler _ _ _ _ h).2.2 (2 * c) (by omega)
    rw [sample_kept, kept_eq, List.length_map] at h
    obtain ⟨n, e⟩ := Option.ite_none_right_eq_some.1 h
    refine ⟨⟨((accepted B.toList c).take 256).toArray, by simp [n]⟩, (SampleNTT_eq_some ..).2 ⟨c, List.take_prefix 256 _⟩, ?_⟩
    rw [← Option.some.inj e, ← List.map_take]; rfl
  · rintro ⟨â, h, rfl⟩
    obtain ⟨t, h⟩ := (SampleNTT_eq_some ..).1 h
    refine ⟨2 * t, ?_⟩
    rw [sample_kept, kept_eq, List.length_map, if_pos (by simpa using h.length_le), ← List.map_take,
      List.prefix_iff_eq_take.1 h, Vector.length_toList]

end Refine.Seed.Hash
