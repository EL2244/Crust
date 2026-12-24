import Oracle.Verify
import Lang.KeccakMath
/-! The verifier of the games against Verify_internal of note 000014. -/
namespace Threshold.Fips
open Standards Standards.Fips204 OnLists

/-- SHAKE128 and SHAKE256 as an oracle function gives them: bit i of an output lies in chunk i / 512. ML-DSA does not use SHA-3. -/
@[reducible] def functions (O : Lang.Oracle) : Fips202.Functions where
  SHA3_256 _ := 0
  SHA3_512 _ := 0
  SHAKE128 M _ := .ofFn fun i => (O (.shake128, _root_.Keccak.octets M, i / 512) (.ofNat 64 (i / 8))).val.testBit (i % 8)
  SHAKE256 M _ := .ofFn fun i => (O (.shake256, _root_.Keccak.octets M, i / 512) (.ofNat 64 (i / 8))).val.testBit (i % 8)
  extend _ _ _ _ _ _ := by simp

/-- The verifier returns a value under O. Unless it is none, for a stream that ran out, it is the value of Verify_internal over F
after the tests of length. ML-DSA-87 has k = 8. -/
def Agrees (O : Lang.Oracle) (F : Fips202.Functions) : Prop := ∀ pk M σ : Standards.Bytes, (k = 8 → M ≠ []) →
  ∃ r, Gives O (verify (nats pk) (nats M) (nats σ)) r ∧
    ∀ b, r = some b → LengthChecked (ML_DSA.Verify_internal (F := F) · (bitsOfBytesLsb M)) pk σ = some b

theorem gives_some {Q A α : Type} (O : Q → A) : ∀ {T : Skel.Prog Q A α}, NoCoin T → ∃ v, Gives O T v
  | .ret x, _ => ⟨x, rfl⟩
  | .ask q k, h => gives_some O (T := k (O q)) (h _)
  | .coin .., h => h.elim

theorem agrees {O : Lang.Oracle} [F : Fips202.Functions] (hH : ∀ x n, Sig.Encode.IsBytes x → Lang.stream O .shake256 x n = nats (H (bytes x) n).toList)
    (hG : ∀ x n, Sig.Encode.IsBytes x → Lang.stream O .shake128 x n = nats (G (bytes x) n).toList) : Agrees O F := fun pk M σ hM => by
  have real : Real (m := Orc) (hash .shake256) (hash .shake128) (Gives O) :=
    ⟨fun h => h, Gives.bind_iff.1, fun b h => (h.unique (Lang.hash_gives ..)).trans (hH _ _ b), fun b h => (h.unique (Lang.hash_gives ..)).trans (hG _ _ b)⟩
  obtain ⟨r, h⟩ := gives_some O (Orc.verify_noCoin (nats pk) (nats M) (nats σ))
  refine ⟨r, h, fun b e => ?_⟩
  rw [e, verify] at h
  try rw [if_neg (show nats M ≠ [] from fun z => hM rfl (List.map_eq_nil_iff.1 z))] at h
  exact real.verify (by decide) (by decide) pk M σ h

theorem stream_bits (O : Lang.Oracle) (d : Dom) (x : Bytes) (n : Nat) : Lang.stream O d x n = nats (bytesOfBitsLsb (n := n)
    (.ofFn fun i => (O (d, x, i / 512) (.ofNat 64 (i / 8))).val.testBit (i % 8))).toList := by
  have : ∀ j, (O (d, x, j)).bytes = (List.finRange 64).map fun i => (O (d, x, (64 * j + i.val) / 64) (.ofNat 64 (64 * j + i.val))).val :=
    fun j => List.map_congr_left fun i _ => by
      rw [show (64 * j + i.val) / 64 = j by omega, show Fin.ofNat 64 (64 * j + i.val) = i from Fin.ext (by simp)]
  rw [Lang.stream]
  simp only [this, Keccak.chunks_eq fun p => (O (d, x, p / 64) (.ofNat 64 p)).val, ← List.map_take, List.take_range]
  refine List.ext_getElem (by simp; omega) fun i _ h => Nat.eq_of_testBit_eq fun t => ?_
  have hi : i < n := by simpa using h
  simp only [nats, List.getElem_map, List.getElem_range, Vector.getElem_toList, BitVec.testBit_toNat]
  by_cases c : t < 8
  · rw [BitVec.getLsbD_eq_getElem c, getElem_bytesOfBitsLsb _ _ _ hi c, Vector.getElem_ofFn]
    simp only [show (8 * i + t) / 512 = i / 64 by omega, show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ t by omega)))

theorem verify_standard : Agrees keccakOracle .text := agrees (fun _ _ _ => Keccak.stream_H ..) fun _ _ _ => Keccak.stream_G ..
theorem verify_oracle (O : Lang.Oracle) : Agrees O (functions O) := by
  have e {x} (h : Sig.Encode.IsBytes x) : _root_.Keccak.octets (bitsOfBytesLsb (bytes x)) = x := (_root_.Keccak.Lanes.octets_bits _).trans (nats_bytes h)
  refine @agrees O (functions O) (fun x n h => ?_) fun x n h => ?_ <;> rw [stream_bits] <;>
    simp only [H, G, SHAKE128, SHAKE256, Vector.cast_rfl, Fips202.Functions.SHAKE128, Fips202.Functions.SHAKE256, e h]
end Threshold.Fips
