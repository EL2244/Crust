import Bridge.Proof.Base
/-! Both developments call the functions of note 000014. -/
namespace Bridge
open Threshold Fips204.Keccak Fips204.Adapt

theorem bits_nat (M : Octets) : _root_.Keccak.bits (nat M) = bits M := by
  rw [_root_.Keccak.bits, OnLists.bytes, nat, Octets.nat, List.map_map]
  exact congrArg _ (List.map_congr_left fun b _ => BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt b.isLt))
theorem place (i : ℕ) : 64 * (i / 64) + (Fin.ofNat 64 i).val = i := Nat.div_add_mod i 64
theorem same128 (M : Octets) (i : ℕ) : keccakOracle (.shake128, M.nat, i / 64) (.ofNat 64 i) = shake128 M i := by
  rw [keccakOracle, place, bits_nat]; unfold shake128 _root_.Keccak.octet; exact (Seal.wrap_eq _).symm
theorem same256 (M : Octets) (i : ℕ) : keccakOracle (.shake256, M.nat, i / 64) (.ofNat 64 i) = shake256 M i := by
  rw [keccakOracle, place, bits_nat]; unfold shake256 _root_.Keccak.octet; exact (Seal.wrap_eq _).symm

theorem sameHashes : SameHashes where
  shake128 := same128
  shake256 := same256
  cshake256 S M i h := by
    have e : _root_.Keccak.bits Keccak.custom = bits S := h ▸ bits_nat S
    rw [keccakOracle, place, cshake256]
    unfold cshake256N
    rw [dif_pos (e ▸ by decide +kernel)]
    simp only [e, bits_nat]; unfold _root_.Keccak.octet; exact (Seal.wrap_eq _).symm
  custom := ⟨Keccak.custom.map (.ofNat 256), by decide +kernel⟩
  real := congrArg₂ Fips204.Xof.mk (funext₂ same256) (funext₂ same128)
  onto X := by
    have back (x : Octets) : (nat x).map (Fin.ofNat 256) = x := by
      rw [nat, Octets.nat, List.map_map]; exact (List.map_congr_left fun b _ => Fin.ext (Nat.mod_eq_of_lt b.isLt)).trans (List.map_id _)
    refine ⟨fun p k => (if p.1 = .shake256 then X.H else X.G) (p.2.1.map (.ofNat 256)) (64 * p.2.2 + k), ?_⟩
    exact congrArg₂ Fips204.Xof.mk (funext fun x => funext fun i => by simp [back, Nat.div_add_mod])
      (funext fun x => funext fun i => by simp [back, Nat.div_add_mod])

end Bridge
