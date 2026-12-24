import FlatLedger.SignatureRows
/-! The permutation of the instance on a published vector: TurboSHAKE256 of the empty message with D = 0x1F (RFC 9861). -/
namespace TapeTheorems.Nesting
open FlatLedger.Gate
/-- The state after the call, as the number whose bit n is bit n of the state. -/
def after : ℕ :=
  0x2674ef999aebffdbe2d650c323ec367d693572429b68898fa00102ab789453d7fd1a230ab73255491f32636f9a1011bb80ed715e5ce0d939021aa5c453000b02594f8db2671a1b6470c763e58c36b8686b52d0f07668a0a0c7517f9a4bed720bbf787a3a747c71f5c985b850abc669c64a90f0e53b95515cf409dd0f3952f580eeaf893e0418066cb00d604755990dc21cec136ebbfaba2f007fdd06df326beb60ea912ee1c0ed11dbe7f8189af53510c663662cdc9576c513ae05f967ec02781c87eaaf9d327a36
open Standards.Fips202 Agree.Keccak Words.Field in
theorem vector : perm 3 (load (bits (0x1F + 0x80 * 2 ^ (8 * 135)))) = load (bits after) ∧
    (List.range 32).map (fun i => after / 256 ^ i % 256) =
      [0x36, 0x7A, 0x32, 0x9D, 0xAF, 0xEA, 0x87, 0x1C, 0x78, 0x02, 0xEC, 0x67, 0xF9, 0x05, 0xAE, 0x13,
       0xC5, 0x76, 0x95, 0xDC, 0x2C, 0x66, 0x63, 0xC6, 0x10, 0x35, 0xF5, 0x9A, 0x18, 0xF8, 0xE7, 0xDB] := by
  have e (v : ℕ) : (string (cube (load (bits v)))).toList = (List.range 1600).map v.testBit :=
    List.ext_getElem (by simp) fun i h _ => by
      rw [Vector.getElem_toList, getElem_load, bits, bit_ite, List.getElem_map, List.getElem_range]
  refine ⟨?_, by decide +kernel⟩
  unfold perm
  refine (eq_keccakP (Vector.toList_inj.1 ?_)).symm
  have k (S : Vector Bool 1600) : (KECCAK_p 1600 12 S).toList = (Fast.permute 12 (Fast.zero.add S.toList)).out 1600 := by
    rw [Fast.KECCAK_p_eq, Fast.KECCAK_p, dif_pos rfl]; exact List.toList_toArray
  rw [k, e, e]
  decide +kernel
end TapeTheorems.Nesting
