import Frm.EvVec
import Frm.VecSha
import Standards.Field.Lemmas
namespace Frm.Vec
open Skel Frm.Ev Standards Standards.Rfc8017 Standards.Fips180

theorem encode_some (H : Vector Byte 32) : ∃ T, X690.encode (DigestInfo.mk ⟨id_sha256, some .null⟩ H.toList) = some T ∧ T.length = 51 := by
  have o : X690.oidContents id_sha256 = some [0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, 1] := by decide +kernel
  simp [X690.encode, X690.Value.encode, X690.value, X690.Value.contents, X690.encodeAll, X690.encoding, X690.lengthOctets, o]
theorem pkcs_some {n : Nat} (hn : k n = 256) {m : Bytes} (hm : m.len < 2 ^ 61) :
    ∃ e, EMSA_PKCS1_v1_5_ENCODE SHA256.bytes id_sha256 m.list (k n) = some e ∧ pkcs m = OS2IP e.toList ∧ pkcs m < n := by
  rw [hn]
  have l : m.list.length < SHA256.bytes.max := Sha.length_list m ▸ hm
  obtain ⟨T, a, b⟩ := encode_some (SHA256.bytes m.list l)
  have e : EMSA_PKCS1_v1_5_ENCODE SHA256.bytes id_sha256 m.list 256 =
      some (octets 256 ([0x00, 0x01] ++ .replicate (256 - T.length - 3) 0xff ++ [0x00] ++ T) (by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, b])) := by
    unfold EMSA_PKCS1_v1_5_ENCODE; refine (dif_neg (fun c => c l)).trans ?_
    simp only [a, Option.bind_eq_bind, Option.bind_some]
    exact dif_neg (by omega)
  refine ⟨_, e, congrArg (fun o => (Option.map (fun e : Vector Byte 256 => OS2IP e.toList) o).getD 0) e, ?_⟩
  have x : 2 ^ 2040 ≤ n := by
    have : 2040 ≤ n.log2 := by unfold k modBits ceilDiv at hn; omega
    exact (Nat.le_log2 (k := 2040) (by rintro rfl; simp at this)).1 this
  have w : (List.replicate (256 - T.length - 3) (0xff : Byte) ++ [0x00] ++ T).length = 254 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, b]
  have y := bytes_lt (.replicate (256 - T.length - 3) 0xff ++ [0x00] ++ T)
  have z : pkcs m = natOfBytesBE [0x00, 0x01] * 256 ^ 254 + natOfBytesBE (.replicate (256 - T.length - 3) 0xff ++ [0x00] ++ T) := by
    rw [pkcs, e]
    show natOfBytesBE ([0x00, 0x01] ++ (.replicate (256 - T.length - 3) 0xff ++ [0x00] ++ T)) = _
    simp only [← natOfBitsMsb_bitsOfBytesMsb]
    rw [bitsOfBytesMsb_append [0, 1], Sha.nat_append, length_bitsOfBytesMsb, Nat.pow_mul, w]
  rw [w] at y
  rw [show natOfBytesBE [0x00, 0x01] = 1 by decide] at z
  have : 2 * 256 ^ 254 ≤ 2 ^ 2040 := by decide +kernel
  omega
theorem i2osp {n x : Nat} (h : x < n) : x < 256 ^ k n ∧ I2OSP x (k n) = some (vec (k n) x) := by
  have : x < 256 ^ k n := by
    have a : n.log2 + 1 ≤ 8 * k n := by unfold k modBits ceilDiv; omega
    exact Nat.lt_trans h (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.le_trans (Nat.pow_le_pow_right (by decide) a) (Nat.le_of_eq (Nat.pow_mul 2 8 _))))
  exact ⟨this, by rw [I2OSP, dif_neg (Nat.not_le.2 this), vec, BitVec.ofNatLT_eq_ofNat]⟩

/-- **The signer and the verifier are those of RFC 8017, 8.2**, with SHA-256, for each modulus of 256 bytes, each pair of exponents,
each message that is not too long and each string S of 256 bytes. -/
theorem rfc8017_pkcs (n e d : Positive) (hn : k n = 256) (m : Bytes) (hm : m.len < 2 ^ 61) :
    (∃ S, RSASSA_PKCS1_V1_5_SIGN SHA256.bytes id_sha256 (.first n d) m.list = some S ∧
      Gives pkcs ((fdh (.pure (0, 0, 0)) fun _ m => m).eval (d.val, n.val, e.val) m) (OS2IP S.toList)) ∧
    ∀ S : Vector Byte 256, ∃ b, RSASSA_PKCS1_V1_5_VERIFY SHA256.bytes id_sha256 ⟨n, e⟩ m.list S.toList = some b ∧
      Gives pkcs (rsaVf (fun _ m => m) (n.val, e.val) m (OS2IP S.toList)) b := by
  obtain ⟨E, a, b, c⟩ := pkcs_some hn hm
  simp only [fdh, rsaVf, gives_ask, gives_test, Int.toNat_natCast]
  simp only [gives_ret]
  refine ⟨?_, fun S => ?_⟩
  · have i := i2osp (Nat.mod_lt (pkcs m ^ d.val) n.2)
    refine ⟨vec (k n.val) (pkcs m ^ d.val % n.val), ?_, ((nat_vec _ _).trans (Nat.mod_eq_of_lt i.1)).symm⟩
    show (do
      let EM ← EMSA_PKCS1_v1_5_ENCODE SHA256.bytes id_sha256 m.list (k n.val)
      let s ← RSASP1 (.first n d) (OS2IP EM.toList)
      let S ← I2OSP s (k n.val)
      return S) = some _
    simp [a, ← b, RSASP1, PrivateKey.n, Nat.not_le.2 c, powMod_eq, i.2]
  · have i := i2osp (Nat.mod_lt (OS2IP S.toList ^ e.val) n.2)
    unfold RSASSA_PKCS1_V1_5_VERIFY
    have l : S.toList.length = k n.val := Vector.length_toList.trans hn.symm
    by_cases h : OS2IP S.toList < n.val
    · have : vec (k n.val) (OS2IP S.toList ^ e.val % n.val) = E ↔ OS2IP S.toList ^ e.val % n.val = pkcs m :=
        ⟨fun x => by rw [b, ← x]; exact ((nat_vec _ _).trans (Nat.mod_eq_of_lt i.1)).symm, fun x => by rw [x, b, OS2IP, vec_nat]⟩
      simp [-Vector.length_toList, l, a, RSAVP1, h, powMod_eq, i.2, Nat.mod_eq_of_lt c, this]
    · simp [-Vector.length_toList, l, RSAVP1, h]
/-- The modulus of the vector has 256 bytes. -/
theorem rfc8017_premises : 0 < rsaN ∧ k rsaN = 256 := by decide +kernel

end Frm.Vec
