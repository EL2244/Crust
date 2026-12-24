import Frm.SigBip
import Frm.SigCurve
import Frm.InvInst
namespace Frm.Vec
open Skel Skel.Dist Lean.Grind Arith Frm.Sig Standards.Rfc8032
open Standards.Sp800186 (secp256k1)
open Frm.Mod (smul)

section
variable {K : Type} [Field K]
/-- Schnorr signatures in the group K with generator 1, nonces on the list u, and the answer of H as the challenge. -/
def plain (u : List K) : Sigma K K K Unit Unit K := schnorr (.pure 0) u id 1 fun _ _ _ => ()
theorem plain_one (x k c : K) : Eqv ((((plain [k]).alg (Pt := Unit)).eval x ()).out (const Unit c)) (.pure (k, k + c * x)) := fun F => by
  simp only [Prog.out, const, plain, schnorr, Sigma.alg, Prog.run, E_map, E_bind, E_pure, lazy, look, E_one, id, smul, Semiring.mul_one]
theorem bip_one (ε : K → K) (x k c : K) : Eqv (((bipAlg (Pt := Unit) (plain [k]) ε).eval x ()).out (const Unit c))
    (.pure (ε k * k, ε k * k + c * x)) := fun F => by
  simp only [Prog.out, const, plain, schnorr, bipAlg, Prog.run, E_map, E_bind, E_pure, lazy, look, E_one, id, smul, Semiring.mul_one]
theorem eqv_map {α β : Type} {d : Dist α} {a : α} (h : Eqv d (.pure a)) {f : α → β} {b : β} (e : f a = b) : Eqv (d.map f) (.pure b) :=
  fun F => by rw [E_map, h, E_pure, E_pure, e]
end

/-- The 64 bytes of an Ed25519 signature, for R = o.1 B and S = o.2. -/
def edSig (o : Zp Ed25519.L × Zp Ed25519.L) : Nat := edEnc (Ed25519.mul (o.1 : Fin _).val Ed25519.B) * 2 ^ 256 + swap 32 (o.2 : Fin _).val
/-- **RFC 8032, 7.1, test 1.** The scalar a, the nonce r and the challenge c are values of SHA-512 and enter as numbers. The signer
gives the published signature under the published key, and S B = R + c A on the curve. -/
theorem rfc8032_test1 :
    let a := 0x4fe94d9006f020a5a3c080d96827fffd3c010ac0f12e7a42cb33284f86837c30
    let r := 0x2d3501e723239632802454ee5ddc406efb0bdf18486a5bde9c0390a9c2984004f47252b628c953625b8deb5dbcb8da97aa43a1892d11fa83596f42e0d89cb1b6
    let c := 0x9f0e3ca07bee6837283462046ae8b109acf2337c37117420c7228a98dc5bf10ec2a4a7bc4df02282f0f34d280df15d037b82c32003dabdffe76f536b2b067127
    edEnc (Ed25519.mul a Ed25519.B) = 0xd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a ∧
    Eqv (((((plain [res Ed25519.L r]).alg (Pt := Unit)).eval (res Ed25519.L a) ()).out (const Unit (res Ed25519.L c))).map edSig) (.pure
      0xe5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b) ∧
    Ed25519.mul (swap 32 0x5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b) Ed25519.B =
      Standards.Rfc7748.edwards25519.add (Ed25519.mul (r % Ed25519.L) Ed25519.B) (Ed25519.mul (c % Ed25519.L) (Ed25519.mul a Ed25519.B)) := by
  refine ⟨?_, eqv_map (plain_one _ _ _) ?_, ?_⟩ <;> (try rw [edSig]) <;> rw [ed_mul] <;> decide +kernel

/-- The point k G of secp256k1, its sign, and the 64 bytes of a signature. The point at infinity is written (0, 0) and is not even. -/
def ptK (k : Zp secp256k1.n) : Nat × Nat := (secp256k1.mul (k : Fin _).val (some secp256k1.G)).val.getD (0, 0)
def signK (k : Zp secp256k1.n) : Zp secp256k1.n := if k ≠ 0 ∧ (ptK k).2 % 2 = 0 then 1 else -1
def bipSig (o : Zp secp256k1.n × Zp secp256k1.n) : Nat := (ptK o.1).1 * 2 ^ 256 + (o.2 : Fin _).val
/-- The same, for the kernel. -/
def ptK' (k : Zp secp256k1.n) : Nat × Nat := (mulP secp256k1.toCurve (k : Fin _).val (some secp256k1.G)).val.getD (0, 0)
def signK' (k : Zp secp256k1.n) : Zp secp256k1.n := if k ≠ 0 ∧ (ptK' k).2 % 2 = 0 then 1 else -1
theorem ptK_eq : ptK = ptK' := by delta ptK; rw [k256_mul]; rfl
theorem signK_eq : signK = signK' := by delta signK; rw [ptK_eq]; rfl
/-- **BIP 340, vector 0.** The key is 3 and its point P is even. The nonce k and the challenge c are values of the tagged hashes and
enter as numbers. The point of k is odd, the signer gives the published signature (r, s), and s G − c P is even with abscissa r. -/
theorem bip340_vector0 :
    let k := 0x1D2DC1652FEE3AD08434469F9AD30536A5787FECCFA308E8FB396C8030DD1C69
    let c := 0x6BB6B93A91F2ECC0CD924F4F9BAABB5E6EB21745BB00F2CEBDAAC908BB5D86CE
    (ptK 3).1 = 0xF9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9 ∧ signK 3 = 1 ∧ signK (res secp256k1.n k) = -1 ∧
    Eqv ((((bipAlg (Pt := Unit) (plain [res secp256k1.n k]) signK).eval 3 ()).out (const Unit (res secp256k1.n c))).map bipSig) (.pure
      0xE907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0) ∧
    (secp256k1.add (secp256k1.mul 0x25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0 (some secp256k1.G))
      (secp256k1.mul (secp256k1.n - c) (some (point _ (ptK 3))))).val.map (fun R => (R.1, R.2 % 2)) =
      some (0xE907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215, 0) := by
  refine ⟨?_, ?_, ?_, eqv_map (bip_one _ _ _ _) ?_, ?_⟩ <;> (try rw [bipSig]) <;> simp only [signK_eq, ptK_eq, k256_mul] <;> decide +kernel

end Frm.Vec
