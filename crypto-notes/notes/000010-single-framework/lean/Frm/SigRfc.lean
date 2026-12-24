import Frm.SigInst
import Frm.SigVecVrf
namespace Frm.Vec
open Skel Lean.Grind Arith Frm.Sig Standards Standards.Rfc8032

/-- SHA-512 as Ed25519 reads it, and 0 for an input that is too long. -/
def edH (x : Standards.Bytes) : Nat :=
  if h : x.length + 289 < 2 ^ 125 then natOfBytesLE (Ed25519.Scheme.H .Ed25519 x h).toList else 0
/-- Schnorr signatures with the nonce k, where the point of the key has the bytes A. -/
def edSigma (A : Vector Byte 32) (k : L) : Sigma L L L Standards.Bytes Standards.Bytes Nat :=
  schnorr (.pure 0) [k] (res _) 1 fun _ R M => (Ed25519.encode (Ed25519.mul (R : Fin _).val Ed25519.B) ++ A).toList ++ M
def edBytes (o : L × L) : Vector Byte 64 := Ed25519.encode (Ed25519.mul (o.1 : Fin _).val Ed25519.B) ++ GF.bytesLE 32 o.2

/-- **The signer is that of RFC 8032, 5.1.6.** For each private key and message, with the scalar and the bytes of the public key of
5.1.5 and the nonce of step 2, it gives the signature. -/
theorem rfc8032_sign (sk : Vector Byte 32) (M : Standards.Bytes) (hM : Ed25519.Short M) :
    let k := res _ (edH ((Ed25519.SHA512 sk (by bound)).toList.drop 32 ++ M))
    Gives edH ((((edSigma (Ed25519.publicKey sk) k).alg (Pt := Unit)).eval (res _ (Ed25519.secretScalar sk)) M).map edBytes)
      (Ed25519.sign .Ed25519 sk M hM) := by
  have H (x) (h : x.length + 289 < 2 ^ 125) : edH x = natOfBytesLE (Ed25519.Scheme.H .Ed25519 x h).toList := by rw [edH, dif_pos h]
  have e (r c s : Nat) : res Ed25519.L r + res _ c * res _ s = GF.ofNat _ (r + c % Ed25519.L * s) := Fin.ext (by
    show (r % _ + c % _ * (s % _) % _) % _ = _ % _; simp [Nat.add_mod, Nat.mul_mod])
  have p : ∀ h : Vector Byte 64, (first 32 (h.toList.drop 32)).toList = h.toList.drop 32 := fun h => by
    simp [first, List.take_of_length_le]
  simp only [Sigma.alg, edSigma, schnorr, Prog.map, Prog.bind, gives_one, gives_ask, gives_ret, Mod.smul, Semiring.mul_one,
    Ed25519.sign, Ed25519.Scheme.PH, edBytes, p]
  rw [H _ (by simp; omega), H _ (by simp; omega)]
  simp only [Vector.toList_append]
  exact congrArg (fun s => _ ++ GF.bytesLE 32 s) (e _ _ _)

end Frm.Vec
