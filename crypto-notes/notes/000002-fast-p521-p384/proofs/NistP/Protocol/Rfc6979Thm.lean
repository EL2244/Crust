import NistP.Protocol.Ecdsa
import NistP.Protocol.Rfc6979

/-!
# Deterministic ECDSA signatures verify
-/
namespace NistP.Curve
variable {C : Curve}

/-- STATUS: A signature made with the nonce of RFC 6979, over any keyed function, passes ECDSA
verification under the public key `d G`. -/
theorem rfc6979_sign_verifies {mac : Bytes → Bytes → Bytes} {hlen d r s : ℕ} {h : Bytes}
    {A : ℕ × ℕ} (hA : C.mul d C.g = some A)
    (hs : Exec.Rfc6979.Signs C.toParams mac hlen d h (r, s)) :
    Exec.ecdsaVerify C.toParams A (Exec.bits2int C.toParams h) r s = true := by
  obtain ⟨k, -, -, hk⟩ := Exec.Rfc6979.sign_spec _ _ _ hs
  obtain ⟨hr, hs, hv⟩ := exec_ecdsaSign_iff.1 hk
  rw [← toExec_G, toExec_mul, ← natCast_smul] at hA
  exact (exec_ecdsaVerify_iff hA).2 ⟨hr, hs, hv.valid⟩

end NistP.Curve
