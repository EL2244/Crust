import Frm.VecCurve
import Base.Prog
/-! What the test vectors share. P-256, secp256k1 and edwards25519 are those of note 000014. The group is Zp n, where k stands for the
point k G. -/
namespace Frm.Vec
open Arith Skel Skel.Dist Standards Standards.Sp800186 Standards.Rfc8032

instance : FermatPrime P256.n := prime_nP256.fermatPrime (by decide)
instance : FermatPrime secp256k1.n := prime_nK256.fermatPrime (by decide)
instance : FermatPrime Ed25519.L := prime_n25519.fermatPrime (by decide)

/-- The point with the coordinates Q. -/
def point (p : Nat) [NeZero p] (Q : Nat × Nat) : GF p × GF p := (.ofNat p Q.1, .ofNat p Q.2)
/-- The number whose j bytes are those of x in reverse order. -/
def swap : Nat → Nat → Nat | 0, _ => 0 | j + 1, x => x % 256 * 256 ^ j + swap j (x / 256)
/-- The encoding of a point, read as the hexadecimal string is printed. -/
def edEnc (P : Ed25519.F × Ed25519.F) : Nat := natOfBytesBE (Ed25519.encode P).toList

def res (n : Nat) [NeZero n] (x : Nat) : Zp n := Fin.ofNat n x
theorem inv_res {n : Nat} [FermatPrime n] (s : Zp n) : s⁻¹ = res n (inv n (s : Fin n).val) :=
  Fin.ext ((Fp.val_pow (s : Fin n) _).trans (by rw [res, Fin.val_ofNat, inv, Arith.powMod_eq, Nat.mod_mod, Nat.mod_eq_of_lt (s : Fin n).isLt]))
/-- The oracle whose answers are all h. -/
noncomputable def const (HX : Type) {HY : Type} (h : HY) : Sys HX HY := open Classical in ⟨Table HX HY, .pure [], lazy [h]⟩
theorem E_one {α : Type} (x : α) (f : α → Rat) : (unif [x]).E f = f x := by
  rw [E_unif]; simp only [List.length, Skel.lsum]; grind

end Frm.Vec
