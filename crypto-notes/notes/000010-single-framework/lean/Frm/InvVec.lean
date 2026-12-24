import Frm.InvEcdsa
import Frm.SigCurve
import Frm.VecSha
import Standards.Sec1
namespace Frm.Vec
open Skel Skel.Dist Lean.Grind Arith Frm.Inv Standards.Sp800186
open Standards hiding Bytes

theorem ecdsa_one {K G : Type} [Field K] [Mod K G] (g : G) (conv : G → K) (x h : K) {k : K} (hk : k ≠ 0) :
    Eqv ((((ecdsa [k] g conv id id).alg (Pt := Unit)).eval x ()).out (const Unit h)) (.pure (conv (k •• g), sig g conv x k h)) := fun F => by
  have : nz [k] = [k] := by simp [nz, hk]
  simp only [Prog.out, const, Plain.alg, ecdsa, ecdsaLate, Prog.run, E_map, E_bind, E_pure, lazy, look, this, E_one, id]

/-- The abscissa of k G on P-256, modulo the order. -/
def abs256 (k : Zp P256.n) : Zp P256.n := res P256.n (((P256.mul (k : Fin P256.n).val (some P256.G)).val.map (·.1)).getD 0)
/-- With the key x, the nonce k and the hash value of m, the signer outputs (r, s), the verifier's test accepts in Zp n, and SEC 1
accepts on the curve. -/
def Signs256 (x : Nat) (Q : Nat × Nat) (k : Nat) (m : Bytes) (r s : Nat) : Prop :=
  (P256.mul x (some P256.G)).val = some Q ∧
  Eqv ((((ecdsa [res P256.n k] 1 abs256 id id).alg (Pt := Unit)).eval (res P256.n x) ()).out (const Unit (res P256.n (sha256 m))))
    (.pure (res P256.n r, res P256.n s)) ∧
  EcdsaOk 1 abs256 (res P256.n x) (res P256.n (sha256 m)) (res P256.n r, res P256.n s) ∧
  Sec1.verify P256 Fips180.SHA256.bytes (some (point _ Q)) m.list r s = true
theorem ecdsa_at {K : Type} [Field K] {conv : K → K} {x k h r s : K} (b : conv (k * 1) = r)
    (c : k * s = h + r * x ∧ k ≠ 0 ∧ x ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0) :
    Eqv ((((ecdsa [k] 1 conv id id).alg (Pt := Unit)).eval x ()).out (const Unit h)) (.pure (r, s)) ∧
      EcdsaOk 1 conv x h (r, s) := by
  have b : conv (k •• (1 : K)) = r := b
  have e : sig 1 conv x k h = s := by unfold sig; rw [b, ← c.1]; have := c.2.1; grind
  have u := ecdsa_one 1 conv x h c.2.1
  have v := (ecdsa_correct 1 conv (Field.zero_ne_one (α := K)).symm x h c.2.1).2
  rw [b, e] at u v; exact ⟨u, Semiring.mul_one x ▸ v c.2.2⟩
theorem signs256 {x Q k m r s} (a : (P256.mul x (some P256.G)).val = some Q) (b : abs256 (res P256.n k * 1) = res P256.n r)
    (c : res P256.n k * res P256.n s = res P256.n (sha256 m) + res P256.n r * res P256.n x ∧ res P256.n k ≠ 0 ∧ res P256.n x ≠ 0 ∧ res P256.n r ≠ 0 ∧
      res P256.n s ≠ 0)
    (d : Sec1.verify P256 Fips180.SHA256.bytes (some (point _ Q)) m.list r s = true) : Signs256 x Q k m r s :=
  ⟨a, (ecdsa_at b c).1, (ecdsa_at b c).2, d⟩

def x6979 : Nat := 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
def q6979 : Nat × Nat := (0x60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6,
  0x7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299)
theorem key6979 : (P256.mul x6979 (some P256.G)).val = some q6979 := by rw [p256_mul]; decide +kernel
/-- **RFC 6979, A.2.5**, SHA-256, the message "sample". The nonce enters as a number. -/
theorem rfc6979_sample : Signs256 x6979 q6979 0xA6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60
    ⟨6, 0x73616D706C65⟩
    0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716
    0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8 :=
  signs256 key6979 (by rw [abs256, p256_mul]; decide +kernel) (by rw [sha256_eq]; decide +kernel)
    (by rw [Sec1.verify, p256_mul]; decide +kernel)

/-- Without the secret key the group is Zp n × Zp n, where (a, b) stands for a G + b Q, and this is its abscissa
modulo n, with 0 for the point at infinity. -/
def absAt (Q : Nat × Nat) (R : Zp P256.n × Zp P256.n) : Zp P256.n :=
  res P256.n (((P256.add (P256.mul (R.1 : Fin _).val (some P256.G)) (P256.mul (R.2 : Fin _).val (some (point _ Q)))).val.map (·.1)).getD 0)
/-- The verifier of the note on the 64 bytes σ, which name scalars r and s if both halves are below n. -/
noncomputable def ecdsaBytes (Q : Nat × Nat) (m : Bytes) (σ : Nat) : Prog Bytes Nat Bool :=
  if σ / 2 ^ 256 < P256.n ∧ σ % 2 ^ 256 < P256.n then
    ecdsaVf (Pt := Unit) (Sp := Unit) (1, 0) (absAt Q) id (res P256.n) (.key (0, 1)) m (res P256.n (σ / 2 ^ 256), res P256.n (σ % 2 ^ 256))
  else .ret false

end Frm.Vec
