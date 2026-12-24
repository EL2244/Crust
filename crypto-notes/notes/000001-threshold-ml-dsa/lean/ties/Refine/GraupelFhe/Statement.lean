import Refine.GraupelFhe.Statement.Values
/-!
# The crate graupel-fhe refines the model's arithmetic under the opening key

The claims cover the build with no feature, which runs the portable kernel on one thread. Each says that a call
returns, with no panic and no overflow, the value that Graupel.Statement defines. In f x ⦃ r => P r ⦄ the call f x
returns some r for which P r holds.

Outside the claims: the vector kernels, which the default build runs for the lock products, on public values, where
the processor has them; the circuit with the inner products of the statistic and the reject bit, the dealer, the sampling of tables and all floating-point code; Ring::plain and
from_plain; Lock::load, so LockRows is a premise on the words that from_rows takes; time, and what memory holds after
a drop. Refine.Graupel joins the columns and matrices of Locks to lockValues.
-/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Graupel graupel_fhe

/-- The constructors return, and words in range hold one element, or one list of ciphertexts. -/
def Tables : Prop :=
  (∃ r, IsRing r) ∧ (∃ n, IsReader n) ∧ (∀ (rows : alloc.vec.Vec U32) T, LockRows rows.val T → ∃ l, lock.Lock.from_rows rows = .ok l) ∧
  (∀ v, Reduced 1 15360 v → ∃! y, Slots v y) ∧ ∀ v, Reduced 4 61440 v → ∃! ct, HoldsNonces v ct

/-- The two forms of an element, and the operations of the ring. -/
def Arithmetic : Prop := ∀ r, IsRing r →
  (∀ (v : Slice U32) n x, n ≤ 15360 → Limbs n v.val x →
    opening.Ring.from_residues r v ⦃ out => Slots out.val.val (ofFirst n x) ⦄) ∧
  (∀ (v : Slice U32) (n : Usize) y, n.val ≤ 15360 → Slots v.val y →
    opening.Ring.residues r v n ⦃ out => Limbs n.val out.val.val (coefficient y) ⦄) ∧
  (∀ (a b : Slice U32) x y, Slots a.val x → Slots b.val y → opening.Ring.mul r a b ⦃ out => Slots out.val.val (x * y) ⦄) ∧
  (∀ (a b : Slice U32) x y, Slots a.val x → Slots b.val y → opening.Ring.add r a b ⦃ out => Slots out.val (x + y) ⦄) ∧
  (∀ (a : Slice U32) k n x κ, Limbs n a.val x → Scalar k κ →
    opening.Ring.scale r a k ⦃ out => Limbs n out.val fun j => κ * x j ⦄) ∧
  (∀ c (num den : U64) y, den.val < 2 ^ 63 → Nat.Coprime den.val Q → Slots c.c0.val.val y →
    opening.Ring.add_constant r c num den ⦃ out =>
      Slots out.c0.val.val (y + ((2 * Q * num.val + den.val) / (2 * den.val) : ℕ)) ∧ out.c1 = c.c1 ⦄) ∧
  ∀ (v : Array I64 256#usize) c (x : Challenge) ct, (∀ i : Fin 256, v.val[i.val]!.val = x i) → (∀ i, |x i| < 2 ^ 62) →
    HoldsCiphertext c ct → opening.Ring.times_x r v c ⦃ out =>
      HoldsCiphertext out (challengeElement x * ct.1, challengeElement x * ct.2) ⦄

/-- The ciphertext of v less a returned value v'. -/
def Difference : Prop := ∀ r, IsRing r → ∀ c (num den : U64) ct (v' : Fin P4), den.val = P4 → num.val = (P4 - v') % P4 →
  HoldsCiphertext c ct → opening.Ring.add_constant r c num den ⦃ out => HoldsCiphertext out (minusValue ct v') ⦄

/-- The operations that the dealer and resharing add. -/
def Sharing : Prop := ∀ r, IsRing r →
  (∀ v : Slice I64, v.val.length ≤ 15360 → (∀ x ∈ v.val, |x.val| < 2 ^ 62) →
    opening.Ring.from_integers r v ⦃ out => Slots out.val.val (ofFirst v.val.length fun k => (v.val[k]!.val : ℤ)) ⦄) ∧
  (∀ (a b : Slice U32) x y, Slots a.val x → Slots b.val y → opening.Ring.subtract r a b ⦃ out => Slots out.val (x - y) ⦄) ∧
  (∀ (a b : Slice U32) n x y, Limbs n a.val x → Limbs n b.val y →
    opening.Ring.add r a b ⦃ out => Limbs n out.val fun k => x k + y k ⦄) ∧
  (∀ (a b : Slice U32) n x y, Limbs n a.val x → Limbs n b.val y →
    opening.Ring.subtract r a b ⦃ out => Limbs n out.val fun k => x k - y k ⦄) ∧
  (∀ (a : Slice U32) k y κ, Slots a.val y → Scalar k κ → opening.Ring.scale r a k ⦃ out => Slots out.val (κ • y) ⦄) ∧
  (∀ (a : Slice Words) (k : Slice (Array U64 6#usize)) n (x : ℕ → ℕ → ZQ) (κ : ℕ → ZQ), 0 < a.val.length → a.val.length ≤ 128 →
    k.val.length = a.val.length → (∀ j, ∀ h : j < a.val.length, Limbs n a.val[j].val.val (x j)) →
    (∀ j, ∀ h : j < k.val.length, Scalar k.val[j] (κ j)) →
    opening.Ring.combine r a k ⦃ out => Limbs n out.val.val fun m => ∑ j ∈ Finset.range a.val.length, κ j * x j m ⦄) ∧
  ∀ num den : U64, den.val < 2 ^ 63 → Nat.Coprime den.val Q → opening.Ring.scaled r num den ⦃ k =>
    ∀ i < 6, k.val[i]!.val = (2 * Q * num.val + den.val) / (2 * den.val) % prime i ⦄

/-- Values as fractions of Q, each within seven units below 2 ^ 128 x / Q modulo 2 ^ 128. -/
def Readings : Prop :=
  (∀ x : ZQ, ∃ j : ℤ, 0 ≤ (2 : ℝ) ^ 128 * (x.val / Q + j) - fraction x ∧ (2 : ℝ) ^ 128 * (x.val / Q + j) - fraction x ≤ 7) ∧
  ∀ r, IsRing r →
    (∀ (v : Slice U32) (n : Usize) y, n.val ≤ 15360 → Slots v.val y →
      opening.Ring.fractions r v n ⦃ out => Fractions n.val out.val.val (coefficient y) ⦄) ∧
    ∀ (v : Slice U32) n x, Limbs n v.val x → opening.Ring.residue_fractions r v ⦃ out => Fractions n out.val.val x ⦄

/-- The lock: the model's columns of a phase, the products with public matrices, and the products with the lock
secrets. -/
def Locks : Prop :=
  (∀ r, IsRing r → ∀ (v : Slice U32) y, Slots v.val y → opening.Ring.lock_coefficients r v ⦃ out =>
    ∃ x, Limbs 960 out.val.val x ∧ columnsOf x = lockColumns (coefficients y) ⦄) ∧
  (∀ r, IsRing r → ∀ (a : Slice (alloc.vec.Vec (alloc.vec.Vec I64))) (scale : Slice U64) (keys : ℕ) (B : ℕ → ℕ → LockRow ℤ),
    a.val.length ≤ 64 → keys ≤ 8 → scale.val.length = 4 * keys →
    (∀ row < a.val.length, a.val[row]!.val.length = 4 * keys ∧ ∀ k < keys, ∀ c : Fin 4,
      (a.val[row]!.val[4 * k + c.val]!).val.length = 256 ∧ ∀ i : Fin 256,
        (a.val[row]!.val[4 * k + c.val]!).val[i.val]!.val = B row k c i ∧ |B row k c i| < 2 ^ 62) →
    opening.Ring.multipliers r a scale ⦃ m => Multiplies r m a.val.length keys fun row k c i =>
      (scale.val[4 * k + c.val]!.val : ZQ) * (B row k c i : ZQ) ⦄) ∧
  ∀ l T delta reject (first : Bool) d e, IsLock l T → HoldsCiphertext delta d → HoldsCiphertext reject e →
    lock.Lock.products l delta reject first ⦃ out => ∀ k : Fin 5, ∃ c, out.val[k.val]? = some c ∧
      HoldsHalves first c (T.timesLockSecret k (if k = 4 then e else d)) ∧ (first = false → c.c0.val.val = []) ⦄

/-- A party's shares of the nonces of a block: the model's read-out of its shares of the eight phases. -/
def Nonces : Prop :=
  ∀ n (v share : Slice U32) (first : Bool) ct σ, IsReader n → HoldsNonces v.val ct → Slots share.val σ →
    nonce.NonceReader.shares n v share first ⦃ out =>
      Limbs (7 * 2816) out.val.val (nonceAt fun j => (ct j).2 * σ + if first then (ct j).1 else 0) ⦄

def Claim : Prop := Tables ∧ Arithmetic ∧ Difference ∧ Sharing ∧ Readings ∧ Locks ∧ Nonces

end Refine.GraupelFhe
