import Channels.Statement.Draws
/-! # The handshake of peer links: the composite KEM

The composite joins ML-KEM-1024 and ECDH on P-521 by a hash. The claims reduce what the handshake needs of it to its parts.
Nothing is assumed of the hardness of the exchange on the curve, so the bound on secrecy stands against a solver that breaks it. -/
noncomputable section
namespace Channels
open Common Consensus Classical

/-- An uncompressed point. -/
abbrev Point := List.Vector (Fin 256) 133
/-- A shared coordinate. -/
abbrev Coordinate := List.Vector (Fin 256) 66
/-- The parts: a KEM whose seeds have two blocks and whose coins have one, the test on a received point, the shared
coordinate and the public point that the 98 bytes for the curve give, and the combiner, keyed by its first 32 bytes. -/
structure Parts where
  inner : Kem
  point : Bytes → Prop
  dh : (scalar point : Bytes) → Coordinate
  base : (scalar : Bytes) → Point
  combine : Key → Bytes → Key
  seeds : inner.seeds = (unif (Key × Key)).map fun y => y.1.1 ++ y.2.1
  coins : inner.coins = (unif Key).map (·.1)

variable (X : Parts)
/-- "MLKEM1024-P521". -/
def compositeLabel : Bytes := [0x4d, 0x4c, 0x4b, 0x45, 0x4d, 0x31, 0x30, 0x32, 0x34, 0x2d, 0x50, 0x35, 0x32, 0x31]
/-- What follows the inner secret in the input of the combiner. -/
def Parts.rest (shared ctT pkT : Bytes) : Bytes := shared ++ ctT ++ pkT ++ compositeLabel
/-- The composite after the expansion of its seed to 162 bytes. Of a ciphertext it tests the point alone, since ML-KEM
tests only the length. -/
def composite : Kem where
  seeds := (unif Blocks).map seedOf
  coins := (unif Blocks).map coinsOf
  ekLen := X.inner.ekLen + 133
  ctLen := X.inner.ctLen + 133
  pub seed := X.inner.pub (seed.take 64) ++ (X.base (seed.drop 64)).1
  valid ek := X.point (ek.drop X.inner.ekLen) ∧ X.inner.valid (ek.take X.inner.ekLen)
  opens ct := X.point (ct.drop X.inner.ctLen)
  enc ek c :=
    let x := X.inner.enc (ek.take X.inner.ekLen) (c.take 32)
    let pkT := ek.drop X.inner.ekLen
    let ctT := (X.base (c.drop 32)).1
    (x.1 ++ ctT, X.combine x.2 (Parts.rest (X.dh (c.drop 32) pkT).1 ctT pkT))
  dec seed ct :=
    let ctT := ct.drop X.inner.ctLen
    X.combine (X.inner.dec (seed.take 64) (ct.take X.inner.ctLen))
      (Parts.rest (X.dh (seed.drop 64) ctT).1 ctT (X.base (seed.drop 64)).1)
  pub_len seed := by simp [X.inner.pub_len]
  enc_len ek c := by simp [X.inner.enc_len]

/-- The solver against the inner KEM draws both scalars and combines. -/
def toInner (D : (ek ct : Bytes) → Key → Closed Prop) (ek ct : Bytes) (k : Key) : Closed Prop := do
  let x ← sample (unif Scalar); let y ← sample (unif Scalar)
  let pkT := (X.base x.1).1; let ctT := (X.base y.1).1
  D (ek ++ pkT) (ct ++ ctT) (X.combine k (Parts.rest (X.dh y.1 pkT).1 ctT pkT))
/-- The solver against the combiner draws all else, and calls its function once. -/
def toCombiner (D : (ek ct : Bytes) → Key → Closed Prop) :
    Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Key) Prop := do
  let seed ← sample X.inner.seeds; let c ← sample X.inner.coins
  let x ← sample (unif Scalar); let y ← sample (unif Scalar)
  let pkT := (X.base x.1).1; let ctT := (X.base y.1).1
  let k ← call (Sum.inr (Parts.rest (X.dh y.1 pkT).1 ctT pkT))
  (D (X.inner.pub seed ++ pkT) ((X.inner.enc (X.inner.pub seed) c).1 ++ ctT) k).via fun e => e.elim

/-- **Secrecy of the composite.** Its IND-CPA advantage is that of the inner KEM plus that of the combiner. -/
def CompositeSecret : Prop := ∀ (X : Parts) (D : (ek ct : Bytes) → Key → Closed Prop),
  (composite X).cpa D = X.inner.cpa (toInner X D) + prf .closed (fun k x => pure (X.combine k x)) (toCombiner X D)
/-- **Fresh values.** If no point has a probability above γ, neither has a key or a ciphertext. -/
def CompositeSpread : Prop := ∀ (X : Parts) (γ : ℝ),
  (∀ P, chance ((fun x : Scalar => X.base x.1 = P) <$> sample (unif Scalar)) ≤ γ) → (composite X).Spread γ
/-- **Failures.** If both sides of the exchange agree, the composite fails only when the inner KEM does. -/
def CompositeFailure : Prop := ∀ (X : Parts),
  (∀ x y, X.dh x (X.base y).1 = X.dh y (X.base x).1) → (composite X).failure ≤ X.inner.failure
/-- **Honest points pass.** If each drawn point passes the test, each ciphertext that was made passes its check, and a key
that was made passes exactly if its inner key does. -/
def CompositePasses : Prop := ∀ (X : Parts), (∀ x, X.point (X.base x).1) →
  (∀ ek c, (composite X).opens ((composite X).enc ek c).1) ∧
  ∀ seed, (composite X).valid ((composite X).pub seed) ↔ X.inner.valid (X.inner.pub (seed.take 64))

/-- **The handshake over the composite.** The premises of both theorems follow from those on the parts, and the terms of
the KEM in the bound on secrecy are terms of the inner KEM and of the combiner. -/
def OverComposite : Prop := ∀ (G : Setting) (X : Parts) (γ : ℝ), G.toKem = composite X →
  (∀ P, chance ((fun x : Scalar => X.base x.1 = P) <$> sample (unif Scalar)) ≤ γ) →
  (∀ x y, X.dh x (X.base y).1 = X.dh y (X.base x).1) →
  G.Uniform ∧ G.Spread γ ∧ G.failure ≤ X.inner.failure ∧ ∀ D, |G.cpa D| ≤
    |X.inner.cpa (toInner X D)| + |prf .closed (fun k x => pure (X.combine k x)) (toCombiner X D)|

end Channels
