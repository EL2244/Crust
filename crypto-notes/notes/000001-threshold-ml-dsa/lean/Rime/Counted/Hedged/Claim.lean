import Rime.Counted.Claim
import Rime.Proof.Identity.Game.ShakeSpec
/-! # Rime with counted reductions: under EUF-CMA of the hedged signer

These are the claims of Rime.Counted.Claim, where the term for identity keys is EUF-CMA of the hedged signer
(Rime.Shake.Identity.hedged): the signer draws its randomness itself, and a message counts as signed at the query.
Each such term enters through Rime.Identity.price, with no term for a signer that gives up. In that game a stream at
an input of ExpandA does not run out, and no claim bounds the gap to a uniform oracle. The other four programs, the
library, the costs, the premises and the limits are those of Rime.Counted.Claim. Adversaries that keep states of a
sponge are not counted in this form. -/
open Cost Rime.Shake.Identity
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Hedged
open Classical Finset Common Rime Rime.Keygen Rime.Counted
open Common (Bytes Mat Vec Fq Out)
open Rime.Shake (Hash Ans)

/-- The replies to a query of either function and to a request for a signature on a message. -/
abbrev Hedges (L : ℕ) : Hash ⊕ Bytes → Type := Two (Ans L) fun _ => Option Bytes
variable (x : Caps) (D : Val → PMF ℤ) (y : Prices)
open Rime.Shake in
/-- The right side for one honest party, as in Rime.Shake.Identity, with the advantages H as numbers. -/
def bound (H : Family x ℝ) (a : ℝ) (b : ℕ) (v : Gains) : ℝ := let w := Share.work x.ρ; let v₃ := Identity.inner x.ρ x.b v x.N
  let v₁ := spotted (v.under id (own x.ρ x.b x.N)); let v₂ := v₁.under (· + 1) 0
  let e (use : Bool) := ∑ i ∈ univ \ x.W.C, Identity.price x.G w v₃ (2 * x.N) 0 (H.forgery use i)
  stray x.W x.b v x.N + Wide.hidden v₁ (30 * calls x.G w x.N) (Model.zero x.W v₂ x.N +
    (keygenBound x H a b v₃ (e false) + headed x.G v₃ (2 * calls x.G w (2 * x.N)) (e true)))
variable (c : Row → ℕ → ℕ → ℕ) (o : Call x → Bool) (T : ℕ → ℕ) (A : Adversary x) (F : Family x Reduction)
/-- All programs of the family meet their costs, with the forger of the hedged signer. -/
def AllFast : Prop := let c := c x.ρ
  (∀ use j, Fast x D y 0 (c 0) o (T 0) A (F.forgery use j) (B 2592) (Hedges x.L) (Bytes × Bytes) Sum.isLeft) ∧ ∀ r < x.W.qG,
  (∀ j < x.ρ.n ^ 2, ∀ m < x.W.qRun, Fast x D y 1 (c 1) o (T 1) A (F.kem r j m) (B 1568 × B 1568 × Key) Decaps Bool fun _ => false) ∧
  (∀ j, Fast x D y 2 (c 2) o (T 2) A (F.prf r j) Unit Use.Ans Bool fun _ => false) ∧
  Fast x D y 3 (c 3) o (T 3) A (F.mlwe r) (Mat × Vec 6 Fq) Nothing Bool (fun _ => false) ∧
  Fast x D y 4 (c 4) o (T 4) A (F.sis r) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution fun _ => true
/-- The advantages of the programs around the adversary. -/
def advantages : Family x ℝ := { Counted.advantages x D y o T A F with
  forgery use j := hedged x.S ((layer x D y 0 o (F.forgery use j) (B 2592) (Hedges x.L) (Bytes × Bytes)).run A) }
/-- **Unforgeability** under EUF-CMA of the hedged signer. -/
def Unforgeable : Prop := Given fun x D => ∃ F : Fin x.ρ.n → Family x Reduction, ∀ y A, Brief x A →
  let T (i) := ownSteps x y (c x.ρ i); let H (h) := advantages x D y Sum.isLeft T A (F h)
  (∀ h, AllFast x D y c Sum.isLeft T A (F h)) ∧ Later x fun a b e k => Against x A fun v =>
    (Shake.game e x.C x.S k False x.weak).chance A ≤ bound x (H x.W.h) a b v ∧
    (Shake.game e x.C x.S k True x.weak).chance A ≤ ∑ h ∈ univ \ x.W.C, bound x (H h) a b v
/-- **The win with a count of queries** under EUF-CMA of the hedged signer. -/
def Printed : Prop := Given fun x D => ∃ F : Fin x.ρ.n → Family x Reduction, ∀ y A Λ, Brief x A → (∀ i, Writes Sum.isLeft (A i) Λ) →
  let T (i) := let c := c x.ρ i; ownSteps x y c + x.q * (c 54 + c 55 * y.g) + Λ * (c 56 + c 57 * (y.g / 1088 + 1))
  (∀ h, AllFast x D y c (fun _ => false) T A (F h)) ∧ Later x fun a b e k => k.qH = x.q →
    Shake.Least.printed e x.C x.S k True x.weak A ≤ ∑ h ∈ univ \ x.W.C, bound x (advantages x D y (fun _ => false) T A (F h)) a b (Gains.counted x.q)
/-- Both claims, at the table c. -/
def Claims : Prop := Unforgeable c ∧ Printed c
end Rime.Counted.Hedged
