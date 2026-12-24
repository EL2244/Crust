import Refine.Flat.Proof.Listing
/-! # The forms on held keys: the rounds up to the link, and the tests that the code makes at its end -/
noncomputable section
namespace Refine.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.Inner Tape
open Aggregate.Flat (cat Ext eqR Digested Sums p)
open Aggregate.Iop.Fields (K)

variable {σ L F G : Type} [Field L] [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G]
  (T : Tape σ L) (A : Ext F) (B : Ext G) (dig : Bool) (S : Digested)

/-- The shown digest at a point. -/
def shownAt (ρ : G) : G := ∑ v ∈ range 4096, ρ ^ v * (algebraMap _ G (S.shown 0 v) + B.x * algebraMap _ G (S.shown 1 v))
/-- The rounds over the primes and the link, with their grinding values. -/
def heldFront (g₂ g₃ g₆ : ℕ) : Soft σ (Points F G × Linked L) := do
  let x ← T.primes A B dig S.n 4 g₂ g₃ (shownAt B S)
  let l ← T.link (A.d + if dig then B.d else 0) S.r S.wide g₆ dig
  pure (x, l)

variable (x : Points F G) (l : Linked L)
/-- The rows at their points. -/
def rowsF : F := ∑ y ∈ range (2 ^ S.r), eqR S.r (cat 4 (fun k => x.xu (4 + k)) x.xs) y * A.of (l.V y)
@[inherit_doc rowsF]
def rowsG : G := ∑ y ∈ range (2 ^ S.r), eqR S.r (cat 4 (fun k => x.yu (4 + k)) x.ys) y * B.of fun t => l.V y (A.d + t)
/-- The side of the matrices and of the error digits. -/
def sideG : G := ∑ j ∈ range (2 ^ S.n), ∑ u ∈ range 256, ∑ g ∈ range 16,
  eqR S.n x.ys j * eqR 8 x.yu u * eqR 4 x.yg g * S.factor B x.rho' j u g
/-- The weight of the slots with a signer. -/
def signed : F := ∑ j ∈ range S.s, eqR S.n x.xs j
/-- The value that the rows over F must take in the whole form, for the weights w of the segments. -/
def wholeRing (w : ℕ → F) : F :=
  x.claim + 524091 * signed S x * ∑ m ∈ range 5, w m - signed S x * ∑ k ∈ range 6, w (6 + k)
/-- What the model's link reads. -/
def sums (w : ℕ → F) : Sums F G := ⟨l.V, w, x.xs, x.xu, x.ys, x.yu, x.yg⟩
/-- The product of n bases from base c on, each to its exponent. -/
def raised (c n : ℕ) (f : ℕ → ℕ) : L := ∏ t ∈ range n, l.eta (c + t) ^ f (c + t)
/-- The three tests, for the value ring of the rows over F and the exponents power of the leaves. -/
def Tests (ring : F) (power : ℕ → ℕ → ℕ) : Prop :=
  rowsF A S x l = ring ∧ (dig → sideG B S x * rowsG A B S x l = x.claim') ∧
    l.Leaves dig (S.wide + 6) (fun i => raised l 0 A.d (power i)) fun i => raised l A.d B.d (power i)
/-- The tests of the whole form. -/
def WholeTests : Prop := let w := S.weight A x.rho x.xs x.xu
  Tests A B dig S x l (wholeRing S x w) (S.power A B (sums x l w))

variable [Algebra K L]
/-- The claim on the words of the message representatives. -/
def onMu (cs cw : ℕ → L) : Link L where
  pl := cs
  wt b i := if 1008 ≤ i then eqv 4 cw (i - 1008) * algebraMap K L (Fields.word (2 ^ b)) else 0
  val := ∑ j ∈ range S.s, eqv S.n cs j * ∑ i : Fin 8, eqv 4 cw i * algebraMap K L (Fields.word (S.mu j i))
/-- The constants of the zerocheck, for the generator Y of the field of coins. -/
def constants (Y : L) : Bool8 K L :=
  ⟨Fields.word 2, Fields.word 0x033ce8beddc8a656, Fields.cb 8, Fields.cb 16, Fields.cb 32, Y, S.s, Aggregate.Flat.circuit, 0⟩
/-- The claims that the whole form carries: two links, and a sample (point and value) if there is one. -/
def wholeCarry (l₀ l₁ : Link L) (sample : Option ((ℕ → L) × L)) (absorbed : List (List Word)) (Y : L) : Carry L where
  links := 2
  sample := sample.isSome
  val i := if i = 0 then l₀.val else if i = 1 then l₁.val else sample.elim 0 (·.2)
  pl i := if i = 0 then l₀.pl else if i = 1 then l₁.pl else sample.elim 0 (·.1)
  weight a q := a 6 * Bool8.linkWeight 10 l₀ q + a 7 * Bool8.linkWeight 10 l₁ q +
    sample.elim 0 fun s => a 5 * (constants S Y).sampleWeight (drop S.n s.1) q
  msg _ := 0
  absorbed := absorbed
/-- The draws of the second link and the zerocheck. absorbed gives the words that both links add to the transcript. -/
def wholeBoolean (Y : L) (l₀ : Link L) (sample : Option ((ℕ → L) × L)) (absorbed : Link L → List (List Word))
    (gm gz gk : ℕ) : Soft σ ((ℕ → L) × (ℕ → L) × L) := do
  T.grindSub gm
  let cs ← many T.drawE S.n
  let cw ← many T.drawE 4
  let l₁ := onMu S cs cw
  T.half (constants S Y) S.n (wholeCarry S l₀ l₁ sample (absorbed l₁) Y) gz gk

end Refine.Flat
