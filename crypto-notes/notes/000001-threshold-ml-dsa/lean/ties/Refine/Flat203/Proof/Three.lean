import Refine.Flat.Proof.Held
import Refine.Flat203.Proof.Opening
import Aggregate.Half.Statement
/-! # The whole check at category 3, in the order of the code -/
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Fields (K E4)
open Aggregate.Flat (cat Digested eqR)
open Aggregate.Reader (e4)

variable (g : Cell Srt → Val) (y : Sys)
/-- Elements have four words. -/
abbrev tapeThree : Tape St E4 := tapeWhole g 4 fun w => e4 fun i => w i
/-- No word is left. -/
def finished : Soft St Unit := fun s => Soft.need (s.rest = []) s
/-- The salt, the root, and the sample's points on n bits of slots and wb bits of words with its value. -/
def sampled (n wb : ℕ) : Soft St (Dig × (ℕ → E4) × (ℕ → E4) × E4) := do
  let _ ← (tapeThree g).words 4
  let root ← (tapeThree g).words 6
  let slot ← many (tapeThree g).drawE n
  let word ← many (tapeThree g).drawE wb
  let v ← (tapeThree g).readE
  pure (digOf root, slot, word, v)
/-- The words of a link that the verifier absorbs. -/
def linkWords (n : ℕ) (base len : Word) (l : Inner.Link E4) : List Word :=
  base :: len :: (l.val :: (List.range n).map l.pl).flatMap fun e => List.ofFn (e4.symm e)

/-- The zerocheck, the opening and the test that nothing is left. -/
def restWhole (S : Digested) (f : Dig × (ℕ → E4) × (ℕ → E4) × E4) (l₀ : Inner.Link E4) : Soft St Unit := do
  let c ← wholeBoolean (tapeThree g) S Fields.Y l₀ (some (cat S.n f.2.1 f.2.2.1, f.2.2.2))
    (fun l₁ => [linkWords S.n 7168 10 l₀, linkWords S.n 8176 4 l₁]) 0 0 0
  opening g (tapeThree g) ⟨y.n, 13, y.lo, 0, 1⟩ S.slots y.rate y.queries y.levels y.pow f.1 1
    fun _ => ⟨c.1, c.2.1, eqv 6 (drop 13 c.2.1), c.2.2⟩
  finished
/-- The check of the whole form after the known words. -/
def checkWhole (S : Digested) : Soft St Unit := do
  let f ← sampled g S.n 13
  let o ← heldFront (tapeThree g) nine five true S 11 0 12
  restWhole g y S f (o.2.planes S.r S.high)
  Soft.need (WholeTests nine five true S o.1 o.2)

variable (H : Aggregate.Half.Data)
/-- The opening of the sample and of the claim on planes, and the test that nothing is left. -/
def restHalf (f : Dig × (ℕ → E4) × (ℕ → E4) × E4) (l : Linked E4) : Soft St Unit := do
  opening g (tapeThree g) ⟨y.n, 10, y.lo, 3, 7⟩ H.slots y.rate y.queries y.levels y.pow f.1 2 fun t =>
    if t = 0 then ⟨f.2.1, f.2.2.1, fun b => algebraMap K E4 (Fields.word (2 ^ b)), f.2.2.2⟩
    else ⟨cat (H.r - 4) (drop 4 l.bits.row) l.bits.word, cat 4 l.bits.row (drop H.high l.bits.word), eqv 6 l.bits.bit,
      l.bits.value⟩
  finished
/-- The weights of the eleven segments in the half form. -/
def halfWeight (x : Points F9 G5) (m : ℕ) : F9 :=
  if m < 5 then H.weight nine x.rho x.xs x.xu m else 32 * H.weight nine x.rho x.xs x.xu (m + 1)
/-- A public table on slots and coefficients at the points of the rounds. -/
def clearAt (x : Points F9 G5) (f : ℕ → ℕ → ℤ) : F9 :=
  ∑ j ∈ range H.s, eqR H.n x.xs j * ∑ u ∈ range 256, eqR 8 x.xu u * f j u
/-- The value that the rows over F must take in the half form. -/
def halfRing (x : Points F9 G5) : F9 := let set := signed H.toDigested x
  x.claim + 524091 * set * ∑ m ∈ range 5, halfWeight H x m - (H.weight nine x.rho x.xs x.xu 5 * clearAt H x H.c +
    ∑ k ∈ range 6, halfWeight H x (5 + k) * (523776 * clearAt H x (H.w₁ · k) - 523777 * set))
/-- The tests of the half form. -/
def HalfTests (x : Points F9 G5) (l : Linked E4) : Prop :=
  Tests nine five true H.toDigested x l (halfRing H x) (H.power nine five (sums x l (halfWeight H x)))
/-- The check of the half form after the known words. -/
def checkHalf : Soft St Unit := do
  let f ← sampled g H.n 10
  let o ← heldFront (tapeThree g) nine five true H.toDigested 11 0 12
  restHalf g y H f o.2
  Soft.need (HalfTests H o.1 o.2)

end Refine.Flat203
