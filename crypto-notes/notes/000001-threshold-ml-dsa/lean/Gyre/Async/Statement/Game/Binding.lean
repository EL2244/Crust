import Gyre.Async.Statement.Game.Calls
/-! # The simulator's own values, and the chance that the commitment does not bind

The simulator holds no hidden share. It reads its own values at 0, excuses honest dealers from true openings, and
moves points by multiples of the polynomial `lag`, which is 1 at 0 and 0 at the corrupt positions. `unbound` is the
chance that B1 sends two binary openings to one value. -/
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L)

abbrev Sim := Coin.Prog Arith.Call Arith.Call.Reply

/-- The value at 0 of the dealing by `i` for the value `v`. For an honest dealer, it interpolates at 0 the points that the
header `H` binds at the first `s.f + 1` members other than `i`. For a corrupt dealer, it takes the true point at 0. -/
def atZero (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (i : ℕ) (H : Header ℕ (V L)) (v : Val) : V L :=
  if c.honest s i then c.I.interp ((s.members.erase i).take (s.f + 1)) (c.boundPt s i H · v) 0 else c.truePt s 0 i H v
/-- The setup in which an honest dealer needs no true opening. An honest dealer's dealing gains the value `mask 60`, which
lies outside its layout, and its point at position `l` is `lag s l`. The form with index 2 (S′) of an honest dealer
gains a multiple of that value, so that the ends meet at 0. The multiple is the product of the forms with index 0 and
1, minus the form with index 2, all evaluated at the values from `atZero`. All other streams and forms stay as in `c`. -/
def Setup.excused (c : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  { c with
    strm := fun s b i l key u => if c.honest s i ∧ u = .point (.mask 60) then p.lag s l • 1 else c.strm s b i l key u
    forms := fun s i prev N ro ms e => let φ := c.forms s i prev N ro ms; let x := atZero c s i ⟨prev, N, ro, ms, []⟩
      if e = 2 ∧ c.honest s i then ⟨(φ 2).lin + ((φ 0).ev x * (φ 1).ev x - (φ 2).ev x) • .proj (.mask 60), (φ 2).cst⟩
      else φ e }
variable (B : Com)
variable [Fintype L]

/-- The probability that the commitment key B1 sends two binary openings to one value. The function `B` is drawn uniformly
from `Com`, and the event is that two different inputs `r ≠ r'` give the same first 256 output bits. This probability
bounds the chance of the stop BIND from above, once for all openings. `Proof/Binding` proves 2^-138. Lemma 14 of proofs/gyre-async.md pays 2^-1742 for each
opening that a session draws, which no claim here proves. -/
def unbound : ℝ := Coin.Pr do
  let B ← Coin.unif Com
  pure (decide (∃ r r', r ≠ r' ∧ ∀ c < 256, nth (B.app (bits r)) c = nth (B.app (bits r')) c))
end Gyre.Async.Base
