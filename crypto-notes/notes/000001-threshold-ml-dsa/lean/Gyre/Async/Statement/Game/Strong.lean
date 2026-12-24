import Gyre.Async.Statement.Circuit.Maps
import Gyre.Async.Statement.Game.Ordinary
/-! # Strong unforgeability of the asynchronous protocol

This module states strong unforgeability for the signing circuit with its own key.

It defines when the run counts a signature as given (`Gave`). Every attempt of an attempt set that step 7 accepts
counts as given, with the signature that step 8 would read from the attempt's true values. The specification counts
only the picked attempt of an attempt set. The two rules therefore agree only at w = 1, one attempt per attempt set.
`Setup.Ok` allows w up to 4, and for w above 1 this claim counts more as given, so it is weaker than the strong form
in the specification.

An attempt counts once an honest process has used its step 6. The model records this when the process makes its
points, before any send, even if the attempt stops before step 8. A rejected attempt gives nothing.

A forgery is a `Forgery` (message, c~, z and hints) that Verify accepts under a key of the run and that the run did
not give under that key, on a new or an old message. Forgeries are decoded signatures, so the claim on bytes needs
`sigDecode` to be one to one. `Fips204.Main.canonical` proves this, and no claim joins it to `Forgery`.

The places, adversaries and conditions are those of the weak form. Everything that the weak form takes as ideal,
changes or leaves out applies here too, except strong unforgeability itself. `Gyre.Async.Statement.Game.Run` and
`Gyre.Async.Statement.Game.Ordinary` leave it out, and this module adds it.

The event (`Forged`) and the cost differ from the weak form. The reductions to Hide run `marker` under the test
`marked`. The mark reads H as a fixed function, and no claim counts its work: one Verify per key and one signature per
message.

`Gave` reads D and the other openings of prepare from what step 6 took. This holds except in unlucky cases.

This module proves no claim that `real` and the cost settle on large enough sets of inputs, as `Settles` does for the
weak form. This question is open. -/
open Gyre.Async.Circuit Gyre.Async.Game Gyre.Async.Ordinary Common Common.Coin
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Digests Classical
open scoped BigOperators
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)

/-- The run gave `f` under the key `k`. An honest process has used step 6 (W) of attempt `r` of a session on that key. The
lists that the circuit's steps 6 to 8 give contain `f` with probability 1, on the true values of that attempt and of
s1. The model records the step as used when the process makes its points. It reads hidden values at 0 from the points
that the counted headers bind, in the same way as `keysIn` reads t. D and the other openings of prepare come from
`pub.vals`. These match what step 6 took, except in unlucky cases. -/
def Gave (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (k : Key) (f : Forgery) : Prop :=
  ∃ s r pub rd, (s, Step.w r, pub) ∈ used σ ∧ p.keyAt u s = k ∧
    p.ready H k s (c.shapeOn .none s pub) pub.vals r = some rd ∧
    let φ : Sv → Fq := Sc.ev fun w i => p.sc (c.wires .none s pub (c.truePt s 0) w i)
    let n := pub.msg.getD 0
    PrH H ((fun l => decide (f ∈ l)) <$> gives k.A k.t rd.d (p.enc n) (p.mu H k n)
      (finish k.A k.t (φ ∘ keyS1) (rd.map φ) (p.mu H k n))) = 1
/-- Verify, with its limit of 55 hints, accepts `f` under a key of the run, and the run did not give `f` under that key. -/
def Forged (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (f : Forgery) : Prop :=
  ∃ y ∈ p.keysIn u c σ, PrH H (Circuit.verify y.1.rho y.1.A y.1.t f) = 1 ∧ ¬ Gave p u H c σ y.1 f

/-- The message calls that the simulator made, each with its key number, attempt and message. -/
abbrev Log := List (ℕ × ℕ × Bytes)
/-- This function passes each call on and notes each message call in the log. -/
def noted : (x : Ask) → Log → Game.Sim (x.Reply × Log)
  | .message κ i m, l => (·, (κ, i, m) :: l) <$> Coin.call (Ask.message κ i m)
  | x, l => (·, l) <$> Coin.call x
/-- The simulator's records show `f` as the signature of attempt `i` on `msg` under `k`. The mask m (code name `lam`) is
in the ideal's record, which the simulator fills at step 6. The public part of step 8 gives `f` with probability 1. D
is the fourth opening of prepare, at index 3. -/
def Shows (m : Rec L) (k : Key) (i : ℕ) (msg : Bytes) (f : Forgery) : Prop :=
  let v := m.fin i
  v.getD 3 [] ≠ [] ∧ PrH H ((fun g => decide (f = g)) <$> signature k.A k.t
    (fun c => ((m.pre i).getD 3 []).getD c 0) msg (take 64 (H (take 64 (H (pkEncode k.rho k.t)) ++ msg)))
    (v.getD 0 []) (v.getD 1 []) (v.getD 3 [])) = 1
/-- Verify accepts `f` under the key that opened at place `j`. The records show `f` for no logged message under that key. -/
def Fresh (m : Rec L) (l : Log) (f : Forgery) (j : ℕ) : Prop := ∃ κ, m.keys.reverse[j]? = some κ ∧
  let k := u.key (m.ω κ) (m.t κ)
  PrH H (Circuit.verify k.rho k.A k.t f) = 1 ∧ ∀ i msg, (κ, i, msg) ∈ l → ¬ Shows H m k i msg f
/-- The output of `marker`. Its c~ has j + 1 bytes for a place j below `NG` at which `f` is fresh, and no bytes if there
is no such place. -/
def mark (m : Rec L) (l : Log) (f : Forgery) : Forgery :=
  ⟨[], if h : ∃ j < p.NG, Fresh u H m l f j then List.replicate (h.choose + 1) 0 else [], 0, fun _ => false⟩
variable [Fintype L] (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
/-- This is `Setup.sim` of `Gyre.Async.Statement.Game.Simulator`, changed in two ways. It notes its messages with `noted`,
and it outputs the `mark` in place of the forgery. -/
def marker : User := fun u => do
  let τ := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))); let τ' := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L)))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L))); let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256)))
  let π := table S.2 (← Coin.unif (S.2 → V L))
  (fun r => mark p u H r.1.2 r.2 r.1.1) <$> ((𝒜 u).serve (p.answer u H τ τ' υ ς π)
    ⟨.init, fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0, 0, []⟩).serve noted []
/-- The test accepts when the output names a place, that is, when its c~ is not empty. -/
def marked : Test := fun _ _ g => pure (decide (g.ct ≠ []))
/-- The bound of `Setup.cost` with `marker` in the reductions to `Hide`. It sums the luck term, q / 2^256, and, for each j
below `p.NC`, the hiding advantage of `toHide` run on `marker` under the test `marked`. -/
def cost (q a : ℕ) : ℝ :=
  p.luck q a + q / 2 ^ 256 + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (marker p H S 𝒜) marked j)
/-- This is `Digests.real` of `Gyre.Async.Statement.Game.Digests`, with `Forged` as its end event. -/
def real : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := plain (inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (reply p H τ υ ς (c.step .none) x σ)) .init
  pure (decide (Forged p u H c σ f))

/-- The terms of the theorem on the online game (`Gyre.Online`) in the strong form. The sum runs over each place at which
a key may open. -/
def terms (𝒮 : User) (passes : ℕ) : ℝ := let W := Common.World.plain H Ex
  ∑ i ∈ Finset.range p.NG, (W.suf65 true passes (Gyre.Online.toStock W passes (forger H Ex 𝒮 i))
    + ∑ r ∈ Finset.range p.N, W.mlwe65 (Gyre.Online.toMlwe W true passes (forger H Ex 𝒮 i) r)
    + (p.N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (Ex rho))) + p.N / 2 ^ 299) + p.N * passes / 2 ^ 25600)
variable (L)
/-- Strong unforgeability for a stock signer that makes six passes or more. Take any setup with `p.Ok` and `Blind p`, and
any adversary within bounds q and a. Then, for all large enough S, `real` has probability at most the simulator's
`terms` on the wrapped adversary, plus `cost`, plus `unbound`. The stock signer's forger bounds its calls as in the
weak claim. -/
def Unforgeable : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a passes : ℕ), p.Ok → Blind p → Bounded 𝒜 q a →
  6 ≤ passes → ∀ᶠ S in Filter.atTop,
    Coin.Pr (real p H Ex S 𝒜) ≤ terms p H Ex (p.sim H S (wrap p 𝒜)) passes + cost p H Ex S (wrap p 𝒜) q a + unbound
end Gyre.Async.Strong
