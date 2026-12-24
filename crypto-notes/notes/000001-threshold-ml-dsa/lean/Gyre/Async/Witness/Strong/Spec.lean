import Gyre.Async.Statement.Game.Strong
/-! # Facts and witnesses on what counts as given

This module states facts about the signatures that a run gives, and it supplies witnesses for some of them.

`FewGiven` bounds `Gave` by all used steps of all processes, not by attempts. It also holds if `Gave` is empty or
names a wrong `Forgery`, so it shows only that `Gave` is finite.

`WeakIsStrong` says that `Forged` is not smaller than `forged` in a reachable state of good parameters. `GaveReached`
meets its premises `Good` and `Reachable` beside a weak forgery. It uses a reachable state with no corrupt party, and
with H, A and the key zero.

`ShowsGiven` ties the simulator's records to `gives`, and `ShowsMet` meets `Shows`.

No claim turns `WeakIsStrong` into a probability bound in the game with digests. Open points:
- a run of that game where `Gave` has positive probability (`Occurs` of Witness/Chance/Spec shows this for `Forged`);
- a state where `Forged` fails under every key;
- a bound on `Gave` by attempts;
- a case of the last two hypotheses of `ShowsGiven`;
- `p.Ok` in `GaveReached`;
- a witness reading `Fresh` or `mark`. -/
open Gyre.Async.Circuit Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Join Classical
variable (L : Type) [Field L] [Algebra Fq L]
/-- For every setup, run and key, some list holds every `Forgery` that the run gave under that key. The list is no longer
than the list of used steps. The bound counts all used steps of all processes, not attempts. -/
def FewGiven : Prop := ∀ (p : Game.Setup L) u H c σ k, ∃ l : List Forgery, l.length ≤ (used σ).length ∧
  ∀ f, Gave p u H c σ k f → f ∈ l
/-- In a reachable state of good parameters, take any forgery of the weak form, which `forged` accepts under the keys of
the run. Each such forgery is a strong forgery in the sense of `Forged`. -/
def WeakIsStrong : Prop := ∀ (p : Game.Setup L) u H (c : Ctx Fq (V L) ℕ) σ f, c.Good → c.Reachable .none σ →
  forged (fun x => pure (H x)) (p.keysIn u c σ) f = pure true → Forged p u H c σ f
/-- Suppose a record holds the openings of a run of `prepare`, and its first four final openings match a run of steps 6 to
8 of `finish` on that result. Then the record shows `f` for a message exactly when `gives` lists `f` with probability
1. -/
def ShowsGiven : Prop := ∀ H (m : Rec L) (k : Key) i msg s1 r v f,
  let mu := take 64 (H (take 64 (H (pkEncode k.rho k.t)) ++ msg))
  Runs H (prepare k.A) (m.pre i) (some r) → Runs H (finish k.A k.t s1 r mu) v none →
  (∀ j < 4, (m.fin i).getD j [] = v.getD j []) → (Shows H m k i msg f ↔
    PrH H ((fun l => decide (f ∈ l)) <$> gives k.A k.t r.d msg mu (finish k.A k.t s1 r mu)) = 1)
/-- Some record holds the openings of a run of `prepare` and shows a signature that `verify` accepts with probability 1. -/
def ShowsMet : Prop := ∃ H, ∃ (m : Rec L) (k : Key) (i : ℕ) (msg : Bytes) (r : Ready Fq) (f : Forgery),
  Runs H (prepare k.A) (m.pre i) (some r) ∧ Shows H m k i msg f ∧ PrH H (Async.Circuit.verify k.rho k.A k.t f) = 1
/-- For some parameters over `GaloisField q 48`, a reachable state of good parameters has a key under which the run gave
an `f` that `verify` accepts. Under that key, `verify` also accepts a `g` that the run did not give. This `g` is a
forgery of both the weak and the strong form. -/
def GaveReached : Prop := ∃ (p : Game.Setup (GaloisField q 48)) (u τ υ π H : _) (σ : State ℕ _), let c := p.game u H τ υ π
  c.Good ∧ c.Reachable .none σ ∧ ∃ y ∈ p.keysIn u c σ, ∃ f g,
    Gave p u H c σ y.1 f ∧ PrH H (Async.Circuit.verify y.1.rho y.1.A y.1.t f) = 1 ∧
    ¬ Gave p u H c σ y.1 g ∧ PrH H (Async.Circuit.verify y.1.rho y.1.A y.1.t g) = 1 ∧
    forged (fun x => pure (H x)) (p.keysIn u c σ) g = pure true ∧ Forged p u H c σ g
end Gyre.Async.Strong
