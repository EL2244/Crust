import Gyre.Async.Statement.Game.Ordinary
/-! # The premise on approvals in the game with digests

The claim of `Statement/Game/Ordinary` counts a message as given once an honest process holds it as a MSG under the
key. This module restates that premise in terms of approvals, which the game models. An honest process takes the fact
`ok (msg key m)` through the action approve when the adversary calls it. The game is `Digests.real` of
Gyre.Async.Statement.Game.Digests, with a final test that reads the state.

`Backed` gives a list `js` of T or more members of one signing session on the key. More than f of them are honest, and
each honest member of `js` approved the message under the session's key and echoed it there. It is weaker than a rule
that the same T members approve the message for that set, in three ways. First, an approval names the key and the
message but not the set. Second, committees allow at most f corrupt positions with 2f + 1 ≤ T, not T - 1. Third, T, f
and the members come from the session's own committee, which a resharing may move to other parties.

`Approved` gives one honest member of a signing session on the key that approved the message and echoed it there. It
names no size of set. Identity signatures are ideal, so the model leaves out how a member decides to approve and
whether members run other protocols with the same identity keys. FIPS 204's hash and ExpandA are fixed functions here.
An approval is never withdrawn and carries no time.

The step from a held MSG to `Backed` uses the invariant on reachable states (`loc_reach`) and not `NoLuck`, so it
needs no further term. -/
open Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Approval
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Join Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L))

/-- The output of session `s` has the `rho` and `t` of the key `k`, and the message number `m` encodes the bytes `msg`. -/
def Names (k : Key) (msg : Bytes) (s : Sd L) (m : ℕ) : Prop :=
  (p.keyAt u s).rho = k.rho ∧ (p.keyAt u s).t = k.t ∧ p.enc m = msg
/-- One signing session `s` on the key, an index `i`, a message number `m` for `msg` and a list `js` of members of `s`
satisfy the following. The list has length at least `s.t` and holds more than `s.f` honest members. For each honest
member of `js`, some process of its party has echoed `msg s i m` and holds `ok (msg key m)` for some key of the
session. -/
def Backed (k : Key) (msg : Bytes) : Prop := ∃ s i m js, Names p u k msg s m ∧ s.hd.kind = .sign ∧
  memberSet s js = true ∧ s.t ≤ js.length ∧ s.f < (js.filter (c.honest s)).length ∧ ∀ j ∈ js, c.honest s j = true →
    ∃ x ∈ σ.procs, s.party j = some x.party ∧ .echoed (.msg s i m) ∈ x.mem ∧ ∃ key ∈ s.key, .ok (.msg key m) ∈ x.mem
/-- A process of an honest member of a signing session on the key approved the message under the session's key and echoed
it in that session. The echo shows that the process ran the session, so the session is more than a name. -/
def Approved (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (k : Key) (msg : Bytes) : Prop :=
  ∃ s i m j, Names p u k msg s m ∧ s.hd.kind = .sign ∧ j ∈ s.members ∧ c.honest s j = true ∧
    ∃ x ∈ σ.procs, s.party j = some x.party ∧ .echoed (.msg s i m) ∈ x.mem ∧ ∃ key ∈ s.key, .ok (.msg key m) ∈ x.mem
variable [Fintype L] (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
/-- This runs `Digests.real` and ends in one test. The test holds when some key of the game exists under which Verify
accepts the adversary's output, the output uses at most 55 hints, and its message fails `ok`. -/
def fails (ok : Public → Ctx Fq (V L) ℕ → State ℕ (V L) → Key → Bytes → Prop) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := plain (inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (reply p H τ υ ς (c.step .none) x σ)) .init
  pure (decide (∃ y ∈ p.keysIn u c σ, Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f = pure true ∧
    Circuit.hints f.h ≤ 55 ∧ ¬ ok u c σ y.1 f.msg))
variable (L)
/-- This premise covers every setup with `p.Ok` and `Blind`, every adversary bounded by `q` and `a`, and six or more
passes. For all large `S`, the probability that `Backed` fails has the bound of `Ordinary.Unforgeable`. For every `S`,
`Approved` fails no more often than `Backed`. -/
def Premise : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a passes : ℕ), p.Ok → Blind p → Bounded 𝒜 q a → 6 ≤ passes →
  (∀ᶠ S in Filter.atTop, Coin.Pr (fails p H Ex S 𝒜 (Backed p)) ≤
    Ordinary.terms p H Ex (p.sim H S (wrap p 𝒜)) passes + p.cost H Ex S (wrap p 𝒜) forged q a + unbound) ∧
  ∀ S, Coin.Pr (fails p H Ex S 𝒜 (Approved p)) ≤ Coin.Pr (fails p H Ex S 𝒜 (Backed p))
end Gyre.Async.Approval
