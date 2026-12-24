import Gyre.Async.Quantum.Statement.HashedGame
/-! # Gyre with real digests: the simulator

This module defines the simulator for the acts of Gyre.Async.Quantum.Statement.HashedActs. It follows `Setup.sim` of
Gyre.Async.Statement.Game.Simulator, with three changes.

- It reads the values of a counted dealing from the points of honest members (`held`). `Setup.sim` reads all leaves of
the header instead.
- It builds an honest dealer's trees again from the dealer's keys. `p.excused` reads those trees.
- It takes three kinds of digests from a second table `h'` of its own: the digests of hidden leaves, the digests of
key hashes, and the digests of vectors between honest positions.

The simulator answers each call of a stream or of `h` with one entry of a table, and it reads no state to do so. -/
open Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)
  (h h' : In (V L) → Ans L) (τ τ' : Place (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L) (m : Rec L)
/-- `Setup.own` in the state σ. A stream between two honest positions reads the second table τ' at key 0, and every other
stream reads τ. The forms are those of `p.excused`, except form 2 of an honest member. That form adds to its linear
part the term (φ 0)(y)·(φ 1)(y) − (φ 2)(y) on the mask `.mask 60`. Here y is the values at zero under the header that
the member builds from its keys and from the share it joined with. -/
def own (σ : State ℕ (V L)) (circ : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  let c := params p u h τ π circ fun s b i l key v =>
    if p.pair s i l then τ' (.stream s b i l 0 v) else τ (.stream s b i l key v)
  { p.excused c with
    forms := fun s i prev N ro ms e =>
      let sh := (σ.procs.findSome? fun x => (x.joinedAt s).filter (·.1 = i)).elim [] (·.2)
      let φ := c.forms s i prev N ro ms
      let y := atZero c s i ⟨prev, N, (c.mkHeader s i prev N (keys τ s (prev.length + 1) i) sh).roots, ms, []⟩
      if e = 2 ∧ c.honest s i then ⟨(φ 2).lin + ((φ 0).ev y * (φ 1).ev y - (φ 2).ev y) • .proj (.mask 60), (φ 2).cst⟩
      else φ e }
/-- The simulator's own values at 0 in the session s, under the DEAL 1 that x holds. It reads the points of honest members
(`held`). -/
def mine (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (x : Proc ℕ (V L)) (s : Sd L) : Wire → V L :=
  c.wires .none s ⟨(Ctx.gateDeal .none x s 1).toList, [], none, []⟩ (held c σ s)
/-- `Setup.play`, the step of the simulator's state. A local act of a running process uses the context `own` in the
current state. For an arithmetic act, the context instead uses the circuit `m.circ` on the simulator's own values
(`mine`) and on the Lagrange coefficient of the process's position. Local acts compute digests with the tables h and
h'. A join act runs with the flag `joinAnyShare` on, and every other local act runs with all flags off. Acts that are
not local are steps of `own` with all flags off. -/
def play (way : Way (V L)) : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))
  | .loc pid b, σ => (σ.running pid).bind fun x =>
    let c := own p u h τ τ' π σ (p.circuit u H)
    let c' := match b with
      | .arith a => own p u h τ τ' π σ (m.circ u c a.sid (mine c σ x a.sid)
          (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0)) (a matches .toKings _ .coms))
      | _ => c
    (act (digs p h h') c' (if b matches .join _ then .only .joinAnyShare else .none) (c.auth σ) x way b).map (σ.add pid x)
  | a, σ => (own p u h τ τ' π σ (p.circuit u H)).step .none a σ
/-- `Setup.before`, which reads the simulator's own values at the step `coms` alone. At `coms` the simulator goes through
the kept pairs (j, k). It handles each pair that has no commitment yet, while fewer than `p.NC` commitments are made.
For such a pair it asks the ideal for a commitment (`Ask.commit`) to the new chunk minus l times the new value, where
l is the Lagrange coefficient of j. It then records the reply and counts it. All other steps are those of `p.before`. -/
def before (x : Proc ℕ (V L)) (s : Sd L) (pub : Pub ℕ (V L)) : Step → Game.Sim (Rec L)
  | .coms => let c := own p u h τ τ' π m.σ (p.circuit u H); let y := mine c m.σ x s; let η := c.shapeOn .none s pub
    (p.kept s pub).foldlM (init := m) fun m (j, k) => if m.com s (j, k) = none ∧ m.made < p.NC then do
      let l := p.lagOut s pub j
      let w : Vec 6 Fq ← Coin.call (Ask.commit (origin s) k l fun i =>
        p.sc (nth ((c.newChunk s η pub.vals y k j).1 - l • c.newVal s η pub.vals y k) i))
      pure { m with com := Function.update m.com s (Function.update (m.com s) (j, k) w), made := m.made + 1 } else pure m
  | st => p.before u H τ τ' 0 π m x s pub st
/-- `Setup.ahead`, the work the simulator does before it runs an act; an act that fails does nothing. A join to a signing
session fills the precomputation for each of its 64 attempts that has none yet. Each such attempt gets 28 steps from
the ideal (`Game.steps` at `attemptNo s r`). An act `showPts` or `toKings` of a running process runs `before` on the
output of gate 1. All other acts do nothing. -/
def ahead (a : Act ℕ (V L)) (way : Way (V L)) : Game.Sim (Rec L) :=
  if (move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ).isNone then pure m else match a with
  | .loc _ (.join s) => (List.range (if s.hd.kind = .sign then 64 else 0)).foldlM (init := m) fun m r =>
      if m.pre (attemptNo s r) = [] then do
        pure { m with pre := Function.update m.pre (attemptNo s r) (← steps (origin s) (attemptNo s r) 28) } else pure m
  | .loc pid (.arith (.showPts s st)) | .loc pid (.arith (.toKings s st)) => ((m.σ.running pid).bind fun x =>
      ((own p u h τ τ' π m.σ (p.circuit u H)).gate .none x s st 1).map fun pub =>
        before p u H h τ τ' π m x s pub st).getD (pure m)
  | _ => pure m
/-- The simulator's answer to a call. A stream call returns the entry of τ, and a call of h returns the entry of the table
h; neither reads the state. A call of the hash goes to the ideal as `Ask.hash`. An act first runs `ahead` and then
moves the state with `play`. The simulator returns what the adversary sees in the new state under `own`, and it keeps
the old state if the act fails. -/
def answer : (x : Call (V L)) → Rec L → Game.Sim (x.Reply × Rec L)
  | .stream s b i l key v, m => pure (τ (.stream s b i l key v), m)
  | .hash x, m => pure (h x, m)
  | .fips x, m => (·, m) <$> Coin.call (Ask.hash x)
  | .act a way, m => do
    let m ← ahead p u H h h' τ τ' ς π m a way
    let σ' := move p τ (p.open ς) (play p u H h h' τ τ' π m way) a m.σ
    pure (σ'.map fun σ' => see p (digs p h h') (own p u h τ τ' π σ' (p.circuit u H)) σ', { m with σ := σ'.getD m.σ })
/-- The simulator, as a program that calls the ideal for many keys. It draws uniform tables τ and τ' of values, h and h'
of digest answers, ς of 256-bit strings and π of values. It then serves the adversary with `answer`, starting from the
empty record. -/
def sim [Fintype L] (S : Inputs L) (𝒜 : Adv L) : User := fun u => do
  let τ := inField sidOf (table S.1 (← Coin.unif (S.1 → V L))); let τ' := inField sidOf (table S.1 (← Coin.unif (S.1 → V L)))
  let h := table S.2.1 (← Coin.unif (S.2.1 → Ans L)); let h' := table S.2.1 (← Coin.unif (S.2.1 → Ans L))
  let ς := bytes S.2.2.1 (← Coin.unif (S.2.2.1 → Fin (2 ^ 256))); let π := table S.2.2.2 (← Coin.unif (S.2.2.2 → V L))
  Prod.fst <$> (𝒜 u).serve (answer p u H h h' τ τ' ς π) ⟨.init, fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0, 0, []⟩
end Gyre.Async.Hashed
