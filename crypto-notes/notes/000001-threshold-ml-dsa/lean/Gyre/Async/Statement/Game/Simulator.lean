import Gyre.Async.Statement.Game.Binding
import Gyre.Async.Statement.Game.FallbackView
import Gyre.Async.Statement.Game.Run
import Gyre.Async.Statement.Model.Claims
import Gyre.Async.Statement.Model.Taken
/-! # Gyre from key generation on: the simulator and the claims

This module defines the simulator for the game of `Gyre.Async.Statement.Game.Run`. The simulator runs the adversary of
that game once. It plays the honest processes by the acts of the protocol model, on tables of its own. So it makes its
own keys, shares, openings and encrypted shares. The values it gives to corrupt parties and the shares it reveals are
also its own.

The simulator moves four kinds of opened values onto those of the ideal of `Gyre.Async.Statement.Game.Ideal`:
- the commitments of kept positions,
- ω,
- t,
- the steps of signing.

A point at position j moves by lag j times the gap. Lag is 1 at 0 and 0 at the corrupt positions. An honest dealer
needs no true opening, and a join does not test the share.

Box M runs on the simulator's own points, as in `Gyre.Async.Statement.Game.FallbackView`, with 0 for the bytes between
honest positions. The simulator uses only interpolation, the circuits' own maps and the function H. A build draws each
answer of a table when it first reads it. The claims of this module lead to the theorem on the online game
(`Gyre.Online`). -/
open Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (u : Public) (H : Bytes → Common.Out)
/-- Encodes the head `h` as a number. The code covers its sequencer and its kind (1 for signing, 2 for resharing, 3 for
key generation). It also covers the target's fields `ps`, `f` and `t`, the tag, the number and the lives. -/
def code (h : Head ℕ) : ℕ := Encodable.encode (h.sequencer, (match h.kind with | .sign => 1 | .reshare => 2 | .keygen => 3 : ℕ),
  h.target.ps, h.target.f, h.target.t, h.tag, h.num, h.lives)
/-- The ideal's number of the key generation from which the session descends. -/
def origin (s : Sd L) : ℕ := code s.origin.hd
/-- The ideal's number of attempt `r` of the session `s`. It encodes the code of the head of `s`, the codes of the heads
of its sources, and `r`. A sid has one held output, so the fields of the OPENs tell sessions apart. -/
def attemptNo (s : Sd L) (r : ℕ) : ℕ := Encodable.encode (code s.hd, s.src.map (code ·.1), r)
/-- The state of the protocol game together with what the ideal gave. This covers the openings of prepare and finish by
attempt, the commitments by session, position and chunk, and ω and t by key. Two counters and a list of keys record the calls to the
ideal. -/
structure Rec (L : Type) where
  /-- The state of the protocol game. -/
  (σ : State ℕ (V L))
  /-- The openings of prepare that the ideal gave, by attempt number. -/
  (pre fin : ℕ → List (List Fq))
  /-- The commitments that the ideal gave, by session and by position and chunk. -/
  (com : Sd L → ℕ × ℕ → Option (Vec 6 Fq))
  /-- The value ω that the ideal gave, by key. -/
  (ω : ℕ → Omega)
  /-- The vector t that the ideal gave, by key. -/
  (t : ℕ → Vec 6 Fq)
  /-- The number of message calls made to the ideal. -/
  (sent made : ℕ)
  /-- The keys for which the simulator has asked the ideal for ω and t. -/
  (keys : List ℕ)
/-- What the ideal opened for a step of the session `s` with `n` attempts. The result depends on the step:
- For `pre j`, it is the prepare openings at the indices of `group j`, over all `n` attempts.
- For `psi r`, it is items 1 and 2 of the finish openings of attempt `r`.
- For `w r`, it is items 0 and 4 of those openings.
- For `lam r` (the mask m), it is item 3 of those openings.
- For `rho` and `pub`, it is ω and t of the origin key.
- For any other step, the list is empty. -/
def Rec.opened (m : Rec L) (s : Sd L) (n : ℕ) : Step → List Fq
  | .pre j => (List.range n).flatMap fun r => (group j).flatMap fun i => (m.pre (attemptNo s r)).getD i []
  | .psi r => (m.fin (attemptNo s r)).getD 1 [] ++ (m.fin (attemptNo s r)).getD 2 []
  | .w r => (m.fin (attemptNo s r)).getD 0 [] ++ (m.fin (attemptNo s r)).getD 4 [] | .lam r => (m.fin (attemptNo s r)).getD 3 []
  | .rho => List.ofFn (m.ω (origin s)) | .pub => List.ofFn (m.t (origin s)) | _ => []
/-- An opening that B1 sends to `g.1` and B2 sends to `g.2`. Ring elements 2 to 6 hold `g.2`, and element 1 makes up the
rest. -/
def solve (B : Com) (g : V L × V L) : V L :=
  let r : V L := fun c => if 256 ≤ c.1 ∧ c.1 < 1536 then nth g.2 (c - 256) else 0; r + (g.1 - B.part 0 256 r)
/-- The circuit of `c` in the session `s` at a position where lag is `a`, on the simulator's own values `y`. Each form
gains `a` times the ideal's value less its own. In a product of a signing session, the form `l` takes this change; in
other sessions the products keep their forms. The forms of ω and t move in the same way. For the step coms, which `b`
names, a kept position's opening takes the change of its commitment. -/
def Rec.circ (m : Rec L) (c : Ctx Fq (V L) ℕ) (s : Sd L) (y : Wire → V L) (a : Fq) (b : Bool) : Circ Fq (V L) ℕ :=
  let gap η st v (x : V L) := a • (algebraMap Fq _ ((m.opened s (c.circ.nattempts s η) st).getD v 0) - x)
  let moved {ι : Type} η st (y : ι → V L) (φs : List (Form Fq (V L) ι)) : List (Form Fq (V L) ι) :=
    φs.zipIdx.map fun (φ, v) => ⟨φ.lin, φ.cst + gap η st v (φ.ev y)⟩
  { c.circ with
    forms := fun s η ms vals st => moved η st y (c.circ.forms s η ms vals st)
    prods := fun s η vals j => if s.hd.kind ≠ .sign then c.circ.prods s η vals j else
      (c.circ.prods s η vals j).zipIdx.map fun ((φ, ψ, l), v) =>
        (φ, ψ, ⟨l.lin, l.cst - gap η (.pre j) v (φ.ev y * ψ.ev y - l.ev y)⟩)
    omega := moved (.first []) .rho (fun k => y (.key k)) c.circ.omega
    tee := fun xs => moved (.first []) .pub (fun k => y (.key k)) (c.circ.tee xs)
    bits := fun s η vals k j => let φ := c.circ.bits s η vals k j
      ((m.com s (j, k)).filter fun _ => b).elim φ fun w => ⟨φ.lin, φ.cst + a • solve u.1
        ((vec fun i : Fin 256 => nth w i, vec fun i : Fin 1280 => nth w (256 + i)) - c.com (c.newChunk s η vals y k j))⟩ }
variable (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L) (m : Rec L)
/-- The parameters on the circuit `circ`. A stream between two honest positions reads a second table `τ'`, and every other
stream reads `τ`. The parameters excuse an honest dealer from a true opening. -/
def Setup.own (circ : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ := p.excused <| p.params u τ υ π circ fun s b i l key v =>
  if p.pair s i l then τ' (.stream s b i l 0 v) else τ (.stream s b i l key v)
/-- The simulator's own values at 0 in the session `s`, under the DEAL 1 that `x` holds. -/
def mine (c : Ctx Fq (V L) ℕ) (x : Proc ℕ (V L)) (s : Sd L) : Wire → V L :=
  c.wires .none s ⟨(Ctx.gateDeal .none x s 1).toList, [], none, []⟩ (atZero c s)
/-- One step of the simulated game. A local arithmetic act of a process runs on the moved circuit `Rec.circ`. The lag of
that circuit is that of the position at which the process joined the session, or of position 0 if there is none. The
act that sends the commitments to the kings also moves the commitments. A join runs with the flag that accepts any
share. All other acts run on the unmoved circuit. -/
def Setup.play : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))
  | .loc pid b, σ => (σ.running pid).bind fun x =>
    let c := p.own u τ τ' υ π (p.circuit u H)
    let c' := match b with
      | .arith a => p.own u τ τ' υ π (m.circ u c a.sid (mine c x a.sid) (p.lag a.sid (((x.joinedAt a.sid).map Prod.fst).getD 0))
          (a matches .toKings _ .coms))
      | _ => c
    (c'.act (if b matches .join _ then .only .joinAnyShare else .none) (c.auth σ) x b).map (σ.add pid x)
  | a, σ => (p.own u τ τ' υ π (p.circuit u H)).step .none a σ
/-- The value at `j` of the polynomial of degree d′ that is 1 at 0 and 0 at the target's positions that are not kept.
These positions number at most f′ + a′ (rule S2, and Few on the approved target). The polynomial is also 0 at the
first numbers above n′, enough of them to reach degree d′. -/
def Setup.lagOut (s : Sd L) (pub : Pub ℕ (V L)) (j : ℕ) : Fq := let Z := s.positions'.filter fun h => (h, 0) ∉ p.kept s pub
  Hiding.lag nodes (Z ++ List.range' (s.n' + 1) (s.d' - Z.length)) j
abbrev Sim := Coin.Prog Ask Ask.Reply
/-- Asks the ideal `n` times for the step values of key `κ` and attempt number `i`, and lists the replies in order. -/
def steps (κ i : ℕ) : ℕ → Sim (List (List Fq))
  | 0 => pure []
  | n + 1 => do let v : List Fq ← Coin.call (Ask.step κ i); (v :: ·) <$> steps κ i n
/-- The calls to the ideal before an honest point of the step `st` leaves the process `x`, on what `pub` names. The calls
depend on the step:
- For `w r`, the simulator makes a message call once per attempt, within the bound `N`. It then asks three steps and
appends the values of mu.
- For `coms`, it makes one commitment call per kept position and chunk, within the bound `NC`.
- For `rho`, it asks ω and t once per key, within the bound `NG`.

A kept position's true share is its own share plus `lagOut` times the ideal's value less the simulator's. -/
def Setup.before (x : Proc ℕ (V L)) (s : Sd L) (pub : Pub ℕ (V L)) : Step → Sim (Rec L)
  | .w r => let i := attemptNo s r; let msg := p.enc (pub.msg.getD 0)
    if m.fin i = [] ∧ m.sent < p.N then do
      let e : List Fq ← Coin.call (Ask.message (origin s) i msg)
      let v := e :: (← steps (origin s) i 3) ++ [List.ofFn (muVals (p.mu H (p.keyAt u s) (pub.msg.getD 0)))]
      pure { m with fin := Function.update m.fin i v, sent := m.sent + 1 }
    else pure m
  | .coms => let c := p.own u τ τ' υ π (p.circuit u H); let y := mine c x s; let η := c.shapeOn .none s pub
    (p.kept s pub).foldlM (init := m) fun m (j, k) => if m.com s (j, k) = none ∧ m.made < p.NC then do
      let l := p.lagOut s pub j
      let w : Vec 6 Fq ← Coin.call (Ask.commit (origin s) k l fun i =>
        p.sc (nth ((c.newChunk s η pub.vals y k j).1 - l • c.newVal s η pub.vals y k) i))
      pure { m with com := Function.update m.com s (Function.update (m.com s) (j, k) w), made := m.made + 1 } else pure m
  | .rho => if origin s ∉ m.keys ∧ m.keys.length < p.NG then do
      let ω : Omega ← Coin.call (Ask.omega (origin s)); let t : Vec 6 Fq ← Coin.call (Ask.tee (origin s))
      pure { m with ω := Function.update m.ω (origin s) ω, t := Function.update m.t (origin s) t, keys := origin s :: m.keys }
    else pure m
  | _ => pure m
/-- The calls to the ideal that come before an action that the game accepts. At a join of a signing session, 64 attempts
run prepare to its end, with 28 step values each. Before a show of points or a send to the kings, the simulator makes
the calls of `before` for the process's gate. Under `Ok` a session makes no more attempts, since rule J3 bounds their
number. -/
def Setup.ahead (a : Act ℕ (V L)) : Sim (Rec L) := if (p.move τ (p.open ς) (p.play u H τ τ' υ π m) a m.σ).isNone then pure m else match a with
  | .loc _ (.join s) => (List.range (if s.hd.kind = .sign then 64 else 0)).foldlM (init := m) fun m r =>
      if m.pre (attemptNo s r) = [] then do
        pure { m with pre := Function.update m.pre (attemptNo s r) (← steps (origin s) (attemptNo s r) 28) } else pure m
  | .loc pid (.arith (.showPts s st)) | .loc pid (.arith (.toKings s st)) => ((m.σ.running pid).bind fun x =>
      ((p.own u τ τ' υ π (p.circuit u H)).gate .none x s st 1).map fun pub => p.before u H τ τ' υ π m x s pub st).getD (pure m)
  | _ => pure m
/-- The simulator's answer to a call. It answers each kind of call as follows:
- It passes a FIPS hash call to the ideal.
- It answers a guess with false.
- It answers a hash call from its tables.
- For an act, it first makes the calls of `ahead`, then moves the game and returns the hidden state.
- It answers a product from `υ`.
- It answers a salt call with none.

It reads no offset, since no run of the game bares one, and it reads no bytes between honest positions. -/
def Setup.answer : (x : Call₂ (V L)) → Rec L → Sim (x.Reply × Rec L)
  | .old (.fips x), m => (·, m) <$> Coin.call (Ask.hash x)
  | .old (.guess ..), m => pure (false, m)
  | .old (.hash x), m => pure ((p.reply H τ υ 0 (fun _ _ => none) (.old (.hash x)) m.σ).1, m)
  | .old (.act a), m => do
    let m ← p.ahead u H τ τ' υ ς π m a
    let σ' := p.move τ (p.open ς) (p.play u H τ τ' υ π m) a m.σ
    pure (σ'.map fun σ' => (p.hide σ', []), { m with σ := σ'.getD m.σ })
  | .mul x, m => pure (υ x, m)
  | .salt .., m => pure (none, m)
variable [Fintype L] (Ex : Rho → Arith.Mat) (S : Inputs L) (𝒜 : Adv L)
/-- The simulator, as a program that calls the ideal for many keys. It draws the tables `τ`, `τ'`, `υ`, `ς` and `π`
uniformly. It then serves the adversary with `answer`, from an empty record. -/
def Setup.sim : User := fun u => do
  let τ := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))); let τ' := inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L)))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L))); let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256)))
  let π := table S.2 (← Coin.unif (S.2 → V L))
  Prod.fst <$> (𝒜 u).serve (p.answer u H τ τ' υ ς π) ⟨.init, fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0, 0, []⟩
/-- This is the probability of the events LUCK, TAKE and MULT at the largest error in use, `p.eps / q^16`, written as `91
(q + a) p.eps / q^16`. It adds `unbound`, which bounds the event BIND. A separate proof shows that `unbound` is at
most 2^-138. -/
def Setup.luck (q a : ℕ) : ℝ := (91 * (q + a) * p.eps : ℕ) / Common.q ^ 16 + unbound
/-- This is what the engine and the outputs cost, for q calls and a actions. It sums `luck`, the term `q / 2^256` for KEY
with SALT, and the hiding term `hides` at each of the `p.NC` commitments. -/
def Setup.cost (test : Test) (q a : ℕ) : ℝ :=
  p.luck q a + q / 2 ^ 256 + ∑ j ∈ Finset.range p.NC, hides H (toHide Ex (p.sim H S 𝒜) test j)
/-- `B` and `w` lie in the ranges of bytes A2, and `L` holds the fields of both degrees (of dimensions 12 and 16). Few and
the form of each committee are tests of approval in the protocol game. -/
def Setup.Ok : Prop := 1 ≤ p.B ∧ p.B ≤ 32 ∧ 1 ≤ p.w ∧ p.w ≤ 4 ∧ (p.X 12).dim = 12 ∧ (p.X 16).dim = 16
/-- For every `u`, the adversary makes at most `q` calls that are not acts and at most `a` calls that are acts. -/
def Bounded (q a : ℕ) : Prop :=
  ∀ u, (𝒜 u).Calls (fun x => !(x matches .old (.act _))) q ∧ (𝒜 u).Calls (· matches .old (.act _)) a
/-- This sums, over the `p.NG` places at which a key may open, the probability of a forgery in the game of the single
signer under that key. At place i, the adversary of that game is the simulator `routed` at i. -/
def Setup.bound : ℝ := ∑ i ∈ Finset.range p.NG, PrH H (keyed wins Ex (routed Ex (p.sim H S 𝒜) i))
variable (L)
/-- Outside luck, the last state meets the premises of the protocol's claims, those on outputs among them, so these claims, (N) among them, hold there. For
large input sets, the probability that the state fails `Good`, `BitsOk`, `Reachable` or `NoLuck` is at
most `luck q a`. This is weaker than Theorem 3 of proofs/gyre-async.md, which needs neither luck nor BIND. -/
def Holds : Prop := ∀ (p : Setup L) H Ex (𝒜 : Adv L) (q a : ℕ), p.Ok → Bounded 𝒜 q a → ∀ᶠ S in Filter.atTop,
  Coin.Pr (p.run H Ex S 𝒜 fun _ c σ _ => pure (decide ¬ (c.Good ∧ c.BitsOk ∧ c.Reachable .none σ ∧ c.NoLuck σ))) ≤ p.luck q a
/-- This is the simulator theorem. Fix a test D of the adversary's output and a place i. The probability that D accepts in
the real game, minus `cost`, is at most the probability that D accepts in the game of the single signer. In that game,
the adversary is the simulator `routed` at i. -/
def Simulates : Prop := ∀ (p : Setup L) H Ex (𝒜 : Adv L) (q a i : ℕ) (D : Forgery → Bool), p.Ok → Bounded 𝒜 q a →
  ∀ᶠ S in Filter.atTop,
    Coin.Pr (p.real H Ex S 𝒜 fun _ _ f => pure (D f)) - p.cost H Ex S 𝒜 (fun _ _ f => pure (D f)) q a ≤
           PrH H (keyed (fun _ _ _ r => pure (D r.1)) Ex (routed Ex (p.sim H S 𝒜) i))
/-- Theorem (U): for all H and Ex, the probability of a forgery under any key, minus `cost`, is at most `bound`. The
adversary may depend on H and Ex. The ideal terms are added separately: identity signatures, lives, collisions, late
preimages, links, storage seeds and the hedge. With q = 46 q_H, `luck` is 4,186 q_H eps plus 91 a eps. -/
def Unforgeable : Prop := ∀ (p : Setup L) H Ex (𝒜 : Adv L) (q a : ℕ), p.Ok → Bounded 𝒜 q a → ∀ᶠ S in Filter.atTop,
    Coin.Pr (p.real H Ex S 𝒜 forged) - p.cost H Ex S 𝒜 forged q a ≤ p.bound H Ex S 𝒜
/-- This bounds the calls of the simulator `routed` at place i in the game of the single signer. It makes at most q + 8N +
3584a hash calls, N message calls and 1792a + 3N step calls. The hash count holds q and 2 for each message and step of
a key that stays inside. Honest acts compute H beside these, as in the game. -/
def Counts : Prop := ∀ (p : Setup L) H Ex (𝒜 : Adv L) (q a i : ℕ) S rho A t ws, Bounded 𝒜 q a →
  let ℬ := routed Ex (p.sim H S 𝒜) i
  (ℬ rho A t ws).Calls (· matches .hash _) (q + 8 * p.N + 3584 * a) ∧ (ℬ rho A t ws).Calls (· matches .message ..) p.N ∧
    (ℬ rho A t ws).Calls (· matches .step _) (1792 * a + 3 * p.N)
/-- The probability of a forgery, the cost and the bound each take one fixed value on all input sets that are large
enough. -/
def Settles : Prop := ∀ (p : Setup L) H Ex (𝒜 : Adv L) (q a : ℕ), ∃ x y z, ∀ᶠ S in Filter.atTop,
  Coin.Pr (p.real H Ex S 𝒜 forged) = x ∧ p.cost H Ex S 𝒜 forged q a = y ∧ p.bound H Ex S 𝒜 = z
/-- Each step of the game and of the simulator reads its tables at finitely many inputs. Tables that agree on that finite
set give the same `move` of the game, the same `move` of `play` and the same `ahead`. The proof of `Settles` covers
the end of a run. -/
def Local : Prop := ∀ (p : Setup L) u τ τ' υ ς π H (m : Rec L) a σ, ∃ S : Inputs L, ∀ τ₁ τ₁' υ₁ ς₁ π₁,
  (∀ x ∈ S.1.1, τ₁ x = τ x ∧ τ₁' x = τ' x) → (∀ x ∈ S.1.2.1, υ₁ x = υ x) → (∀ x ∈ S.1.2.2, ς₁ x = ς x) →
  (∀ x ∈ S.2, π₁ x = π x) →
    p.move τ₁ ς₁ ((p.game u H τ₁ υ₁ π₁).step .none) a σ = p.move τ ς ((p.game u H τ υ π).step .none) a σ ∧
      p.move τ₁ ς₁ (p.play u H τ₁ τ₁' υ₁ π₁ m) a σ = p.move τ ς (p.play u H τ τ' υ π m) a σ ∧
      p.ahead u H τ₁ τ₁' υ₁ ς₁ π₁ m a = p.ahead u H τ τ' υ ς π m a
/-- This is a witness. Beside a corrupt position, the game's actions lead from no output through key generation, a
resharing that opens t and a second resharing to a signature. The signature comes from a signing session under that
key. The run has no fallback, no other committee and no revealed honest position. -/
def Reaches : Prop := ∃ (p : Setup (GaloisField q 48)) (u τ υ ς π H : _) (acts : List _) (σ : State ℕ _), p.Ok ∧
  inField sidOf τ = τ ∧ inField (·.s) υ = υ ∧ (∀ x, ς x < 2 ^ 256) ∧
  acts.foldlM (fun σ a => p.move τ ς ((p.game u H τ υ π).step .none) a σ) .init = some σ ∧
  ∃ s j m z, σ.Had (.held (.msg s j m)) ∧ σ.Had (.result s j z) ∧ s.src.length = 3 ∧ s.committee.ps.any p.cor ∧
    ∃ y ∈ p.keysIn u (p.game u H τ υ π) σ, p.enc m ∈ y.2 ∧ (p.keyAt u s).rho = y.1.rho ∧ (p.keyAt u s).t = y.1.t
end Gyre.Async.Game
