import Seed.Statement.Session
import Seed.Statement.PhaseKeys
/-! # An epoch from end to end: the session, the keys phase on its tails, and a sealed message

The game joins Seed.Statement.Session, Seed.Statement.Phase with the maps of Varve keys, and Seed.Statement.Timelock.
Step 9 opens any list that the premise Keyish admits, the specification's among them (Seed.Statement.KeyLayout).
The adversary plays the session, with its tests of seeds. Once a run has its record, it starts the keys phase for that
run and names a keyed view, whose row then counts as a tested tail, so the rule Safe keeps it closed. The phase starts
only if each listed party that is corrupt by then is exposed for tails, so these number at most f, and no process of the
run's attempt at a listed point has made its second erasure. The tails of the other keyed views count as shown. Parties
take part in the phase with the tail points that their processes keep at the start. A party can be taken over in the
phase once it is corrupt in the session, and it is exposed there only if it is exposed for tails. From the start on, the
second erasure of a process of the run's attempt counts only once its party is wiped in the phase, since the protocol
erases the phase's key after the tails. When the phase goes on, the adversary may ask for a challenge and for verdicts
under the named view's true key. The premise on X says that at most f parties are left out of the batch or exposed at
that time. If it fails, no key is served and the phase takes erasures alone, so logs that run late beyond this are not
covered. A root of keys that becomes final while at most f parties are corrupt or left out is the root of the list that
the true values give, up to Split. This list holds the true keys in the layouts of Seed.Statement.KeyLayout. The game
allows up to T - 1 corrupt parties, and the claim says nothing on roots that become final beside more than f. Opening,
the claim of Seed.Statement.Session on revealed rows, is not claimed here, and no theorem joins this file to
Seed.Statement.SessionSigned. True values are interpolated from the points that parties hold, so the reduction makes no
choice on them. It reads the frames' fixed values as advice, which Seed.Statement.LazyEpoch does not count. It also runs
the frames' maps at no counted cost: the maps that give the list, the simulator's solver and cover, checks, orders,
places of extraction, the session's layout, decoders, the root, the expansion of the matrix and the schemes. So the
bound for the message has content only where these are cheap. Seed.Statement.KeyLayout writes out the list, a solver and
a cover.

Tested seeds are covered beside one phase and with the named view kept closed. From the start on, the rule for tails
also refuses to corrupt an (f + 1)-th party between its two erasures, which Seed.Statement.Session alone allows.

What is ideal is as in the three files: signatures, digests, hidden secrets and failures of decapsulation in session
and phase. One run, one phase, one view named at its start, one message. The phase's oracles are offered from its
start on. The reduction draws random oracles' tables whole, and Seed.Statement.LazyEpoch shows that its answers read few
of their cells. Adversaries are classical. -/
noncomputable section
namespace Seed.Epoch
open Classical Finset Common Seed.Keys Seed.Phase
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P}

/-- The session's frame, the phase's fixed part, the rows of the keyed views R, the slots of their squares and ML-KEM. -/
structure Frame (p : Setup Zp S U V P) (Pr : Type) (A : Session.Kinds) (K G Col : Type) (k : ℕ) (A' : Kinds)
    (K' G' Col' I Root R : Type) (k' f : ℕ) (C : Type) where
  seed : Session.Frame p Pr A K G Col k
  keys : Core Zp A' K' G' Col' I (KeyV R) (R × Fin 44) (R × Fin 205) Root k' f
  row : R → V
  slots : SquareSlots R Col' f
  kem : Timelock.Kem C

variable (w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C)
namespace Frame
abbrev Left (R : Type) := Finset Zp × (Zp → R × Fin 205 → Zp) × Finset Zp
abbrev game (θ : Left R) : KeyGame A' K' G' Col' I Root R k' f := ⟨w.keys, θ.1, θ.2.1, θ.2.2⟩
variable (Lb) in
inductive Call
  | seed (x : w.seed.Call) | start (r : w.seed.τ.Run) (u : R) | keys (x : w.keys.Call) | seal (x : Timelock.Call Lb C)
variable {w} (Y) in
abbrev Call.Reply : w.Call Lb → Type
  | .seed x => Option (x.Reply Y) | .start .. => Bool | .keys x => Option x.Reply | .seal x => x.Reply
variable (Lb) in
/-- The session's state, the named run and view with what the session left, the phase's state and the challenge held. -/
structure State where
  seed : w.seed.State := {}
  named : Option (w.seed.τ.Run × R × Left R) := none
  keys : w.keys.State := {}
  held : Timelock.Held Lb := none

variable {w} [Fintype Pr] [Fintype R] [Fintype Col'] (z : w.seed.Draws Y) (s : w.seed.State) (r : w.seed.τ.Run)
def tails (y : (v : V) → p.Tail v) (q : R × Fin 205) : Zp := Setup.tail205 p (y (w.row q.1)) q.2
/-- The true points of the keyed views' tails. -/
def trueTails (x : Zp) : R × Fin 205 → Zp :=
  ((s.record r).map fun D => w.tails fun v => (Session.Frame.column s r D 0 x v).1.2).getD 0
/-- The tail points that the process keeps which the run lists at j. -/
def kept (j : Zp) : Option ((v : V) → p.Tail v) :=
  ((r.2 j).bind (·.2.getLeft?)).bind fun π => if w.seed.attempt π = r.1 ∧ w.seed.point π = j ∧ (s.mem π).joins = r.2
    then Session.carry w.seed.plan (w.seed.env z π) (s.mem π) else none
/-- What the session leaves. Honest parties read the points that they keep, and no step reads the others. -/
def left : Left R := (p.committee r.1 \ Session.dom (p := p) r.1 r.2,
  fun j => ((kept z s r j).map w.tails).getD (trueTails s r j), {j ∈ p.committee r.1 | (kept z s r j).isSome})

variable (σ : w.State Lb)
/-- The calls to the session that the game refuses: tests of tails and, once the phase has started, the second erasure
of a process of the run's attempt whose party the phase has not wiped. -/
def Barred (x : w.seed.Call) : Prop := (x matches .testTail ..) ∨ ∃ π, x = .erase π true ∧
  ∃ n ∈ σ.named, w.seed.attempt π = n.1.1 ∧ w.seed.point π ∉ σ.keys.wiped
def onSeed (real : Bool) (x : w.seed.Call) : Option (x.Reply Y) × w.State Lb :=
  if Barred σ x then (none, σ) else
    let s := Session.Frame.step z σ.seed Session.Frame.Safe x
    (some (Session.Frame.reply z σ.seed real s x), { σ with seed := s })
/-- Each listed party that is corrupt is exposed for tails, and no process at a listed point has made its second
erasure. A corrupt party may list a phase key of its own, which a join of the session does not show, so it must count as
exposed in the phase; and the second erasure also takes the phase key. -/
def Owned (b : w.seed.Book) (r : w.seed.τ.Run) : Prop :=
  (∀ j ∈ Session.dom (p := p) r.1 r.2, p.party r.1 j ∈ b.corrupt → j ∈ w.seed.exposedIn b.exposedTail r) ∧
  ∀ π ∈ b.cleared, w.seed.attempt π = r.1 → w.seed.point π ∉ Session.dom (p := p) r.1 r.2
def start (u : R) : Bool × w.State Lb :=
  let s := Session.Frame.step z σ.seed Session.Frame.Safe (.testTail r (w.row u))
  if σ.named = none ∧ p.committee r.1 = w.keys.base.committee ∧ p.f r.1 = f ∧ σ.seed.record r ≠ none ∧
    (r, w.row u) ∈ s.book.tailTests ∧ Owned σ.seed.book r then (true, { σ with
      seed := (univ.erase u).toList.foldr (fun u s => Session.Frame.step z s Session.Frame.Safe (.tail r (w.row u))) s
      named := some (r, u, left z σ.seed r), keys := (w.game (left z σ.seed r)).init })
  else (false, σ)
/-- The calls that the phase takes. -/
def Taken (θ : Left R) : w.keys.Call → Prop
  | .secret => False
  | .erase _ => True
  | .corrupt j => p.party r.1 j ∈ σ.seed.book.corrupt ∧
      (j ∈ σ.keys.wiped ∪ θ.1 ∨ j ∈ w.seed.exposedIn σ.seed.book.exposedTail r) ∧ σ.keys.secret ≠ some none
  | _ => σ.keys.secret ≠ some none
/-- The named view's values, once the phase has gone on. -/
def values : Option Setup.Vals := σ.named.bind fun n => σ.keys.secret.join.map (valsOf · n.2.1)

variable (w Y Lb) in
/-- The draws of session and phase, and the sender's message, the bit and the tables. -/
abbrev Draws := w.seed.Draws Y × w.keys.Draws × Timelock.Word × Bool × Timelock.Tables Lb C
/-- The game, with the phase itself (real) or its simulator, and with tests answered by true seeds or fresh ones. -/
def host (real seeds : Bool) (d : w.Draws Y Lb) : (x : w.Call Lb) → w.State Lb → x.Reply Y × w.State Lb
  | .seed x, σ => onSeed d.1 σ seeds x
  | .start r u, σ => start d.1 r σ u
  | .keys x, σ => match σ.named with
    | some (r, _, θ) => if Taken r σ θ x then (some (Game.reply (w := w.game θ) d.2.1 σ.keys real x),
        { σ with keys := Game.step (w := w.game θ) d.2.1 σ.keys real x }) else (none, σ)
    | none => (none, σ)
  | .seal .start, σ => ((0, none), σ)
  | .seal x, σ =>
    let a := (values σ).getD 0; let ek := (((secret a.1).map (w.kem.keyOf (rho a.2))).map (·.1)).getD 0
    (Timelock.answer w.kem a.1 a.2 ek.2 (w.kem.encaps ek d.2.2.1) d.2.2.2.1 d.2.2.2.2 σ.held x,
      { σ with held := if (secret a.1).isSome then x.step σ.held else σ.held })

/-- A root of keys became final while at most f parties were corrupt or left out, and it is not that of the list that
the true values and tails give. -/
def FalseKeys : Prop := ∃ n ∈ σ.named, Game.FalseRoot (w := w.game n.2.2) σ.keys

/-! ## The reduction to one key's game -/
/-- The state on which a round runs. When the phase goes on with true squares, the simulator gets the digits ω for the
view u and the list of values whose entry at u is the vector t with the offset o. Its own target gives the rest. -/
def plant (θ : Left R) (e : w.keys.Draws) (τ : w.keys.State) (u : R) (ω : Fin 44 → Zp) (t : Keys.Vec)
    (o : Fin 205 → Zp) (j : Zp) (x : Inbox Zp w.keys.τ) : w.keys.State :=
  match Game.out (w := w.game θ) e τ j x with
  | some (m, _) => if m.went ∧ τ.secret = none ∧ #(m.out ∪ τ.exposed) ≤ f ∧
      m.squares.getD 0 = (w.game θ).squaresOf (Game.family (w := w.game θ) τ m 0) then
      let a := Game.target (w := w.game θ) e (Game.family (w := w.game θ) τ m 0); let y := m.squares.getD 0
      let ω' (l : R × Fin 44) := if l.1 = u then ω l.2 else a (l.1, .inr l.2)
      { Game.moveTo (w := w.game θ) τ m ω' (w.keys.base.lin y ω' (aimAt w.slots y (a, θ.2.1 0) u (t, o))) with
        secret := some (some a) }
    else Game.before (w := w.game θ) e τ false j x
  | none => τ

/-- The simulator has moved on true squares, and the named view has a key. -/
def Served : Prop := σ.keys.shift.m.squares.getD 0 = (w.game (∅, 0, ∅)).squaresOf (σ.keys.shift.own 0) ∧
  (secret ((values σ).getD 0).1).isSome

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y]
  [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
instance : Finite (w.Draws Y Lb) :=
  have : Finite (Timelock.Tables Lb C) := inferInstance
  inferInstance
instance : Fintype (w.Draws Y Lb) := .ofFinite _
abbrev Adversary (w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) (Y Lb : Type) :=
  Prog (w.Call Lb) (Call.Reply Y) Bool
/-- The chance of an event on the output and the sender's bit. -/
def play (real seeds : Bool) (𝒜 : w.Adversary Y Lb) (E : Bool → Bool → Prop) : ℝ :=
  chance (host real seeds) {} 𝒜 fun b d _ => E b d.2.2.2.1

/-- The adversary of one key's game that plays the epoch for 𝒜: its own session with fresh seeds, the phase's simulator
with the game's key and a uniform offset planted at the named view, and the game's own hashes, challenge and verdicts.
If the game has no key, it answers with a coin. -/
def toKey (𝒜 : w.Adversary Y Lb) : Prog (Timelock.Call Lb C) Timelock.Call.Reply Bool := do
  let e ← sample (unif (w.seed.Draws Y × w.keys.Draws × (Fin 205 → Zp) × Bool))
  let first : (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec) ←
    call (Q := Timelock.Call Lb C) (R := Timelock.Call.Reply) .start
  match first.2 with
  | none => pure e.2.2.2
  | some (ω, t) => Prod.fst <$> 𝒜.serve (fun x (σ : w.State Lb) => match x with
    | .seed x => pure (onSeed e.1 σ false x)
    | .start r u => pure (start e.1 r σ u)
    | .keys x => pure (match σ.named with
      | some (r, u, θ) => if Taken r σ θ x then
          let θ : Left R :=
            (θ.1, fun x q => if x = 0 ∧ q.1 = u then e.2.2.1 q.2 else trueTails σ.seed r x q, θ.2.2)
          match x with
          | .round j y => let τ := plant θ e.2.1 σ.keys u ω t e.2.2.1 j y
            (some ((Game.out (w := w.game θ) e.2.1 τ j y).map (·.2)),
              { σ with keys := Game.record (w := w.game θ) e.2.1 τ j y })
          | x => (some (Game.reply (w := w.game θ) e.2.1 σ.keys false x),
              { σ with keys := Game.step (w := w.game θ) e.2.1 σ.keys false x })
        else (none, σ)
      | none => (none, σ))
    | .seal x => (·, σ) <$> match x with
      | .start => pure (0, none)
      | .challenge l M₀ M₁ => if Served σ then call (Timelock.Call.challenge l M₀ M₁) else pure none
      | .verdict l b => if Served σ then call (Timelock.Call.verdict l b) else pure none
      | x => call x) {}

variable (w) in
/-- Marks the calls to the session, the phase or the seal that o marks. -/
def on (o₁ : w.seed.Call → Bool) (o₂ : w.keys.Call → Bool) (o₃ : Timelock.Call Lb C → Bool) : w.Call Lb → Bool
  | .seed x => o₁ x | .keys x => o₂ x | .seal x => o₃ x | _ => false
variable (w Y Lb)
structure Ok (N B B' : ℕ) (ε η η' : ℝ) : Prop where
  seed : w.seed.Ok N B ε η
  keys : ∀ θ, Low f θ.2.1 → (w.game θ).Ok N B' η'
  maps : Keyish w.slots w.kem w.keys
  limit : w.keys.limit = f
  row : w.row.Injective ∧ ∀ u, 205 ≤ p.t (w.row u)
/-- Secrecy of the message and of tested seeds from end to end, and true final roots. n, l and m bound the session's
calls of H(pad; ·), H(weigh; ·) and H(seed; ·), l' and n' the phase's calls of H(weigh; ·) and its rounds, v the
verdicts, and h the hashes of sealing with the verdicts. The terms for one key grow by the inverse of the chance that
ideal values give a key. -/
def Claim : Prop := ∀ N B B' ε η η', w.Ok N B B' ε η η' → ∀ (𝒜 : w.Adversary Y Lb) (n l m l' n' h v : ℕ),
  𝒜.Calls (w.on (· matches .hashPad ..) (fun _ => false) fun _ => false) n →
  𝒜.Calls (w.on (· matches .hashWeigh ..) (fun _ => false) fun _ => false) l →
  𝒜.Calls (w.on (· matches .hashSeed ..) (fun _ => false) fun _ => false) m →
  𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l' →
  𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n' →
  𝒜.Calls (w.on (fun _ => false) (fun _ => false) (· matches .tag _ | .mask _ | .reject _ | .verdict ..)) h →
  𝒜.Calls (w.on (fun _ => false) (fun _ => false) (· matches .verdict ..)) v →
    let ℬ := toKey 𝒜
    |play true true 𝒜 (· = ·) - 1 / 2| ≤ 3 * Session.Frame.split (Pr := Pr) N B η l + 2 * Game.split N B' η' l' n' +
      n / Fintype.card K + m / Fintype.card Zp ^ p.a + (1 / 2 ^ 261 +
        |Timelock.cca w.kem (Timelock.toCca w.kem ℬ) true - Timelock.cca w.kem (Timelock.toCca w.kem ℬ) false| +
        |Timelock.cca w.kem (Timelock.toFind w.kem ℬ) true - Timelock.cca w.kem (Timelock.toFind w.kem ℬ) false| +
        Timelock.advG w.kem ℬ + Timelock.advPrf w.kem ℬ + Timelock.fails w.kem + Timelock.failsStock w.kem +
        2 * (v + h) / 2 ^ 256) / (1 - 0.9 / 2 ^ 83) ∧
    |play true true 𝒜 (fun b _ => b) - play true false 𝒜 fun b _ => b| ≤
      2 * (3 * Session.Frame.split (Pr := Pr) N B η l + Game.split N B' η' l' n' + n / Fintype.card K +
        m / Fintype.card Zp ^ p.a) ∧
    chance (host true true) {} 𝒜 (fun _ _ σ => FalseKeys σ) ≤
      Session.Frame.split (Pr := Pr) N B η l + Game.split N B' η' l' n'
end Frame
end Seed.Epoch
