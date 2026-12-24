import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.CompiledSpec
import Ml87.Glaze.Centred.Game.Statement.EngineWire
import Ml87.Glaze.Groups.Statement.Engine
-- A copy of `Ml87.Glaze.Joined.Statement.EngineWire` for keys on small groups.
/-! # The joined form with the engine on real messages

The session of `Statement/Engine`, where the engine's rounds travel on the real messages of `MoulinUnaided/Statement/EngineWire`: running digests, tags under a PRF, hash commitments and tosses from a random
oracle `G`. This is the part of lemma A6 on digests, tags and tosses. A pool reads the constant matrices, one for each party, as in `Centred/Game/Statement/EngineWire`. A member answers List, Toss and
Link itself, through the same channel code, and the network fetches the message that follows Check, which opens toss 2.

*Ideal:* nonces, coins, the reference string with the escrow matrices, the keys of honest pairs, and names of pools. The specification expands the matrices under a hash of the public key, hashes the channel
keys from pair keys and hashes the name from task and nonces. These steps of lemma A6 are in no claim here. A member passes if the first honest member passed the last echo on the member's view, so no
other member tests the last tags.
*Differences:* a pair has a key for each order of a pool, where the specification has one key, and `G` is apart from Glaze's oracles. *Named by the adversary:* the pad of the key step.
*Left out:* the pads of openings.
*The alarm.* With a forged tag or a collision a session may pass while an honest member has not ended on its digest. The reduction sees this on its public record and counts it as a win of the adversary,
and `cost` pays for it.
*Terms*, for `r` runs, `m` messages to honest parties and `q` calls of `G`. The engine's terms count 256 names of matrices in place of the parties: `8192 + 262 r` advantages, which is `2^68.5` to `2^70.7` for full
pools at `Qa = 2⁷²`. Tags cost `256 m` guesses and tosses `6 (q + 520 m)²/2⁵¹²`. The term for the PRF is one advantage under all keys, up to one for each run and peer (`2^63.4` to `2^67.2` keys at these
counts, where Lemma F of proofs/glaze.md has one channel key for each honest pair), and one advantage is for collisions. It reads whole replies of the model, so it is 1 for a digest that skips unused fields and a network that fills them. One call of `G` makes each solver draw
a whole toss, of about `2³³` entries, or 128 matrices. The layers above this
session count a call of `G` as a move that calls no oracle, so there it counts as a message too. The length of tags is free, and `Small` is for 256 bits. Work is not counted. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Task Crs World Outputs Face Digest honest)
open MoulinUnaided.Engine (Rest Consistent)
open MoulinUnaided.EngineWire (Suite Message KeyName Parties Named naming compiling wire Bounded)
open Glaze.Game.OnWire (limits desk)
section
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} (Φ : Suite (setup Γ C))

/-! ## The session -/
/-- The moves on real messages that serve here. -/
inductive Act
  | start (j : Party Γ.ρ) (t : Task (setup Γ C)) | begin (c : ℕ) (nonces : Party Γ.ρ → ℕ ⊕ ℕ)
  | reply (c : ℕ) (x : Moulin.Engine.Common (setup Γ C)) (held : Fin 192 → Cell → Fp) (tags : Party Γ.ρ → Φ.Tag) | pass (c : ℕ) (tags : Party Γ.ρ → Φ.Tag)
  | G (x : MoulinUnaided.EngineWire.Tosses.Hash Φ.plan) | key (n : KeyName (setup Γ C)) (i j : Party Γ.ρ) (k : Φ.K)
variable {Φ}
abbrev Act.Reply : Act Φ → Type | start .. => Bool | begin .. | reply .. => Option (Message Φ) | pass .. => Option Unit | G x => x.Ans | key .. => Unit
abbrev Wired (F : Face (setup Γ C)) (Φ : Suite (setup Γ C)) := Prog (MoulinUnaided.EngineWire.Move F Φ) MoulinUnaided.EngineWire.Move.Reply
/-- The move in the game with the face `F`. -/
def Act.on {F : Face (setup Γ C)} (v : F.W) : (x : Act Φ) → Wired F Φ x.Reply :=
  let move (x : MoulinUnaided.EngineWire.Move F Φ) : Wired F Φ x.Reply := call x
  fun | start j t => move (.start j t) | begin c ns => move (.begin c ns) | reply c x held tags => move (.reply c x held 0 tags)
      | pass c tags => (·.map fun _ => ()) <$> move (.pass c v tags) | G x => move (.G x) | key n i j k => move (.key n i j k)
variable (Φ) in
/-- The calls of the network: the reference string, a start, another move, a seat for run `c` under a name, and the message that a member's run sent after Check. -/
inductive Net
  | crs | start (j : Party Γ.ρ) (S : Finset (Party Γ.ρ)) (n : ℕ) | act (x : Act Φ) | seat (id : Sid) (c : ℕ) | fetch (c : ℕ)
abbrev Net.Reply : Net Φ → Type | crs => Option (Crs (setup Γ C)) | start .. | seat .. => Bool | act x => Option x.Reply | fetch _ => Option (Message Φ)
variable (Φ) in
/-- The public record: the desk, the party and the digest of each run as far as it answered, the nonces, and the messages after Check. -/
structure Record extends Desk Γ C where
  (runs : List (Party Γ.ρ × Digest (setup Γ C)) := []) (nonces : ℕ → Party Γ.ρ → ℕ ⊕ ℕ := fun _ _ => .inr 0) (outbox : ℕ → Option (Message Φ) := fun _ => none)
/-- The record after run `c` answered the reply `x`. -/
def Record.took (z : Record Φ) (c : ℕ) (x : Moulin.Engine.Common (setup Γ C)) : Record Φ :=
  { z with runs := z.runs.modify c fun a => (a.1, a.2.1, { x with nonces := if a.2.2 = [] then z.nonces c else x.nonces, handle := 0 } :: a.2.2) }
/-- Each honest member has ended a run on the digest `d`, seven replies after List was sent. -/
def Record.Ended (z : Record Φ) (d : Digest (setup Γ C)) : Prop := past d = 7 ∧ ∀ j ∈ d.1.old \ C, (j, d) ∈ z.runs
/-- What a call announces: a new seat, or the alarm. -/
abbrev Notice (Γ : Setting) (C : Finset (Party Γ.ρ)) := Option (Seat Γ C)
abbrev Carried (Φ : Suite (setup Γ C)) := Prog (Act Φ ⊕ Notice Γ C) (Two Act.Reply fun _ => Unit)
/-- How a call of the network reaches the channel code. A reply at List, Toss or Link is refused. -/
def Net.carry (s : Crs (setup Γ C)) : (x : Net Φ) → Record Φ → Carried Φ (x.Reply × Record Φ) :=
  let act (x : Act Φ) : Carried Φ x.Reply := call (R := Two Act.Reply fun _ => Unit) (.inl x)
  let tell (x : Notice Γ C) : Carried Φ Unit := call (R := Two Act.Reply fun _ => Unit) (.inr x)
  fun
  | .crs, z => pure (some s, z)
  | .fetch c, z => pure (z.outbox c, z)
  | .start j S n, z => (fun y => (y, if y then { z with runs := z.runs ++ [(j, ⟨.batch S 0 n 4⟩, [])] } else z)) <$> act (.start j ⟨.batch S 0 n 4⟩)
  | .act (.start ..), z => pure (none, z)
  | .act (.begin c ns), z => (fun y => (some y, if y.isSome then { z with nonces := update z.nonces c ns } else z)) <$> act (.begin c ns)
  | .act (.reply c x held tags), z => z.runs[c]?.elim (pure (none, z)) fun a => if past a.2 ∈ Set.Icc 0 2 then pure (none, z) else
      (fun y => (some y, if y.isSome then { z.took c x with ready := if past a.2 = -1 then insert c z.ready else z.ready } else z)) <$> act (.reply c x held tags)
  | .act (.pass c tags), z => do
    let y ← act (.pass c tags)
    if y.isSome ∧ ¬ ∃ a ∈ z.runs[c]?, z.Ended a.2 then tell none
    pure (some y, z)
  | .act x, z => (some ·, z) <$> act x
  | .seat id c, z => z.runs[c]?.elim (pure (false, z)) fun a => if c ∈ z.ready ∧ z.seat (id, a.1) = none ∧ (∀ t ∈ z.task id, t = a.2.1) ∧ Served a.2.1 then
      (fun _ => (true, { z with ready := z.ready.erase c, task := update z.task id a.2.1, seat := update z.seat (id, a.1) c })) <$> tell (some (id, a.1, c, a.2.1))
    else pure (false, z)
/-- A member answers its own run. The record takes the reply, and keeps the message after Check. -/
def feed (c : ℕ) (x : Run Γ) (z : Record Φ) : Carried Φ (Option (Message Φ) × Record Φ) :=
  let y : Moulin.Engine.Common (setup Γ C) := ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩
  (fun m : Option (Message Φ) => (m, if m.isSome then { z.took c y with outbox := if x matches .vouch .. then update z.outbox c m else z.outbox } else z)) <$>
    call (R := Two Act.Reply fun _ => Unit) (.inl (.reply c y 0 default))
variable (Φ) in
/-- The channel code, the runs with the store of outputs, the named keys, the tosses and the keys of honest pairs. -/
abbrev Played := MoulinUnaided.EngineWire.Desk (setup Γ C) × (Parties (setup Γ C) × List (Outputs (setup Γ C))) × (Named Φ × MoulinUnaided.EngineWire.Tosses.State Φ.plan) ×
  (MoulinUnaided.EngineWire.Handle (setup Γ C) → Option Φ.K)
/-- One move of the real game. -/
def play (r : ℕ) (s : Crs (setup Γ C)) (x : Act Φ) (z : Played Φ) : PMF (x.Reply × Played Φ) :=
  (lawWith (fun
    | .inl y, u => (lawWith (fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter _ e, u => pure (some (), u ++ [e]))
        (ofCoins (MoulinUnaided.EngineWire.parties (F := bare _) (rules r) s y u.1.1)) u.1.2).map fun y => (y.1.1, (y.1.2, y.2), u.2)
    | .inr y, u => (fixed (fun _ => ()) ((MoulinUnaided.EngineWire.primitives y u.2.1).serve
        (fun y => underKeys (O := Empty) (RO := Nothing) Φ.F (.inr (y.1, Φ.hashed y.2))) u.2.2)).map fun y => (y.1.1, u.1, y.1.2, y.2))
    ((x.on (F := bare _) ()).serve (wire limits s.W) z.1) z.2).map fun y => (y.1.1, y.1.2, y.2)
variable (Φ) in
/-- **The engine on real messages as a session**, with at most `r` runs of single parties and the corrupt parties `C`, whose calls it refuses. -/
abbrev wired (r : ℕ) : Session Γ where
  State := Crs (setup Γ C) × Record Φ × Spoken Γ × Played Φ
  Net := Net Φ
  Reply := Net.Reply
  start := (fixed (fun _ => ()) (MoulinUnaided.EngineWire.constants : Closed _)).map fun s => (s, {}, fun _ => none, desk s, (⟨[], [], 0⟩, []), (fun _ _ _ => default, .init _), fun _ => none)
  late := false
  net _ x z := (lawWith (fun | .inl y, u => play r z.1 y u | .inr _, u => pure ((), u)) (x.carry z.1 z.2.1) z.2.2.2).map fun y => (y.1.1, z.1, y.1.2, z.2.2.1, y.2)
  own _ i x z := if i ∈ C then pure (x.refuse, z) else
    let say (id : Sid) (n : ℕ) : PMF (Unit × _) := (do pure (← z.2.1.seat (id, i), ← z.2.2.1 (id, i)) : Option _).elim (pure ((), z)) fun (c, l) =>
      if l.length = n then (lawWith (fun | .inl y, u => play r z.1 y u | .inr _, u => pure ((), u)) (feed c x z.2.1) z.2.2.2).map fun y =>
        ((), z.1, y.1.2, update z.2.2.1 (id, i) (some (l ++ [x])), y.2) else pure ((), z)
    match x with
    | .take id S B => pure ((do pure (← z.2.1.task id, ← z.2.2.2.2.1.1.runs[← z.2.1.seat (id, i)]?) : Option _).elim (none, z) fun (t, a) =>
        if t.old = S ∧ order t = B ∧ z.2.2.1 (id, i) = none then (some (shares a), z.1, z.2.1, update z.2.2.1 (id, i) (some []), z.2.2.2) else (none, z))
    | .seal id _ => say id 0 | .open id .. => say id 1 | .vouch id _ => say id 2
    | .passed id => pure (do
        let l ← z.2.2.1 (id, i); let e ← z.2.2.2.2.1.2.find? fun e => ∃ v, l[2]? = some (.vouch id v) ∧ e.told = code (id, v); pure (quartetAt (e.shares i)), z)

/-! ## The reductions -/
/-- The protocol that follows, with a call that raises the alarm. After it the adversary wins. -/
@[reducible] def alarmed {G : Moulin.Engine.Setup} {α : Type} (K : Rest G α) : Rest G α where
  σ := K.σ × Bool
  Z := K.Z
  Q := K.Q ⊕ Unit
  I := K.I
  W := K.W
  T := K.T
  V := K.V
  R := Two K.R fun _ => Unit
  ν := K.ν
  init := (fun y => (y.1, y.2, false)) <$> K.init
  answer | .inl x, g => (fun y => (y.1, y.2, g.2)) <$> K.answer x g.1 | .inr _, g => pure ((), g.1, true)
  takes t g := K.takes t g.1
  enter v e g := (fun y => (y.1, y.2, g.2)) <$> K.enter v e g.1
  last a g := (· || g.2) <$> K.last a g.1
def alarmedDraw {G : Moulin.Engine.Setup} {α : Type} {K : Rest G α} (D : MoulinUnaided.Engine.Draw K) : MoulinUnaided.Engine.Draw (alarmed K) :=
  fun v a u out g => (fun y => (y.1, y.2, g.2)) <$> D v a u out g.1
variable (Φ) in
abbrev Coupled := Record Φ × (Sid × Party Γ.ρ → ℕ × Option (List Four))
variable (Φ) in
abbrev Both : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ → Type := Two (Two Act.Reply fun _ => Unit) Late.Net.Reply
variable (r : ℕ)
/-- As `OnEngine.couple`, on real messages. -/
def couple (s : Crs (setup Γ C)) : (x : (deferred (wired Φ r)).Net) → Coupled Φ → Prog _ (Both Φ) ((deferred (wired Φ r)).Reply x × Coupled Φ)
  | .inl x, z => (fun y => (y.1, y.2, z.2)) <$> (x.carry s z.1).via fun
    | .inl y => call (R := Both Φ) (.inl (.inl y))
    | .inr none => call (R := Both Φ) (.inl (.inr none))
    | .inr (some y) => do
      (honest y.2.2.2.old).head?.elim (pure ()) fun i₀ => call (R := Both Φ) (.inr (.make y.1 y.2.2.2.old (order y.2.2.2) i₀))
      call (R := Both Φ) (.inr (.admit y.1 {y.2.1})); call (R := Both Φ) (.inl (.inr (some y)))
  | .inr y, z => do
    let seen : Option (Late Γ) ← call (R := Both Φ) (.inr (.look y.1))
    (do pure (← seen, ← z.1.seat y) : Option _).elim (pure (none, z)) fun (p, c) => do
      let l := spoken p y.1 y.2
      let u ← (l.drop (z.2 y).1).foldlM (fun u x => do
        let m ← (feed c x u.2).via fun y => call (R := Both Φ) (.inl y)
        pure (if x matches .open .. then m.1.map (linksIn ·.body.vals p.order.quartets) else u.1, m.2)) ((z.2 y).2, z.1)
      pure (u.1, u.2, update z.2 y (l.length, u.1))
variable {r} {τ : Testing} {n : Numbers}
abbrev above (τ : Testing) (n : Numbers) (Φ : Suite (setup Γ C)) := alarmed (rest C τ n)
/-- The adversary on real messages, in the form of the engine's theorems. -/
def coupled (B : Adversary (scheme₂ Γ τ (deferred (wired Φ r))) (Forgery (types Γ))) : MoulinUnaided.EngineWire.Attacker (above τ n Φ).face Φ (Forgery (types Γ)) := fun x =>
  let base (y : (above τ n Φ).Q) : Wired (above τ n Φ).face Φ (Option ((above τ n Φ).R y)) := call (R := MoulinUnaided.EngineWire.Move.Reply) (MoulinUnaided.EngineWire.Move.base (F := (above τ n Φ).face) (.inl y))
  let move (y : Move (scheme₂ Γ τ (late Γ))) : Wired (above τ n Φ).face Φ y.Reply :=
    (·.getD (match y with | .oracle z => ((rest C τ n).ν z).support_nonempty.some | .step .. | .ideal .. | .corrupt _ => none)) <$> base (.inl y)
  Prod.fst <$> (B x.1).serve (relaying C move (fun y z => (couple r x.2 y z).via fun
    | .inl (.inl y) => y.on () | .inl (.inr none) => (fun _ => ()) <$> base (.inr ()) | .inl (.inr (some _)) => pure ()
    | .inr y => (·.getD y.refuse) <$> move (.ideal none (.inl y))) fun _ y z => (y.refuse, z)) ({}, fun _ => (0, none))
variable (Φ) in
/-- The channel code, the compiler's state, the tosses for dealings, the runs of the simulator and the table of seats. -/
abbrev Watched := (MoulinUnaided.EngineWire.Desk (setup Γ C) × (ℕ → Option ℕ) × MoulinUnaided.EngineWire.Tables Φ) × Moulin.Engine.Tossed (setup Γ C) × OnEngine.Watched Γ C
/-- The channel code, the compiler and the engine's simulator below `couple`, on the string `S` with the trapdoors `π`. -/
def watching (r : ℕ) (S : Crs (naming limits (setup Γ C)).N) (π : Moulin.Engine.Trapdoor (naming limits (setup Γ C)).N) :
    (x : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ) → Watched Φ → Prog (Late.Net Γ) Late.Net.Reply (Both Φ x × Watched Φ) :=
  let ν := naming limits (setup Γ C); let s := ν.str S ⟨.make 0⟩
  fun
  | .inl (.inl x), z => (fun y => (y.1.1.1.1, (y.1.1.1.2, y.1.1.2), y.2, y.1.2, z.2.2.2)) <$>
    ((((x.on (F := boxed _) ()).serve (wire limits s.W) z.1.1).serve (compiling limits S) z.1.2).serve
      (fun y w => ofCoins (MoulinUnaided.Engine.Shared.answer (rules r) (ν.str S) (MoulinUnaided.Engine.Shared.hybrid (rules r) (ν.str S) (ν.keys π) r) y w)) z.2.2.1).serve (fun
      | .base (.final a u out), w => if Consistent layout w a u out then (·, w) <$>
          (decode (Γ := Γ) out.told).elim (pure (some ())) fun y => some <$> call (R := Late.Net.Reply) (.finish y.1 (named a u out)) else pure (none, w)
      | .base (.toss ρ v), w => if w.length < Cap.R then (fun g => (some g, (ρ, v, g) :: w)) <$> sample (Common.unif _) else pure (none, w)
      | .draw exact l, w => (·, w) <$> sample (l.pmf exact) | .enter .., w => pure (none, w)) z.2.1
  | .inl (.inr none), z => pure ((), z)
  | .inl (.inr (some (id, i, c, t))), z => do
    let u := update z.2.2.2 (id, i) (z.2.2.1.runs[c]?.elim 0 fun a => (shares a, truth r s a))
    call (R := Late.Net.Reply) (.name id ((honest t.old).head?.elim 0 (fun i₀ => (u (id, i₀)).2) - ∑ l ∈ t.old \ C, (u (id, l)).1))
    pure ((), z.1, z.2.1, z.2.2.1, u)
  | .inr x, z => (·, z) <$> call x
variable (Φ r) in
/-- The relay from the engine on real messages to the late session. -/
def simulating : Relay (deferred (wired Φ r)) where
  State := (Crs (naming limits (setup Γ C)).N × Moulin.Engine.Trapdoor (naming limits (setup Γ C)).N) × Coupled Φ × Watched Φ
  start := (lawWith (fun | .base y, _ => y.elim | .draw exact l, u => (l.pmf exact).map (·, u) | .enter .., u => pure (none, u))
    (ofCoins (do pure (← Moulin.Engine.crs, ← MoulinUnaided.Engine.Shared.trapdoors (naming limits _)) : Moulin.Engine.Mid (bare (setup Γ C)) _)) ()).map fun y =>
      let S := y.1.1.withTrapdoor y.1.2
      ((S, y.1.2), ({}, fun _ => (0, none)), (desk ((naming limits _).str S ⟨.make 0⟩), fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩), [], ⟨[], [], [], []⟩, 0)
  net x z := (fun y => (y.1.1, z.1, y.1.2, y.2)) <$> (couple r ((naming limits _).str z.1.1 ⟨.make 0⟩) x z.2.1).serve (watching r z.1.1 z.1.2) z.2.2
  own _ x z := (x.refuse, z)
variable (A : Adversary (scheme₂ Γ τ (wired Φ r)) (Forgery (types Γ)))
/-- The adversary beside the late session. -/
def reduce : Adversary (scheme₂ Γ τ (late Γ)) (Forgery (types Γ)) := (simulating Φ r).run C (defer A)
variable (n) in
/-- The bound for `m` messages and `q` calls of `G`, if `x` bounds the chance over the late session. -/
def total (m q : ℕ) (x : ℝ) : ℝ :=
  let K := (alarmedDraw (draw C τ n)).after layout; let ν := naming limits (setup Γ C); let B := coupled (n := n) (defer A); let B' := Game.OnWire.compile B
  MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) K B' + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) K B' + x) +
    Game.OnWire.cost (rules r) ((above τ n Φ).after layout) B m q
def isG : Move (scheme₂ Γ τ (wired Φ r)) → Bool | .ideal _ (.inl (.act (.G _))) => true | _ => false
/-- At most `q` calls of `G`, and `m / 4` moves that call neither `G` nor an oracle. The cap on tosses is above the count. -/
def Sends (m q : ℕ) : Prop := m ≤ Cap.R ∧ ∀ x, (A x).Calls isG q ∧ (A x).Calls (fun y => !y.isOracle && !isG y) (m / 4)
end

/-! ## The claims -/
/-- **Lemma A6 on real messages.** A forger on them is a forger over the late session, but for the terms of the engine and of its channels. -/
def ToSession : Prop := ∀ [Cap] Γ τ C (Φ : Suite (setup Γ C)) r (n : Numbers) (A : Adversary (scheme₂ Γ τ (wired Φ r)) (Forgery (types Γ))) m q, Γ.OnLines → #C < Γ.ρ.T → Sends A m q →
  advantage₂ n C A ≤ total n A m q (advantage₂ n C (reduce A)) ∧ (Counted₂ n A → Counted₂ n.delayed (reduce A))
/-- **A name serves one order.** -/
def Ordered : Prop := ∀ [Cap] Γ C (Φ : Suite (setup Γ C)) r, (wired Φ r).OneOrder
/-- With tags of 256 bits, at `2⁶⁴` runs, `2¹¹³` messages and `2¹⁸⁰` calls of `G`, the terms that are no advantages stay under `2⁻⁶⁶ + 2⁻¹³⁴`. A total of `2¹²⁸` calls gives fewer messages. The cap `2¹⁸⁰` of the bounds admits more, and there guesses cost up to `2⁻⁸⁴`. -/
def Small : Prop := ∀ (G : Moulin.Engine.Setup) (Φ : Suite G) r m q, r ≤ 2 ^ 64 → m ≤ 2 ^ 113 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  (128 * #(naming limits G).cover / 2 ^ 294 : ℝ) + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) + MoulinUnaided.EngineWire.guesses Φ m q ≤ 1 / 2 ^ 66 + 1 / 2 ^ 134

end Glaze.Game.Joined.OnEngine.Wire
