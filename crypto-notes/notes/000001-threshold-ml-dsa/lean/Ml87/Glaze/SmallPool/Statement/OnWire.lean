import Ml87.Glaze.Joined.Statement.EngineWire
import Ml87.Glaze.SmallPool.Statement.Session
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares: the session on real messages

The definitions of `Joined/Statement/EngineWire` that read the layout, word for word, on the layouts of `Statement/Session` (`forward` is `carry`, and `Over` is `Ended`). All other names are those of that file. Its head
says what stays ideal, what differs from the specification and what the alarm is, and `Statement/Wired` gives the ranges for small pools. The running digest of a run starts at the hash of its task and nonces, but no
claim rests on family and shape under the tags. One layout under a name follows from the ideal table of names, which refuses a seat on a second task, and from the keys: a pair has a key for each number of a
task, where the specification has one key for all. So Lemma F and the labels that both families share are in no claim. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Squares
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Task Crs World Outputs Face Digest honest)
open MoulinUnaided.Engine (Rest Consistent)
open MoulinUnaided.EngineWire (Suite Message KeyName Parties Named naming compiling wire Bounded)
open Glaze.Game.OnWire (limits desk)
export OnEngine.Squares (layout rules past Served truth)
section
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} (Φ : Suite (setup Γ C))

/-! ## The session -/
variable {Φ}
/-- Each honest member has ended a run on the digest `d`, seven replies after List was sent. -/
def _root_.Glaze.Game.Joined.OnEngine.Wire.Record.Over (z : Record Φ) (d : Digest (setup Γ C)) : Prop := past d = 7 ∧ ∀ j ∈ d.1.old \ C, (j, d) ∈ z.runs
/-- How a call of the network reaches the channel code. A reply at List, Toss or Link is refused. -/
def _root_.Glaze.Game.Joined.OnEngine.Wire.Net.forward (s : Crs (setup Γ C)) : (x : Net Φ) → Record Φ → Carried Φ (x.Reply × Record Φ) :=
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
    if y.isSome ∧ ¬ ∃ a ∈ z.runs[c]?, z.Over a.2 then tell none
    pure (some y, z)
  | .act x, z => (some ·, z) <$> act x
  | .seat id c, z => z.runs[c]?.elim (pure (false, z)) fun a => if c ∈ z.ready ∧ z.seat (id, a.1) = none ∧ (∀ t ∈ z.task id, t = a.2.1) ∧ Served a.2.1 then
      (fun _ => (true, { z with ready := z.ready.erase c, task := update z.task id a.2.1, seat := update z.seat (id, a.1) c })) <$> tell (some (id, a.1, c, a.2.1))
    else pure (false, z)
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
  net _ x z := (lawWith (fun | .inl y, u => play r z.1 y u | .inr _, u => pure ((), u)) (x.forward z.1 z.2.1) z.2.2.2).map fun y => (y.1.1, z.1, y.1.2, z.2.2.1, y.2)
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
variable (r : ℕ)
/-- As `OnEngine.couple`, on real messages. -/
def couple (s : Crs (setup Γ C)) : (x : (deferred (wired Φ r)).Net) → Coupled Φ → Prog _ (Both Φ) ((deferred (wired Φ r)).Reply x × Coupled Φ)
  | .inl x, z => (fun y => (y.1, y.2, z.2)) <$> (x.forward s z.1).via fun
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
/-- The adversary on real messages, in the form of the engine's theorems. -/
def coupled (B : Adversary (scheme₂ Γ τ (deferred (wired Φ r))) (Forgery (types Γ))) : MoulinUnaided.EngineWire.Attacker (above τ n Φ).face Φ (Forgery (types Γ)) := fun x =>
  let base (y : (above τ n Φ).Q) : Wired (above τ n Φ).face Φ (Option ((above τ n Φ).R y)) := call (R := MoulinUnaided.EngineWire.Move.Reply) (MoulinUnaided.EngineWire.Move.base (F := (above τ n Φ).face) (.inl y))
  let move (y : Move (scheme₂ Γ τ (late Γ))) : Wired (above τ n Φ).face Φ y.Reply :=
    (·.getD (match y with | .oracle z => ((rest C τ n).ν z).support_nonempty.some | .step .. | .ideal .. | .corrupt _ => none)) <$> base (.inl y)
  Prod.fst <$> (B x.1).serve (relaying C move (fun y z => (couple r x.2 y z).via fun
    | .inl (.inl y) => y.on () | .inl (.inr none) => (fun _ => ()) <$> base (.inr ()) | .inl (.inr (some _)) => pure ()
    | .inr y => (·.getD y.refuse) <$> move (.ideal none (.inl y))) fun _ y z => (y.refuse, z)) ({}, fun _ => (0, none))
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
end Glaze.Game.Joined.OnEngine.Wire.Squares
