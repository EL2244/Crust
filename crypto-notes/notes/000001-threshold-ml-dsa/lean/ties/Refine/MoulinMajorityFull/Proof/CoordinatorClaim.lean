import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.CoordinatorModel
/-! # The claims on the coordinator, for any code

The game's coordinator draws the two salts as it forms the replies to rounds 2 and 3, and the code takes both as it
opens the batch. coordinatorOn is the game's coordinator with both draws at the start of each batch, and Ahead says
that this changes no distribution. Modelled says that the host on the model tracks coordinatorOn, and Coded that the
host on a code tracks the host on the model. Carried joins them: under any answers that read the oracles from the
tables, an event on the result of the code, in a play that is not off, is at most as likely as in the game, plus the
chance that the points which the model asks meet a stop. -/
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.ByteBlame
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}
/-- The game's coordinator up to the commit point (MoulinMajority.ByteBlame.coordBeforeCommit), on given salts nu and dr. -/
def coordBeforeCommitOn (key : KeyInfo) (task nu dr : Bytes) : PreCommit G (PrepResult G) → Link G → RoundLog G → View G → Broadcast G → (Party G → ℕ) →
    Coordinator G (Finding G ⊕ PrepResult G × Link G × RoundLog G × (Party G → ℕ))
  | .send _ k, l, h, v, r, c => do
    let t := l.task; let n := l.n
    let (w, at') ← gather l v (n = 0) fun j => if n = 0 then .start j task else .reply (c j) v.common (v.own j)
    let y := sortMessages l w fun j d => (parts l j d).isSome; let c := if n = 0 then at' else c
    if y.Nonempty then return .inl y
    let m (j : Party G) := ((w j).bind (parts l j)).getD []
    let typed (h : RoundLog G) : MoulinMajority.RoundLog G := { rounds := h.map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }
    let b (j : Party G) := (m j).body t j
    let word ← if n = 1 then pure nu else if n = 2 then pure dr else if n = (if t.slots = 0 then 3 else 6) then
        (fun A => pack [(true, 1536 * t.attempts)] (if t.slots ≠ 0 then (typed h).word t A else ofQ fun k =>
          nth (imageOf A (after (2816 * candidateOf t r (k / 1536)) ((typed h).roundingSum t))) (k % 1536))) <$> oracles (call (Ora.a key.rho))
      else pure (pack [(false, t.slots * Packed.openedIn t 11)] ((typed h).clear t b))
    let v' := formReply l m word ((typed h).gives t (n + 1) b); let (l', r', _) ← taking l v'; let h' : RoundLog G := h ++ [(l, m, v', r')]
    if n = 2 ∧ ¬ (typed h).SquaresOk t b then return .inl (← h'.discloseAndReplay l c)
    if n = 3 then
      let seeds (i : Party G) := (l.audited.sort (· ≤ ·)).zip (m i).octets; let R := t.rounders.sort (· ≤ ·)
      let names ← R.filterM fun i => h.fails l i (seeds i)
      if names ≠ [] then return .inl { blamed := names }
      let d ← R.mapM fun i => (i, ·) <$> (seeds i).mapM fun (c, x) => (c, ·) <$> dithers l i c x
      if ¬ ((typed h).audit t r fun i => { toCoordinator := (m i).toCoordinator, seeds := fun c => ((d.lookup i).getD []).lookup c }).2 then
        return .inl (← h'.discloseAndReplay l c)
    coordBeforeCommitOn key task nu dr (k r' r'.list) l' h' v' r' c
  | .done κ, l, h, _, _, c => pure (.inr (κ, l, h, c))
  | _, l, h, _, _, c => .inl <$> h.discloseAndReplay l c
/-- The game's batch with its signing sessions (MoulinMajority.ByteBlame.batch), with both salts drawn first. -/
def batchOn (a : CorruptReply G) (S : List (Party G)) (i : Party G) (K : Size) (n : ℕ) : Coordinator G (Option (Finding G) × Bool × List Bytes) := do
  let nu ← drawn 64; let dr ← drawn 64
  let t : Task G := .batch S.toFinset a.key K; let T := ofQ (nth a.key.t); let A ← oracles (call (Ora.a a.key.rho))
  let y ← hashAt "key" [List.ofFn a.key.rho, pack [(true, 1536)] T, ← hashAt "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (T n).2)))]]
  let p := [text "moulin-m-1", le 1 (if K.slots = 0 then 2 else 4), le 1 K.attempts, a.committee, counted (S.map G.point), a.name] ++
    (if K.slots = 0 then [] else [le 1 K.slots ++ le 1 K.signerCount]) ++ [y]
  let e ← coordBeforeCommitOn a.key (encode p) nu dr (t.plan.party t i) { party := i, task := t, parts := p, runBelow := .inl 0, first := 0, keys := 0 } [] {} {} 0
  let .inr (κ, l, h, c) := e | pure (e.getLeft?, false, [])
  let v := h.getLast?.elim {} (·.2.2.1); let l := if t.slots = 0 then l else { l with task := t.afterCommit, n := 17 }
  (fun y => (y.1, y.2, [l.sid])) <$> do
    match ← coordAfterCommit t.partyList (openMaskedKey t.afterCommit i a.key (h[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) κ.revealed) l v
      (fun j => .reply (c j) v.common (v.own j)) false false c none with
    | .inr (some p, l, c) => signingSessions l t.partyList c n p false
    | y => pure (y.getLeft?, false)
/-- The game's batches under one selector (MoulinMajority.ByteBlame.lifetime), on batchOn. -/
def lifetimeOn (a : CorruptReply G) (K : ℕ) : ℕ → Selector G → Coordinator G (Selector G × List (List (Party G) × Finding G) × List Bytes)
  | 0, p => pure (p, [], [])
  | n + 1, p => do
    let (p, some (i :: W)) := p.pick a.key.committee (← askCorrupt {}).search | pure (p, [], [])
    let (S, k, w) := p.widen a.key.committee (i :: W)
    let (y, signed, r) ← batchOn a S i ⟨if p.failed then 4 else K, k, w⟩ n
    let p := if signed then { p with failed := false } else p
    let (p', l, r') ← lifetimeOn a K n (y.elim p (p.note a.key.committee (i :: W)))
    pure (p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l, r ++ r')
/-- The game's coordinator for at most n batches, on lifetimeOn. MoulinMajority.ByteBlame.Road.top is the same program on the
game's own batches, and MoulinMajority.OnBytes.coordinator runs it in the combined game. -/
def coordinatorOn (n : ℕ) : Coordinator G (KeyInfo × Selector G × List (List (Party G) × Finding G) × List Bytes) := do
  let a ← askCorrupt {}; pure (a.key, ← lifetimeOn a (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
end MoulinMajority.ByteBlame

namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
universe u
variable {G : MoulinMajority.Setup} {α β σ : Type}

/-- Two different points in log share a value: of the hash, of the first 64 bytes of H, or of the first 192 bytes of G at
the label "seed". -/
def Clash (X : Tables) (log : List Point) : Prop := ∃ y y', y ≠ y' ∧
  ((.inr (.hash y) ∈ log ∧ .inr (.hash y') ∈ log ∧ X.call (.hash y) = X.call (.hash y')) ∨
   (.inl (.h y) ∈ log ∧ .inl (.h y') ∈ log ∧ take 64 (X.ora (.h y)) = take 64 (X.ora (.h y'))) ∨
   (.inr (.g (MoulinMajority.label "seed") y) ∈ log ∧ .inr (.g (MoulinMajority.label "seed") y') ∈ log ∧
     MoulinMajority.Stream.read (X.call (.g (MoulinMajority.label "seed") y)) 0 192 = MoulinMajority.Stream.read (X.call (.g (MoulinMajority.label "seed") y')) 0 192))

/-- What the host returns: the key and what the batches under the plan gave. -/
abbrev Driven (G : MoulinMajority.Setup) := MoulinMajority.KeyInfo × Lifetime G
/-- What the game's coordinator returns: the key, the selector, the failed sets with their findings, and the run
identifiers. -/
abbrev Played (G : MoulinMajority.Setup) := MoulinMajority.KeyInfo × MoulinMajority.Selector G × List (List (MoulinMajority.Party G) × MoulinMajority.Finding G) × List Bytes
/-- The host's end x reads as the game's end y. The host has returned, with the links, missed parties, key, selector,
failed sets and run identifiers of y, and each finding is that of y by Told.Is. -/
def Reads (x : Except Quit (Driven G) × CoordRuns G) (y : Played G × CoordRuns G) : Prop := x.2 = y.2 ∧ ∃ r, x.1 = .ok r ∧
  r.1 = y.1.1 ∧ r.2.1 = y.1.2.1 ∧ r.2.2.2 = y.1.2.2.2 ∧
  List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2.Is (G.f r.1.committee) a.1 b.2) r.2.2.1 y.1.2.2.1
/-- The play ended off, in one of the five cases of Proof.CoordinatorDrive. -/
def Off (x : Except Quit α × CoordRuns G) : Prop := x.1 = .error .off ∨ x.1 = .error .other
/-- The play of the host on the model, with the kit's test of host keys. -/
def modelled (k : MoulinMajority.Kit G) (n : ℕ) : Play G (Except Quit (Driven G) × CoordRuns G) :=
  (drive ofModel (model k.K) (fun _ _ _ _ _ _ => throw Quit.broke) k.K.key n).run.run ([], ∅)
/-- Under any answers, the game's coordinator (MoulinMajority.ByteBlame.Road.top) and coordinatorOn give the same distribution of
results and states. -/
def Ahead : Prop := ∀ (G : MoulinMajority.Setup) n (σ : Type) ans (s : σ),
  distOn ans ((Road.top (G := G) n).run ([], ∅)) s = distOn ans ((coordinatorOn n).run ([], ∅)) s
/-- At a well-formed kit and any tables, the play on the model tracks coordinatorOn and its end reads as that of
coordinatorOn, until two points that it asks clash or it ends off. -/
def Modelled : Prop := ∀ (G : MoulinMajority.Setup) (k : MoulinMajority.Kit G) X n, k.Ok →
  Tracks X (Clash X) Off (fun _ => False) Reads [] (modelled k n) ((coordinatorOn n).run ([], ∅))
/-- A call of the code in the host. A call that returns gives its value, and any other is broke. -/
def ofResult (r : Aeneas.Std.Result α) : Host G α := (returned r).elim (throw Quit.broke) pure
/-- The play of the model from a pick on, for the selector p. The play on code goes on with it after a bounded search. -/
def resumed (K : MoulinMajority.Kem) (a : CorruptReply G) (files : Bytes × Bytes) (attempts n : ℕ) (p : MoulinMajority.Selector G) (z : MoulinMajority.Search G) : Host G (Lifetime G) :=
  round ofModel (model K a.key) (lifetime ofModel (model K a.key) (fun _ _ _ => throw Quit.broke) a files n) (throw Quit.broke) a files n
    (p, attempts, []) z
/-- The play of the host on the code C. -/
def coded (k : MoulinMajority.Kit G) (C : Code G Aeneas.Std.Result) (n : ℕ) : Play G (Except Quit (Driven G) × CoordRuns G) :=
  (drive ofResult (fun _ => C) (resumed k.K) k.K.key n).run.run ([], ∅)
/-- At the tables X the play on C and the play on the model track each other with equal ends, until the points that the
play on the model asks meet Halts. So the code is off just where the model is, or where its pick is that of another
search (other). Nothing is claimed once the code ends as other, or the model as broke, which Modelled excludes. -/
def Coded (k : MoulinMajority.Kit G) (X : Tables) (Halts : List Point → Prop) (C : Code G Aeneas.Std.Result) : Prop :=
  ∀ n, Tracks X Halts (fun x => x.1 = .error .broke) (fun x => x.1 = .error .other) Eq [] (modelled k n) (coded k C n)
/-- The program p, which also gives the oracle points that it asked, newest first, on top of log. -/
def logged : Play G α → List Point → Play G (α × List Point)
  | .ret a, log => .ret (a, log)
  | .draw d k, log => .draw d fun b => logged (k b) log
  | .ask x k, log => .ask x fun r => logged (k r) (match x with | .inl (.ora z) => .inl z :: log | .inl (.fn f) => .inr f :: log | _ => log)
/-- The answers read each oracle call from the tables X, with no change of state. All other answers are free. -/
def AtTables (X : Tables) (ans : (x : MoulinMajority.ByteMove G ⊕ Option (CoordRuns G × View G)) → σ → PMF (Two MoulinMajority.ByteMove.Reply (Asks G) x × σ)) : Prop :=
  (∀ z s, ans (.inl (.ora z)) s = PMF.pure (X.ora z, s)) ∧ ∀ f s, ans (.inl (.fn f)) s = PMF.pure (X.call f, s)
/-- For each event bad and all answers at the tables, a play on C counts if it is not off and each end of the game that it
reads as is bad, so a play that is broke counts. The chance of this is at most the chance of bad in the game, plus the
chance that the points of the play on the model meet Halts or clash. -/
def Carried (k : MoulinMajority.Kit G) (X : Tables) (Halts : List Point → Prop) (C : Code G Aeneas.Std.Result) : Prop :=
  ∀ n (σ : Type) ans (s : σ) (bad : Played G × CoordRuns G → σ → Prop), AtTables X ans →
    (distOn ans (coded k C n) s).toOuterMeasure {e | ¬ Off e.1 ∧ ∀ y, Reads e.1 y → bad y e.2} ≤
      (distOn ans ((Road.top n).run ([], ∅)) s).toOuterMeasure {e | bad e.1 e.2} +
      (distOn ans (logged (modelled k n) []) s).toOuterMeasure {e | Halts e.1.2 ∨ Clash X e.1.2}
end Refine.MoulinMajorityFull.Coordinator
