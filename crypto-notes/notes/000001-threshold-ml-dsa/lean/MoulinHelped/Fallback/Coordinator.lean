import MoulinHelped.Fallback.Rule
import MoulinHelped.Model.Coordinator
import MoulinHelped.Model.CorrectFast
import MoulinHelped.Model.KeyOnly
/-! # An honest coordinator that picks the kind of each online phase

This is the coordinator of Model/Coordinator with three changes. It keeps what it sees, it forms the signatures of each phase
and asks the stock verifier, and it picks the kind of each phase by the rule of Fallback/Rule. The definitions seenAfterCommit
and seenFourRounds repeat coordAfterCommit and fastSession and keep the rounds, and the second returns the true sums.

The cheaters still pick the key, the signers and each message with its attempts, and they say which helpers are out of reach when
a phase starts. -/
open Common Moulin
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Common Correct
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β : Type} (t : Task G)

/-- A round after the commit point: the messages, the reply, and the polynomials through the lists. -/
structure RoundSeen (G : Setup) where (messages : Party G → Message G) (view : View G) (fitted : Option (ℕ → Vals))
def seenAfterCommit (i : Party G) (S : Finset (Party G)) : PostCommit G β → View G → (Party G → Coordinator G (Response G)) → (new opens : Bool) →
    (Party G → ℕ) → Option Vals → Coordinator G (Finding G ⊕ Option β × (Party G → ℕ) × List (RoundSeen G))
  | .ask z k, v, x, new, opens, c, due => do
    let y ← oracles (State.serve GameState.init.2 ⟨i, ⟨t, []⟩, 0, [], none, none⟩ z); seenAfterCommit i S (k y.1) v x new opens c due
  | .send s k, v, x, new, opens, c, due => do
    let (a, w, at') ← gather t v opens x
    let y := sortMessages t w (· matches .sent _) S; let b (j : Party G) := (w j).body; let c := if new then (at' · |>.2) else c
    if y.Nonempty then return .inl y
    let points (j : Party G) := if s.spread ∨ s.echo = ∅ then (b j).toCoordinator else (b j).entry j
    let names := t.sortedParties.filter fun j => ∃ d ∈ due, points j ≠ codeword t.f d (G.point j)
    if names ≠ [] then return .inl { blamed := names }
    let some f := if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f points else some 0 | return .inl { misfit := points }
    if s.echo = ∅ then return .inr (none, c, [⟨b, v, some f⟩])
    let v' := formReply t s.spread a b {}
    let r ← seenAfterCommit i S (k v'.broadcast (if s.spread then (v'.priv i).received false else v'.broadcast.list)) v'
      (fun j => move (.online (.next (c j) v'.broadcast (v'.priv j)))) false false c (if s.spread then f 0 else none)
    pure (r.map id fun q => (q.1, q.2.1, ⟨b, v', if s.lists then some f else none⟩ :: q.2.2))
  | p, v, x, _, _, c, _ => do
    let (_, w, _) ← gather t v false x
    let z := if p matches .done _ then sortMessages (t.among (t.parties \ t.signers)) w (· matches .sent _) S else {}
    let y := { z with disputes := (sortMessages t w (fun _ => True) S).disputes }
    pure (if y.Nonempty then .inl y else .inr (match p with | .done b => b | _ => none, c, [⟨fun j => (w j).body, v, none⟩]))
/-- The pads that a signer shares with corrupt signers, which the cheaters name. -/
def sharedPad (a : CorruptReply G) (j : Party G) : Vals := if Disjoint t.signers G.corrupt then 0 else a.plus j
def seenFourRounds (i : Party G) (S : Finset (Party G)) (held : OutputShares) : PostCommit G β → View G → (Party G → Coordinator G (Response G)) → (new : Bool) → (Party G → ℕ) →
    Coordinator G (Option (Finding G) × List ((Party G → Vals) × Broadcast G × Vals))
  | .ask z k, v, x, new, c => do
    let y ← oracles (State.serve GameState.init.2 ⟨i, ⟨t, []⟩, 0, [], none, none⟩ z); seenFourRounds i S held (k y.1) v x new c
  | .send s k, v, x, new, c => do
    let (a, w, at') ← gather (t.among t.signers) v new x
    let y := sortMessages (t.among t.signers) w (· matches .sent _) S; let c := if new then (at' · |>.2) else c
    if y.Nonempty then return (some y, [])
    if s.step matches .release _ then return (none, [(fun j => (w j).body.sum, {}, (s.body held).sum)])
    let r : Broadcast G := { sum := ∑ j ∈ t.signers, (w j).body.sum + (s.body held).sum }
    let q ← seenFourRounds i S held (k r 0) { broadcast := r } (fun j => move (.online (.fastNext (c j) r (sharedPad t a j)))) false c
    pure (q.1, (fun j => (w j).body.sum, r, (s.body held).sum) :: q.2)
  | _, v, x, _, _ => do
    let (_, w, _) ← gather (t.among t.signers) v false x
    let y := sortMessages (t.among t.signers) w (fun _ => True) S
    pure (if y.disputes ≠ [] then some { disputes := y.disputes } else none, [])

/-- A batch: its task, its key, its rounds before the commit point, the rounds that open the masked key, and the revealed values. -/
structure BatchSeen (G : Setup) where
  (task : Task G) (key : KeyInfo) (rounds : RoundLog G) (opening : List (RoundSeen G)) (revealed : ℕ → Option (ℕ → Fp))
variable (b : BatchSeen G)
/-- The transcript of the batch up to the commit point. -/
def BatchSeen.transcript : Transcript G := ⟨b.task, (b.rounds.rounds.map (·.2.broadcast)).reverse⟩
/-- The transcript of a phase on the batch, at its request. -/
def BatchSeen.at (r : Broadcast G) : Transcript G :=
  ⟨b.transcript.afterCommit.task, r :: (b.opening.dropLast.map (·.view.broadcast)).reverse ++ b.transcript.afterCommit.past⟩
/-- The public part of the nonce of attempt τ: the sum of the rounding messages, the rounding of the revealed value and, in a
packed batch, the rounding of the value that round 6 opened. -/
def BatchSeen.publicNonce (τ : ℕ) : Both Fq := let t := b.task; let c := Packed.polysPerUnit t
  let r := rounded t ((b.revealed τ).getD 0) 0 + if t.slots = 0 then 0 else rounded t (fun g =>
    b.rounds.read t 6 (b.rounds.rounds[5]?.elim (fun _ => {}) (·.1)) (c * (11 * τ + g / 256) + g % 256 % c) (g % 256 / c)) 0
  both (fun k => b.rounds.roundingSum t (2816 * candidateOf t (b.rounds.rounds[2]?.elim {} (·.2.broadcast)) τ + k)) + (modq r.1, modq r.2)
/-- A six-round phase as Model/Correct reads it, at attempt τ. The coordinator does not know the number of the batch among the
committed sessions, so it stands as 0 here and a claim binds it. -/
def BatchSeen.six (ts : List ℕ) (m : Bytes) (l : List (RoundSeen G)) (τ : ℕ) : Phase G :=
  let round (n : ℕ) : RoundSeen G := l.getD n ⟨fun _ => {}, {}, none⟩
  ⟨0, b.key, b.at { request := (ts, m) }, τ, b.revealed, fun j => ((round 1).messages j).toCoordinator, fun j => ((round 4).messages j).entry j,
    fun j => ((round 5).messages j).toCoordinator, (round 1).fitted.getD 0, (round 4).fitted.getD 0, (round 5).fitted.getD 0, b.publicNonce τ⟩
/-- The coordinator's share: the sum of the helpers' deposits. -/
def BatchSeen.held : OutputShares := let t := b.task.afterCommit; fun x =>
  if x = .part then ∑ j ∈ t.parties \ t.signers, b.opening.getLast?.elim 0 fun r => (r.messages j).sum else 0
/-- A four-round phase as Model/CorrectFast reads it: the last sum is the sum of the signers' last messages and the
coordinator's own value. The number of the batch stands as 0 here too. -/
def BatchSeen.four (ts : List ℕ) (m : Bytes) (l : List ((Party G → Vals) × Broadcast G × Vals)) (τ : ℕ) : Phase G :=
  let round (n : ℕ) := l.getD n (0, {}, 0)
  FastPhase.phase ⟨0, b.key, b.at { request := (ts, m), fast := true }, τ, b.revealed, b.publicNonce τ, (round 0).2.1, (round 1).2.1, (round 2).2.1,
    (round 0).1, (round 1).1, (round 2).1, (round 3).1, (round 0).2.2, (round 1).2.2, (round 2).2.2, (round 3).2.2⟩
/-- The number of attempts whose signature, formed as in Model/Correct, the stock verifier accepts. -/
def validSignatures (v : ℕ → Phase G) : X ℕ := do
  let A ← call (Ora.a (v 0).key.rho); let pk := (v 0).key.pk A; let mu ← digest hash pk (v 0).msg
  let l ← each 32 fun τ => ((v 0).digits A τ).elim (pure none) (pickOffset (v 0).d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  let ok ← each 32 fun τ => match pick τ, (v 0).digits A τ with
    | some p, some wt => KeyOnly.accepts hash 55 pk (v 0).msg (assemble pk wt p ((v τ).z pick p))
    | _, _ => pure False
  pure (((v 0).taken pick).countP fun τ => ∃ h : τ < 32, ok ⟨τ, h⟩)

/-- The coordinator's memory: the limit, the log, and each phase of six rounds (ended) or of fewer (short) that
ended with no finding, with the number of its valid signatures. -/
structure Memory (G : Setup) where (limit : ℕ) (log : Log := []) (ended short : List ((ℕ → Phase G) × ℕ) := [])
/-- At most n online phases on a ready batch, each of the kind that the rule gives. -/
def phases (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) : ℕ → ReadyBatch → Bool → Memory G →
    Coordinator G ((Option (Finding G) × Bool) × Memory G)
  | 0, _, signed, M => pure ((none, signed), M)
  | n + 1, p, signed, M => do
    let a ← askCorrupt {}
    let some (ts, m) := a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none | pure ((none, signed), M)
    let k := allows M.limit M.log m ts.length (Disjoint a.mute (t.parties \ t.signers))
    let ts := if k = 0 then ts else ts.take k
    let (y, v) : Option (Finding G) × (ℕ → Phase G) ← if k = 0 then
        (fun r => (r.getLeft?, b.six ts m (r.getRight?.elim [] (·.2.2)))) <$>
          seenAfterCommit t i S (signing t i p ts m) {} (fun j => move (.online (.sign (c j) ts m))) true true c none
      else (fun r => (r.1, b.four ts m r.2)) <$>
        seenFourRounds t i S b.held (fastSigning t i p ts m) {} (fun j => move (.online (.fastSign (c j) ts m (sharedPad t a j)))) true c
    let spent (s : ℕ) : Log := ⟨m, k ≠ 0, Disjoint a.mute (t.parties \ t.signers), y.isSome, #(t.parties \ t.signers), ts.length, s⟩ :: M.log
    if y.isSome then return ((y, signed), { M with log := spent 0 })
    let s ← oracles (validSignatures v)
    phases i S c n { p with image := fun τ => if τ ∈ ts then none else p.image τ } (signed ∨ 0 < s)
      { M with log := spent s, ended := if k = 0 then (v, s) :: M.ended else M.ended, short := if k = 0 then M.short else (v, s) :: M.short }
/-- One batch with its phases. -/
def batch (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) (M : Memory G) :
    Coordinator G ((Option (Finding G) × Bool) × Memory G) := do
  let t : Task G := .batch S.toFinset key K
  let y ← coordBeforeCommit t key (t.plan.party t i) {} {} 0
  let .inr (κ, h, c) := y | pure ((y.getLeft?, false), M)
  let v := h.rounds.getLast?.elim {} (·.2); let word := h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  match ← seenAfterCommit t.afterCommit i t.parties (openMaskedKey t.afterCommit i key word κ.revealed) v
      (fun j => move (.reply (c j) v.broadcast (v.priv j))) true false c none with
  | .inr (some p, c, l) => phases t.afterCommit ⟨t, key, h, l, κ.revealed⟩ i t.parties c n p false M
  | y => pure ((y.getLeft?, false), M)
/-- At most n batches under one selector. -/
def lifetime (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Memory G → Coordinator G ((Selector G × List (List (Party G) × Finding G)) × Memory G)
  | 0, p, M => pure ((p, []), M)
  | n + 1, p, M => do
    let a ← askCorrupt {}
    let (p, some (i :: W)) := p.pick key.committee a.search | pure ((p, []), M)
    let (S, k, w) := p.widen key.committee (i :: W)
    let ((y, signed), M) ← batch S i key ⟨if p.failed then 4 else K, k, w, chosenSigners key.committee (i :: W) a.signers⟩ n M
    let p := if signed then { p with failed := false } else p
    let ((p', l), M) ← lifetime key K n (y.elim p (p.note key.committee (i :: W))) M
    pure ((p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l), M)
/-- This coordinator with the cheaters, as an adversary of the game, for at most n batches and with a limit. -/
def beside (B : Cheaters G) (n limit : ℕ) : Adversary G (RunSummary G × Memory G) := fun _ =>
  let p : Coordinator G _ := do let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit })
  (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) <$>
    (p.run {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first
end MoulinHelped.Fallback
