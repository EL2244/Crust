import MoulinHelped.Model.Coordinator
import MoulinHelped.Model.Claims
import MoulinHelped.Model.Steps
/-! # Liveness of helped Moulin: corrupt parties that follow the protocol

Each corrupt party takes the protocol's own steps, except that it adds no wide mask in key generation, and adds no pad and tests no verdict in a short
session. It works on values that the cheaters hold: uniform streams with each other party, the entries that the coordinator hands out, and
the dithers that the coordinator drew for it. The cheaters spoil no tag, and name as late the parties that the driver lists and no others.
They follow the coordinator's place in its program by the public steps of the party that it follows. At the coordinator's first question
they run key generation with this file's code for its coordinator, as often as the driver allows, and name the key that the honest parties
stored. The driver fixes all choices and the kind of the sessions. In a short session the cheaters name the true sums. They leave the choice
of the T signers to the coordinator. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β : Type}

/-- The choices of the network: the committee, the most runs of key generation, the number of attempts in a batch, the
search, the request to make on a ready batch, whether a session that ends is called signed, the parties
that the first answer names as late, and whether the sessions are short. -/
structure Driver (G : Setup) where
  (committee runs attempts : ℕ) (search : Search G) (request : ReadyBatch → Option (List ℕ × Bytes)) (signed : Bool) (late : Finset (Party G))
  (fast : Bool)
/-- What the coordinator asks next: its first question, a search, a round before the commit, a round of the masked key's
opening or of key generation, a request, its first round, a later round of six or of four, or whether the session signed. The party
named is the one whose steps the coordinator follows. -/
inductive Phase (G : Setup)
  | first | pick | early (i : Party G) | load (i : Party G) | ask (i : Party G) | opening (i : Party G) (ts : List ℕ) (m : Bytes)
  | wave (i : Party G) | brief (i : Party G) | tell (i : Party G)
/-- The cheaters' state: the coordinator's place, key, selector and counts; the task with its streams and the replies so
far; and after the commit the steps that the coordinator follows, the ready batch, and each party's points, steps and
key share. -/
structure FaithfulState (G : Setup) where
  (phase : Phase G := .first) (key : KeyInfo := ⟨0, 0, 0, 0, 0⟩) (plan : Selector G := {}) (picked : List (Party G) := [])
  (left fuel : ℕ := 0) (signed : Bool := false) (t : Task G := .keygen 0) (T : Table G := 0) (views : Option (List (View G)) := none)
  (lead : PostCommit G (Option ReadyBatch) := .fail) (pool : Option ReadyBatch := none) (keep : Party G → OutputShares := 0)
  (steps : Party G → PostCommit G (Option ReadyBatch) := fun _ => .fail) (share : Party G → Vals := 0) (deposit : Vals := 0)
variable (D : Driver G) (s : FaithfulState G)

def isKeygen (t : Task G) : Bool := t matches .keygen _
/-- What party j holds after the replies l. -/
def FaithfulState.holds (l : List (View G)) (j : Party G) : PartyState G :=
  ⟨fun i => (s.T j i, s.T i j), l.zipIdx.foldl (fun x y => s.t.receives y.2 x (y.1.priv j).received) 0, l[1]?.elim 0 (·.dither j)⟩
/-- Party j's steps after the replies l. -/
def FaithfulState.stepsAfter (l : List (View G)) (j : Party G) : PreCommit G (PrepResult G) := (s.t.plan.party s.t j).after (l.map fun v => (v.broadcast, v.broadcast.list))
/-- The message of the round that comes first, on the values o. -/
def firstMessage {O Q : Type} {R : Q → Type} (o : O) : PartySteps G O Q R β → Response G | .send f _ => .sent (f.body o) | _ => .quiet
/-- The points and the steps after the commit, as the game gives them to an honest party, with no wide mask. -/
def FaithfulState.commit (l : List (View G)) (j : Party G) : OutputShares × PostCommit G (Option ReadyBatch) := match s.stepsAfter l j with
  | .done κ => let t := s.t; let o := s.holds l j; let out := κ.out j o + Pi.single .pad (padOver j (t.padSet j) o.streams .online)
    match t with
    | .batch _ key _ => (Function.update out .key (cut (2944, 1280) (s.share j)),
        some <$> openMaskedKey t.afterCommit j key (l[if t.slots = 0 then 3 else 6]?.elim 0 (·.broadcast.word)) κ.revealed)
    | _ => (out, (fun _ => none) <$> keygenFinish t j (l.head?.elim 0 (·.broadcast.sid)) 0 0)
  | _ => (0, .fail)
def shareAfterCall (o : OutputShares) (y : Vals) : Ask → Vals | .store _ f => f o | _ => y
/-- The oracle calls that come first are answered, and a store sets the key share. -/
def answerCalls (j : Party G) (o : OutputShares) : PostCommit G β → Vals → X (PostCommit G β × Vals)
  | .ask x k, y => do
    let r ← State.serve (G := G) GameState.init.2 ⟨j, ⟨.keygen 0, []⟩, 0, [], none, none⟩ x
    answerCalls j o (k r.1) (shareAfterCall o y x)
  | p, y => pure (p, y)
/-- The steps that follow the reply v at party j. -/
def afterReply (v : View G) (j : Party G) : PostCommit G β → PostCommit G β
  | .send f k => k v.broadcast (if f.spread then (v.priv j).received false else v.broadcast.list)
  | p => p
/-- Each party goes on with its steps, and so does the copy of the steps that the coordinator follows. Only key generation
stores a share. -/
def FaithfulState.advance (i : Party G) (p : Party G → PostCommit G (Option ReadyBatch)) (lead : PostCommit G (Option ReadyBatch)) : X (FaithfulState G) := do
  let y ← each G.n fun j => answerCalls j (s.keep j) (p j) (s.share j); let l ← answerCalls i 0 lead 0
  pure { s with steps := fun j => (y j).1, share := if isKeygen s.t then fun j => (y j).2 else s.share, lead := l.1 }
/-- The next message of party j. A helper of a batch that is ready sends its share of the deposit. -/
def FaithfulState.messages (j : Party G) : Response G := match s.steps j with
  | .done (some p) => if j ∈ s.t.afterCommit.signers then .quiet else .sent { sum := depositShare s.t.afterCommit j p (s.keep j) }
  | q => firstMessage (s.keep j) q

/-- In a short session a corrupt signer sends the part that leaves of its message on additive shares, with no pad. -/
def FaithfulState.shown (j : Party G) : Response G := match s.steps j, s.pool with
  | .send f _, some p => let t := s.t.afterCommit
    .sent { sum := f.shown (f.body (additiveShares t j (Function.update (s.keep j) .part (depositShare t j p (s.keep j))))).sum }
  | _, _ => .quiet
/-- The cheaters note the sum of the helpers' messages, where the honest parties said the messages w. -/
def FaithfulState.noted (w : Party G → Response G) : FaithfulState G := { s with
  deposit := ∑ j ∈ s.t.afterCommit.parties \ s.t.afterCommit.signers, (if j ∈ G.corrupt then s.messages j else w j).body.sum }
/-- The true sum of a round of a short session: the signers' messages, and the coordinator's term on the deposits. -/
def FaithfulState.sum (v : View G) (w : Party G → Response G) : Vals := ∑ j ∈ s.t.afterCommit.signers, (if j ∈ G.corrupt then w j else v.said j).body.sum +
  (firstMessage (fun x => if x = .part then s.deposit else 0 : OutputShares) s.lead).body.sum

/-- The batch is over, with the finding y. -/
def FaithfulState.batchOver (y : Option (Finding G)) : FaithfulState G := let p := if s.signed then { s.plan with failed := false } else s.plan
  { s with phase := .pick, plan := y.elim p (p.note s.key.committee s.picked) }
def FaithfulState.awaitRequest (i : Party G) : FaithfulState G := if s.fuel = 0 then s.batchOver none else { s with phase := .ask i }
def FaithfulState.afterOpeningRound (i : Party G) : FaithfulState G := if isKeygen s.t then { s with phase := .load i } else match s.lead with
  | .send f _ => if f.echo = ∅ then s.batchOver none else { s with phase := .load i }
  | .done (some p) => { s with pool := some p }.awaitRequest i
  | _ => s.batchOver none
def FaithfulState.afterSessionRound (i : Party G) : FaithfulState G := match s.lead with
  | .send f _ => { s with phase := if f.echo = ∅ then .tell i else .wave i }
  | _ => { s with phase := .tell i }
def FaithfulState.afterShortRound (i : Party G) : FaithfulState G := match s.lead with
  | .send f _ => { s with phase := if f.step matches .release _ then .tell i else .brief i }
  | _ => { s with phase := .tell i }
def Driver.size : ℕ := if D.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then D.attempts else 4
/-- The messages of all parties and the new state, when the coordinator shows the view v. -/
def FaithfulState.step (v : View G) : X ((Party G → Response G) × FaithfulState G) := match s.phase with
  | .first => pure (fun _ => .quiet, s)
  | .pick => pure (fun _ => .quiet, match s.plan.pick s.key.committee D.search with
    | (p, some (i :: W)) => let y := p.widen s.key.committee (i :: W)
      { s with phase := .early i, plan := p, picked := i :: W, left := s.left - 1, fuel := s.left - 1, signed := false
               t := .batch y.1.toFinset s.key ⟨if p.failed then 4 else D.size, y.2.1, y.2.2, chosenSigners s.key.committee (i :: W) ∅⟩, views := none }
    | _ => s)
  | .early i => match s.views with
    | none => (fun T => let s := { s with T := T, views := some [] }; (fun j => firstMessage (s.holds [] j) (s.stepsAfter [] j), s)) <$> sample (unif _)
    | some l => if ∃ j, v.said j matches .disclosed .. then pure (fun j => .disclosed (s.holds l j).streams (s.holds l j).dither, s.batchOver (some {})) else
      let l := l ++ [{ v with said := fun _ => .quiet }]
      if s.stepsAfter l i matches .done _ then
        (fun s => (s.messages, s.afterOpeningRound i)) <$> { s with keep := fun j => (s.commit l j).1 }.advance i (fun j => (s.commit l j).2) (s.commit l i).2
      else pure (fun j => firstMessage (s.holds l j) (s.stepsAfter l j), { s with views := some l })
  | .load i => (fun s => (s.messages, (s.noted v.said).afterOpeningRound i)) <$> s.advance i (fun j => afterReply v j (s.steps j)) (afterReply v i s.lead)
  | .ask i => pure (fun _ => .quiet, s.pool.elim s fun p =>
      match (D.request p).filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none with
      | some (ts, m) => { s with phase := .opening i ts m, fuel := s.fuel - 1 }
      | none => s.batchOver none)
  | .opening i ts m => s.pool.elim (pure (fun _ => .quiet, s)) fun p =>
      let q (j : Party G) : PostCommit G (Option ReadyBatch) :=
        (fun _ => none) <$> if D.fast then fastSigning s.t.afterCommit j p ts m else signing s.t.afterCommit j p ts m
      (fun s => if D.fast then (s.shown, s.afterShortRound i) else (s.messages, s.afterSessionRound i)) <$>
        { s with pool := some { p with image := fun τ => if τ ∈ ts then none else p.image τ } }.advance i q (q i)
  | .wave i => (fun s => (s.messages, s.afterSessionRound i)) <$> s.advance i (fun j => afterReply v j (s.steps j)) (afterReply v i s.lead)
  | .brief i => (fun s => (s.shown, s.afterShortRound i)) <$> s.advance i (fun j => afterReply v j (s.steps j)) (afterReply v i s.lead)
  | .tell i => pure (fun _ => .quiet, { s with signed := s.signed ∨ D.signed }.awaitRequest i)
/-- The reply with the messages w: no false tag, no missed deadline, the streams T, the driver's choices, and the sum of the round. -/
def Driver.act (w : Party G → Response G) (T : Table G) (key : KeyInfo) (pool : Option ReadyBatch) (sum : Vals := 0) : CorruptReply G :=
  ⟨w, fun _ => ∅, ∅, fun j i => (T j i, T i j), key, D.attempts, pool.bind D.request, D.signed, D.search, ∅, D.fast, sum, 0⟩
def FaithfulState.answer (v : View G) : Prog (Move G) Move.Reply (CorruptReply G × FaithfulState G) :=
  ((fun y => (D.act y.1 y.2.T s.key s.pool (y.2.sum v y.1), y.2)) <$> s.step D v).via fun z => call (Move.online (.ora z))

/-- The coordinator's steps after the commit, where the symbols of a spread are due in the next list only if keep is set.
The spread of key generation lists further values beside them, so there the coordinator keeps none, and it asks no deposit. -/
def coordAfterCommitWith (keep : Bool) (t : Task G) (i : Party G) (S : Finset (Party G)) : PostCommit G β → View G → (Party G → Coordinator G (Response G)) → (new opens : Bool) →
    (Party G → ℕ) → Option Vals → Coordinator G (Finding G ⊕ Option β × (Party G → ℕ))
  | .ask z k, v, x, new, opens, c, due => do
    let y ← oracles (State.serve GameState.init.2 ⟨i, ⟨t, []⟩, 0, [], none, none⟩ z); coordAfterCommitWith keep t i S (k y.1) v x new opens c due
  | .send s k, v, x, new, opens, c, due => do
    let (a, w, at') ← gather t v opens x
    let y := sortMessages t w (· matches .sent _) S; let b (j : Party G) := (w j).body; let c := if new then (at' · |>.2) else c
    if y.Nonempty then return .inl y
    let points (j : Party G) := if s.spread ∨ s.echo = ∅ then (b j).toCoordinator else (b j).entry j
    let names := t.sortedParties.filter fun j => ∃ d ∈ due, points j ≠ codeword t.f d (G.point j)
    if names ≠ [] then return .inl { blamed := names }
    let some f := if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f points else some 0 | return .inl { misfit := points }
    if s.echo = ∅ then return .inr (none, c)
    let v := formReply t s.spread a b {}
    coordAfterCommitWith keep t i S (k v.broadcast (if s.spread then (v.priv i).received false else v.broadcast.list)) v (fun j => move (.online (.next (c j) v.broadcast (v.priv j))))
      false false c (if keep ∧ s.spread then f 0 else none)
  | p, v, x, _, _, c, _ => do
    let (_, w, _) ← gather t v false x
    let z := if keep ∧ p matches .done _ then sortMessages (t.among (t.parties \ t.signers)) w (· matches .sent _) S else {}
    let y := { z with disputes := (sortMessages t w (fun _ => True) S).disputes }
    pure (if y.Nonempty then .inl y else .inr (match p with | .done b => b | _ => none, c))
/-- The public steps of key generation between its first round after the commit and the store. -/
def keyTests (t : Task G) (i : Party G) (rid : Dig) (r : Broadcast G) : PostCommit G Unit := do
  let dq (k : ℕ) : ℤ := (r.sum k).1.valMinAbs
  let ω : Omega := (fun v l => (v l).1) (← openChecked t i (· .seedCoin))
  let A ← ask (.matrix (rhoOf ω)); let g ← ask (.weights rid ω)
  let (Tz, y) ← openBatched t i (1536, 0) (publicVectorShares A) fun o => cat (2, 0) (o .testBits) (rowsOn g (movedValues o))
  require ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (Tz c).1.val < 2 ^ 20 * q)
  require (∀ l : Fin 21, ((((y (2 + l)).1 - (r.sum (1280 + l)).1).valMinAbs - weigh g (dq ·) l : ℤ) : Fq) =
    (y l).2 + (rowsOn g r.sum l).2)
  tagTest t i 0 6 (keyTagged r.sum) (skip (4253, 2597) r.sum) 0
def summedOverAll (t : Task G) (b : Party G → Message G) (v : View G) : View G := { v with broadcast := { v.broadcast with sum := ∑ j ∈ t.parties, (b j).sum } }
/-- The coordinator's side of one key generation, where it follows party i. It gives the key that was stored last. -/
def coordKeygen (i : Party G) : Coordinator G (Option KeyInfo) := do
  let t : Task G := .keygen D.committee
  let .inr (_, h, c) ← coordBeforeCommit t ⟨0, 0, 0, 0, 0⟩ (t.plan.party t i) {} {} 0 | pure none
  let v := h.rounds.getLast?.elim {} (·.2)
  let y ← gather t v false fun j => move (.reply (c j) v.broadcast (v.priv j))
  if (sortMessages t y.2.1 (· matches .sent _)).Nonempty then pure none else
  let c (j : Party G) := (y.2.2 j).2
  let next (v : View G) (j : Party G) : Coordinator G (Response G) := move (.online (.next (c j) v.broadcast (v.priv j)))
  let v := summedOverAll t (fun j => (y.2.1 j).body) (formReply t false y.1 (fun j => (y.2.1 j).body) {})
  let .inr (some _, _) ← coordAfterCommitWith false t i t.parties (keyTests t i (h.rounds.head?.elim 0 (·.2.broadcast.sid)) v.broadcast) v (next v) false false c none | pure none
  let key := (← move (.online .look)).2.2.head?.map (·.2)
  let v := formReply t false y.1 (fun _ => {}) {}
  let _ ← gather t v false (next v)
  pure key
/-- At most n runs of key generation. The cheaters then hold the key, or a key of another committee if all runs failed. -/
def FaithfulState.keygenRuns (i : Party G) : ℕ → FaithfulState G → Prog (Move G) Move.Reply (FaithfulState G)
  | 0, s => pure { s with key := ⟨0, 0, D.committee + 1, 0, 0⟩ }
  | n + 1, s => do
    let y ← (coordKeygen D i {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => s.answer D x.2)
      { s with phase := .early i, t := .keygen D.committee, views := none }
    match y.1.1 with
    | some key => pure { y.2 with key := key }
    | none => keygenRuns i n y.2

theorem calls_via_zero {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q' → Bool} {h : (x : Q) → Prog Q' R' (R x)}
    (hh : ∀ x, Law.Calls o (h x) 0) (p : Prog Q R α) : Law.Calls o (p.via h) 0 := by
  induction p with
  | ret a => trivial
  | draw p f ih => exact fun b _ => ih b
  | ask x f ih => exact Law.calls_bind.2 (Law.spends_of_calls (hh x) le_rfl fun a m _ => Law.calls_mono (ih a) (Nat.zero_le m))
theorem calls_none {Q α : Type} {R : Q → Type} {o : Q → Bool} (h : ∀ x, o x = false) (p : Prog Q R α) : Law.Calls o p 0 := by
  induction p with
  | ret a => trivial
  | draw p f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨by rw [h x]; rfl, fun r => by rw [h x]; exact ih r⟩
/-- The cheaters beside a coordinator that runs at most n batches. -/
def faithful (n : ℕ) : Cheaters G where
  σ := FaithfulState G
  first := { left := n }
  act x s := if s.phase matches .first ∧ x.1.prep = [] ∧ x.1.online = [] then
      (fun s => ({ D.act (fun _ => .quiet) s.T s.key none with mute := D.late }, { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n })) <$>
        ((G.members D.committee).sort (· ≤ ·)).head?.elim (pure { s with key := ⟨0, 0, D.committee + 1, 0, 0⟩ }) fun i => FaithfulState.keygenRuns D i D.runs s
    else s.answer D x.2
  apart x s := by
    split_ifs with h
    · refine calls_none (fun z => decide_eq_false ?_) _
      rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds, h.2.1, h.2.2]
    · exact calls_via_zero (fun z => show Law.Calls (fun y => decide (x.1.Holds y)) (.ask (Move.online (.ora z)) .ret) 0 from
        ⟨by show (decide (x.1.Holds (Move.online (.ora z)))).toNat ≤ 0; rw [decide_eq_false (show ¬ x.1.Holds (Move.online (.ora z)) from id)]; rfl,
          fun _ => trivial⟩) _

/-- Beside these cheaters, with no party named as late and sessions of six rounds, once a key generation has ended well, an honest party has reported its key, and no finding
blames a party, names a pair or a misfit unless an honest party refused a task or a session, but for the error of the
check. -/
def NoFinding : Prop := ∀ (G : Setup) (D : Driver G) n, G.Ok → D.late = ∅ → D.fast = false → (game fun (y : RunSummary G) s => pure (decide (y.1.committee = D.committee ∧
  ((¬ ∃ j, (j, y.1) ∈ s.reports) ∨ y.2.2.2 ⊆ G.corrupt ∧ ∃ x ∈ y.2.2.1, x.2.Nonempty)))).chance ((faithful D n).withCoordinator n) ≤ checkError G
end MoulinHelped.Live
