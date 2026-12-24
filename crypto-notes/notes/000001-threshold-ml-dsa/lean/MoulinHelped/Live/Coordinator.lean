import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Model.Coordinator
/-! # Liveness of helped Moulin: a coordinator that keeps what it sees

A copy of the honest coordinator of Model/Coordinator. It makes the same moves in the same order, tells the cheaters
at each round outside a short session the command that it handed the honest parties, and keeps, for each session that ran to its end, the
batch's rounds, the session's tries and message, and each round that it saw: the messages of all parties, the reply
that it formed, and the polynomials of the lists. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}

/-- The command that the honest parties got in a round. -/
inductive Command (G : Setup) | start (t : Task G) | reply | stop | next | sign (ts : List ℕ) (m : Bytes)
/-- What the cheaters see: the coordinator's runs, the view and the command. -/
abbrev Question (G : Setup) := CoordRuns G × View G × Option (Command G)
/-- Programs of the coordinator, as in Model/Coordinator. Each definition below with a name from that file repeats it, and
keeps what it saw. -/
abbrev Recording (G : Setup) := StateT (CoordRuns G) (Prog (Move G ⊕ Question G) (Two Move.Reply fun _ => CorruptReply G))
def Recording.move (x : Move G) : Recording G x.Reply := fun s => (·, s) <$> call (Sum.inl x)
def Recording.askCorrupt (v : View G) (c : Option (Command G)) : Recording G (CorruptReply G) := fun s => (·, s) <$> call (Sum.inr (s, v, c))
def Recording.drawn (p : PMF β) : Recording G β := fun s => (·, s) <$> sample p
def Recording.oracles (p : X β) : Recording G β := fun s => (·, s) <$> p.via fun z => call (Sum.inl (.online (.ora z)))
variable (t : Task G)
def Recording.gather (v : View G) (cmd : Option (Command G)) (opens : Bool) (x : Party G → Recording G (Response G)) :
    Recording G (CorruptReply G × (Party G → Response G) × (Party G → ℕ × ℕ)) := do
  let y ← each G.n fun j => if j ∈ t.parties \ G.corrupt then do
      let c := ((← move .look).2, (← move (.online .look)).2.1.length); let w ← x j
      let c' := ((← move .look).2, (← move (.online .look)).2.1.length)
      modify fun s => { s with prep := s.prep ++ List.Ico c.1 c'.1, online := s.online ++ List.Ico c.2 c'.2 }
      pure (w, c)
    else pure (.quiet, 0)
  let a ← askCorrupt { v with said := fun j => (y j).1 } cmd
  modify fun s => { s with missed := s.missed ∪ a.mute ∪ {j ∈ t.parties | opens ∧ (y j).1 matches .quiet} }
  pure (a, fun j => if j ∈ a.mute then .quiet else if j ∈ G.corrupt then a.said j else (y j).1, fun j => (y j).2)
variable (h : RoundLog G)
def Recording.discloseAndReplay (c : Party G → ℕ) : Recording G (Finding G) := do
  let (_, w, _) ← gather t {} (some .stop) false fun j => move (.abort (c j))
  let y := sortMessages t w (· matches .disclosed ..)
  if y.Nonempty then return y
  let o (i : Party G) : PartyState G := match w i with
    | .disclosed k d => ⟨k, h.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0, d⟩
    | _ => ⟨0, 0, 0⟩
  let share (i j : Party G) := j ∈ t.parties.erase i ∧ (i ∈ t.dealers ∨ j ∈ t.dealers ∨ t.slots ≠ 0)
  let names := t.sortedParties.filter fun i => i ∈ G.corrupt ∧ ((∃ j, share i j ∧ (o i).streams j ≠ h.streams i j) ∨
    i ∈ t.rounders ∧ ∃ c < t.candidates, (o i).dither c ≠ h.dither i c)
  let pairs := (t.sortedParties.product t.sortedParties).filterMap fun (i, j) =>
    if i < j ∧ share i j ∧ (o i).streams j ≠ ((o j).streams i).swap then some {i, j} else none
  if names ≠ [] ∨ pairs ≠ [] then return { blamed := names, disputes := pairs }
  let differs (i : Party G) := (List.zipWith (fun s y => s.body (o i) ≠ y.1 i)
    (replayed (t.plan.party t i) (h.rounds.map (·.2.broadcast))) h.rounds).tail.findIdx id
  pure { blamed := t.sortedParties.filter fun i => differs i + 1 < h.rounds.length ∧ ∀ j ∈ t.parties, differs i ≤ differs j }
def Recording.beforeCommit (key : KeyInfo) : PreCommit G (PrepResult G) → RoundLog G → View G → (Party G → ℕ) → Recording G (Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ))
  | .send _ k, h, v, c => do
    let n := h.rounds.length
    let (a, w, at') ← gather t v (some (if n = 0 then .start t else .reply)) (n = 0) fun j =>
      if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j))
    let y := sortMessages t w (· matches .sent _); let b (j : Party G) := (w j).body; let c := if n = 0 then (at' · |>.1) else c
    if y.Nonempty then return .inl y
    let h : RoundLog G ← if n = 1 then drawn ((fun d => { h with streams := a.streams, dither := fun i => nth (d i) }) <$>
      each G.n fun _ => each 64 fun _ => dither t.roundingRow) else pure h
    let r : Broadcast G ← if t.slots ≠ 0 ∧ n = 6 then (fun A => { word := h.word t A }) <$> oracles (call (Ora.a key.rho))
      else if t.slots ≠ 0 ∧ 3 ≤ n then pure { word := if n = 10 then h.clear t b else 0 } else match n with
      | 0 => pure { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }
      | 2 => drawn do
        let u ← given (unif (Finset (Fin 64))) fun u => #u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates
        let g ← unif (Fin 40 → Fin 90112 → Bool)
        pure { audited := u.image (·.val), rows := fun i n => g (.ofNat 40 i) (.ofNat 90112 n) }
      | 3 => (fun A => { word := ofQ fun k => nth (imageOf A (after (2816 * candidateOf t v.broadcast (k / 1536)) (h.roundingSum t))) (k % 1536) }) <$>
          oracles (call (Ora.a key.rho))
      | _ => pure {}
    let v' := { formReply t false a b r with dither := fun i => if i ∈ G.corrupt then h.dither i else 0 }
    let v' := if t.slots = 0 then v' else { v' with priv := fun j => { v'.priv j with received := fun d _ => h.gives t (n + 1) b d j } }
    let h' := { h with rounds := h.rounds ++ [(b, v')] }
    if n = 3 ∧ (h.audit t v.broadcast b).1 ≠ [] then return .inl { blamed := (h.audit t v.broadcast b).1 }
    if n = 3 ∧ ¬ (h.audit t v.broadcast b).2 ∨ n = 2 ∧ ¬ h.SquaresOk t b then .inl <$> discloseAndReplay t h' c else beforeCommit key (k v'.broadcast v'.broadcast.list) h' v' c
  | .done κ, h, _, c => pure (.inr (κ, h, c))
  | _, h, _, c => .inl <$> discloseAndReplay t h c

/-- A round after the commit point: the messages, the reply, and the polynomials through the lists. -/
structure RoundSeen (G : Setup) where (messages : Party G → Message G) (view : View G) (fitted : Option (ℕ → Vals))
def Recording.afterCommit (i : Party G) (S : Finset (Party G)) : PostCommit G β → View G → Option (Command G) → (Party G → Recording G (Response G)) → (new opens : Bool) →
    (Party G → ℕ) → Option Vals → Recording G (Finding G ⊕ Option β × (Party G → ℕ) × List (RoundSeen G))
  | .ask z k, v, cmd, x, new, opens, c, due => do
    let y ← oracles (State.serve GameState.init.2 ⟨i, ⟨t, []⟩, 0, [], none, none⟩ z); afterCommit i S (k y.1) v cmd x new opens c due
  | .send s k, v, cmd, x, new, opens, c, due => do
    let (a, w, at') ← gather t v cmd opens x
    let y := sortMessages t w (· matches .sent _) S; let b (j : Party G) := (w j).body; let c := if new then (at' · |>.2) else c
    if y.Nonempty then return .inl y
    let points (j : Party G) := if s.spread ∨ s.echo = ∅ then (b j).toCoordinator else (b j).entry j
    let names := t.sortedParties.filter fun j => ∃ d ∈ due, points j ≠ codeword t.f d (G.point j)
    if names ≠ [] then return .inl { blamed := names }
    let some f := if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f points else some 0 | return .inl { misfit := points }
    if s.echo = ∅ then return .inr (none, c, [⟨b, v, some f⟩])
    let v' := formReply t s.spread a b {}
    let r ← afterCommit i S (k v'.broadcast (if s.spread then (v'.priv i).received false else v'.broadcast.list)) v' (some .next)
      (fun j => move (.online (.next (c j) v'.broadcast (v'.priv j)))) false false c (if s.spread then f 0 else none)
    pure (r.map id fun q => (q.1, q.2.1, ⟨b, v', if s.lists then some f else none⟩ :: q.2.2))
  | p, v, cmd, x, _, _, c, _ => do
    let (_, w, _) ← gather t v cmd false x
    let z := if p matches .done _ then sortMessages (t.among (t.parties \ t.signers)) w (· matches .sent _) S else {}
    let y := { z with disputes := (sortMessages t w (fun _ => True) S).disputes }
    pure (if y.Nonempty then .inl y else .inr (match p with | .done b => b | _ => none, c, [⟨fun j => (w j).body, v, none⟩]))
/-- A round keeps the vectors that were named for it and, as its polynomial, the coordinator's own term on the shares hub. -/
def Recording.fastSession (i : Party G) (S : Finset (Party G)) (hub : OutputShares) : PostCommit G β → View G → (Party G → Recording G (Response G)) → (new : Bool) →
    (Party G → ℕ) → (named : Party G → Vals) → Recording G (Option (Finding G) × List (RoundSeen G))
  | .ask z k, v, x, new, c, named => do
    let y ← oracles (State.serve GameState.init.2 ⟨i, ⟨t, []⟩, 0, [], none, none⟩ z); fastSession i S hub (k y.1) v x new c named
  | .send s k, v, x, new, c, named => do
    let (a, w, at') ← gather (t.among t.signers) v none new x
    let y := sortMessages (t.among t.signers) w (· matches .sent _) S; let c := if new then (at' · |>.2) else c
    if y.Nonempty then return (some y, [])
    let seen (r : Broadcast G) : RoundSeen G :=
      ⟨fun j => (w j).body, { broadcast := r, priv := fun j => ⟨fun _ => none, fun _ _ => named j, ∅⟩ }, some fun _ => (s.body hub).sum⟩
    if s.step matches .release _ then return (none, [seen {}])
    let r : Broadcast G := { sum := a.sum }
    let q ← fastSession i S hub (k r 0) { broadcast := r } (fun j => move (.online (.fastNext (c j) r (a.plus j)))) false c a.plus
    pure (q.1, seen r :: q.2)
  | _, v, x, _, _, _ => do
    let (_, w, _) ← gather (t.among t.signers) v none false x
    let y := sortMessages (t.among t.signers) w (fun _ => True) S
    pure (if y.disputes ≠ [] then some { disputes := y.disputes } else none, [])

/-- A batch: its task, its rounds before the commit point, the rounds that open the masked key, and the revealed values. -/
structure BatchRecord (G : Setup) where (task : Task G) (rounds : RoundLog G) (opening : List (RoundSeen G)) (revealed : ℕ → Option (ℕ → Moulin.Fp))
/-- What the coordinator holds for short sessions: the sum of the helpers' deposits, which came in the last round of the opening. -/
def BatchRecord.hub (b : BatchRecord G) : OutputShares := let t := b.task.afterCommit
  fun x => if x = .part then ∑ j ∈ t.parties \ t.signers, b.opening.getLast?.elim 0 fun y => (y.messages j).sum else 0
/-- A session that ran to its end: its batch, the parties' runs, the attempts, the message, the ready batch, the rounds and the kind. -/
structure SessionRecord (G : Setup) where
  (batch : BatchRecord G) (runs : Party G → ℕ) (attempts : List ℕ) (msg : Bytes) (ready : ReadyBatch) (seen : List (RoundSeen G))
  (fast : Bool)
def Recording.sessions (br : BatchRecord G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) : ℕ → ReadyBatch → Bool → Recording G ((Option (Finding G) × Bool) × List (SessionRecord G))
  | 0, _, signed => pure ((none, signed), [])
  | n + 1, p, signed => do
    let a ← askCorrupt {} none
    let some (ts, m) := a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none | pure ((none, signed), [])
    match ← (if a.fast then (fun r => r.1.elim (.inr (none, c, r.2)) .inl) <$>
        fastSession t i S br.hub (fastSigning t i p ts m) {} (fun j => move (.online (.fastSign (c j) ts m (a.plus j)))) true c a.plus
      else afterCommit t i S (signing t i p ts m) {} (some (.sign ts m)) (fun j => move (.online (.sign (c j) ts m))) true true c none) with
    | .inl y => pure ((y, signed), [])
    | .inr r => do
      let s ← askCorrupt {} none
      let q ← sessions br i S c n { p with image := fun τ => if τ ∈ ts then none else p.image τ } (signed ∨ s.signed)
      pure (q.1, ⟨br, c, ts, m, p, r.2.2, a.fast⟩ :: q.2)
def Recording.batch (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) : Recording G ((Option (Finding G) × Bool) × List (SessionRecord G)) := do
  let t : Task G := .batch S.toFinset key K
  let y ← beforeCommit t key (t.plan.party t i) {} {} 0
  let .inr (κ, h, c) := y | pure ((y.getLeft?, false), [])
  let v := h.rounds.getLast?.elim {} (·.2); let word := h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  match ← afterCommit t.afterCommit i t.parties (openMaskedKey t.afterCommit i key word κ.revealed) v (some .reply) (fun j => move (.reply (c j) v.broadcast (v.priv j))) true false c none with
  | .inr (some p, c, l) => sessions t.afterCommit ⟨t, h, l, κ.revealed⟩ i t.parties c n p false
  | y => pure ((y.getLeft?, false), [])
def Recording.lifetime (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Recording G ((Selector G × List (List (Party G) × Finding G)) × List (SessionRecord G))
  | 0, p => pure ((p, []), [])
  | n + 1, p => do
    let a ← askCorrupt {} none
    let (p, some (i :: W)) := p.pick key.committee a.search | pure ((p, []), [])
    let (S, k, w) := p.widen key.committee (i :: W)
    let ((y, signed), l₀) ← batch S i key ⟨if p.failed then 4 else K, k, w, chosenSigners key.committee (i :: W) a.signers⟩ n
    let p := if signed then { p with failed := false } else p
    let ((p', l), l₁) ← lifetime key K n (y.elim p (p.note key.committee (i :: W)))
    pure ((p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l), l₀ ++ l₁)

/-- Cheaters that also see the command. -/
structure Cheaters (G : Setup) where
  (σ : Type) (first : σ) (act : Question G → σ → Prog (Move G) Move.Reply (CorruptReply G × σ))
  (apart : ∀ x s, Law.Calls (fun z => decide (x.1.Holds z)) (act x s) 0)
/-- Cheaters of Model/Coordinator ignore the command. -/
def _root_.MoulinHelped.Cheaters.lift (B : MoulinHelped.Cheaters G) : Cheaters G := ⟨B.σ, B.first, fun x => B.act (x.1, x.2.1), fun x => B.apart (x.1, x.2.1)⟩
/-- The coordinator with the cheaters, which also gives its records. -/
def Cheaters.withCoordinator (B : Cheaters G) (n : ℕ) : Adversary G (RunSummary G × List (SessionRecord G)) := fun _ =>
  let p : Recording G _ := do let a ← Recording.askCorrupt {} none; pure (a.key, ← Recording.lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) <$>
    (p.run {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first
/-- The coordinator's memory at the start, where the first answer names the parties that are late. -/
def startFrom (a : CorruptReply G) : Selector G := { queue := a.mute.sort (· ≤ ·) }
end MoulinHelped.Live
