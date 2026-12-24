import MoulinHelped.Model.Claims
import MoulinHelped.Model.Selection
/-! # An honest coordinator, and the claims on identifiable abort

The coordinator is that of majority Moulin. It also collects the deposits and runs fast sessions. The cheaters pick the signers within the chosen set and the
kind of each session, where the specification has rules for both. The cheaters name each sum
of a fast session, so a false value there is no failure and gives no finding. Only silence, malformed messages and
complaints count. -/
open Common Moulin MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β σ : Type}

/-- The numbers of the coordinator's runs, and the parties that missed a deadline or refused. -/
structure CoordRuns (G : Setup) where (prep online : List ℕ := []) (missed : Finset (Party G) := ∅)
/-- What the cheaters see: the reply, what honest parties said to it, and the dithers of corrupt parties. -/
structure View (G : Setup) where
  (broadcast : Broadcast G := {}) (priv : Party G → Private G := fun _ => ⟨fun _ => none, 0, ∅⟩)
  (said : Party G → Response G := fun _ => .quiet) (dither : Party G → ℕ → Pair := 0)
/-- What they answer: the messages of corrupt parties, false tags, the parties that miss the deadline, streams, and their
choices. -/
structure CorruptReply (G : Setup) where
  (said : Party G → Response G) (spoil : Party G → Finset (Party G)) (mute : Finset (Party G))
  (streams : Party G → Party G → PairStreams × PairStreams) (key : KeyInfo) (attempts : ℕ) (request : Option (List ℕ × Bytes)) (signed : Bool) (search : Search G)
  (signers : Finset (Party G) := ∅) (fast : Bool := false) (sum : Vals := 0) (plus : Party G → Vals := 0)
/-- The code of the honest coordinator: it makes moves of the game and hears the cheaters. -/
abbrev Coordinator (G : Setup) := StateT (CoordRuns G) (Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G))
/-- A move of the game. -/
def move (x : Move G) : Coordinator G x.Reply := fun s => (·, s) <$> call (Sum.inl x)
/-- Shows the cheaters a view and gets their answer. -/
def askCorrupt (v : View G) : Coordinator G (CorruptReply G) := fun s => (·, s) <$> call (Sum.inr (s, v))
/-- A random draw. -/
def drawn (p : PMF β) : Coordinator G β := fun s => (·, s) <$> sample p
/-- Oracle code, run through the game's oracle moves. -/
def oracles (p : X β) : Coordinator G β := fun s => (·, s) <$> p.via fun z => call (Sum.inl (.online (.ora z)))
variable (t : Task G)
/-- Makes the move x j at each honest party j, and gathers the responses of all parties. If opens is set, a party that
refuses counts as one that missed. -/
def gather (v : View G) (opens : Bool) (x : Party G → Coordinator G (Response G)) : Coordinator G (CorruptReply G × (Party G → Response G) × (Party G → ℕ × ℕ)) := do
  let y ← each G.n fun j => if j ∈ t.parties \ G.corrupt then do
      let c := ((← move .look).2, (← move (.online .look)).2.1.length); let w ← x j
      let c' := ((← move .look).2, (← move (.online .look)).2.1.length)
      modify fun s => { s with prep := s.prep ++ List.Ico c.1 c'.1, online := s.online ++ List.Ico c.2 c'.2 }
      pure (w, c)
    else pure (.quiet, 0)
  let a ← askCorrupt { v with said := fun j => (y j).1 }
  modify fun s => { s with missed := s.missed ∪ a.mute ∪ {j ∈ t.parties | opens ∧ (y j).1 matches .quiet} }
  pure (a, fun j => if j ∈ a.mute then .quiet else if j ∈ G.corrupt then a.said j else (y j).1, fun j => (y j).2)
/-- The parties of the task, in order. -/
def Task.sortedParties : List (Party G) := t.parties.sort (· ≤ ·)
/-- The batch as a round that the parties s alone send. -/
def Task.among (s : Finset (Party G)) : Task G := match t with | .batch _ key K => .batch s key K | t => t
/-- Sorts responses into silent parties, dispute pairs from complaints, and parties blamed for a response of the wrong
kind. -/
def sortMessages (w : Party G → Response G) (due : Response G → Prop) (S : Finset (Party G) := t.parties) : Finding G where
  silent := t.sortedParties.filter (w · matches .quiet)
  disputes := t.sortedParties.filterMap fun j => match w j with | .complaint i => if i ∈ S.erase j then some {j, i} else none | _ => none
  blamed := t.sortedParties.filter fun j => ¬ (due (w j) ∨ w j matches .quiet ∨ ∃ i ∈ S.erase j, w j = .complaint i)
/-- The message, if the party sent one. -/
def Response.body : Response G → Message G | .sent b => b | _ => {}
/-- The reply for the messages b, with the further broadcast fields r. -/
def formReply (spread : Bool) (a : CorruptReply G) (b : Party G → Message G) (r : Broadcast G) : View G where
  broadcast := { r with sum := ∑ j ∈ if t.slots = 0 then t.dealers.toFinset else t.parties, (b j).sum, list := fun j => if j ∈ t.parties ∧ ¬ spread then (b j).entry j else 0 }
  priv j := ⟨fun i => if i ∈ G.corrupt then a.streams j i else none, fun k i => if spread then codeword t.f (b i).toCoordinator (G.point j) else (b i).deal k j,
       {i ∈ G.corrupt | j ∈ a.spoil i}⟩

/-- The rounds so far, oldest first, with what corrupt parties committed to. -/
structure RoundLog (G : Setup) where
  (rounds : List ((Party G → Message G) × View G) := []) (streams : Party G → Party G → PairStreams × PairStreams := 0) (dither : Party G → ℕ → Pair := 0)
variable (h : RoundLog G)
/-- The sum of the rounding messages. -/
def RoundLog.roundingSum (n : ℕ) : Fq := ∑ i ∈ t.rounders, h.rounds[2]?.elim 0 fun y => ((y.1 i).toCoordinator n).2
/-- The audit on the messages b: parties whose disclosed dither differs from the committed one, and whether the 40 subset
sums fit and are small. -/
def RoundLog.audit (r : Broadcast G) (b : Party G → Message G) : List (Party G) × Prop :=
  let on (g : ℕ) (x : ℕ → ℤ) := ∑ n ∈ range (2816 * t.audits) with r.rows g n, x (2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816)
  let xi (n : ℕ) : ℤ := ∑ i ∈ t.rounders, flat (((b i).seeds (n / 2816)).getD 0) (n % 2816)
  (t.sortedParties.filter fun i => i ∈ t.rounders ∩ G.corrupt ∧ ∃ c ∈ r.audited, (b i).seeds c ≠ h.dither i c,
    ∃ c ∈ fit G.point t.holders t.f fun i => (b i).toCoordinator, ∀ g < 40,
      let left := (((Moulin.P : ℤ) * (on g (fun n => (h.roundingSum t n).val) + (c 0 g).2.val) - q * (c 0 g).1.val - on g xi : ℤ) : ZMod (Moulin.P * q)).valMinAbs
      500 * left ^ 2 ≤ 8027 * (2816 * t.audits * #t.rounders) * Moulin.P ^ 2)
/-- In a packed batch, slot s of opening j in round n. -/
def RoundLog.read (n : ℕ) (b : Party G → Message G) (j s : ℕ) : Fp := (through G.point t.parties (fun i => (b i).covered) (Packed.slotAt s) j).1 +
  if s = 0 then 0 else (Packed.outputs t (fun i g => h.rounds[1]?.elim 0 fun y => (y.1 i).toCoordinator ((t.slots - 1) * g + s - 1))
    (Packed.coverOf t (h.rounds[2]?.elim {} (·.2.broadcast)) n j)).1
/-- Party j's point of a polynomial that the coordinator gives back, with the values y in its slots and 0 at f parties. -/
def givenPoint (d : Bool) (n : ℕ) (y : ℕ → Fp) (g : ℕ) (j : Party G) : Fp := let Z := (((Packed.dealtTo t d).rotate g).take t.f).toFinset
  (through (Sum.elim Packed.slotAt G.point) ((range n).disjSum Z) (Sum.elim (fun s => ((y s, 0) : Twin)) 0) (G.point j)).1
/-- What the reply to round n hands party j in deal d. -/
def RoundLog.gives (n : ℕ) (b : Party G → Message G) (d : Bool) (j : Party G) : Vals := let v := h.read t n b; let c := Packed.polysPerUnit t
  if n = 2 then Packed.outputs t fun i => (b i).deal d j else ofP fun g =>
    if d then givenPoint t d 1 (fun _ => v (g / t.slots) (g % t.slots)) g j else givenPoint t d t.slots (fun s => match n with
      | 3 => if g < Packed.roots t then sqrtLow (v g s) else (sqrtLow (v (g - Packed.roots t) s))⁻¹
      | 5 => if g < Packed.polysPerVector t then Packed.mix (fun p => v (g - g % c + p % c) (p / c)) (c * s + g % c) else v g s
      | 6 => v (Packed.polysPerVector t + g) s | _ => v g s) g j
/-- Each opened square is a nonzero square. -/
def RoundLog.SquaresOk (b : Party G → Message G) : Prop := ∀ g < Packed.roots t, ∀ s < t.slots, h.read t 3 b g s ≠ 0 ∧ IsSquare (h.read t 3 b g s)
/-- The public part of w for each attempt of a packed batch. -/
def RoundLog.word (A : Mat) : Vals := let c := Packed.polysPerUnit t; ofQ fun x => let τ := x / 1536
  let y (g : ℕ) := h.read t 6 (h.rounds[5]?.elim (fun _ => {}) (·.1)) (c * (11 * τ + g / 256) + g % 256 % c) (g % 256 / c)
  nth (imageOf A (after (2816 * candidateOf t (h.rounds[2]?.elim {} (·.2.broadcast)) τ) (h.roundingSum t)) + Common.image A (rounded t y 0)) (x % 1536)
/-- The values that round 11 reveals. -/
def RoundLog.clear (b : Party G → Message G) : Vals := ofP fun x => h.read t 11 b (x / t.slots) (x % t.slots)
/-- The messages that the steps p send on the replies l. -/
def replayed : PreCommit G β → List (Broadcast G) → List (Outgoing G (PartyState G))
  | .send s k, r :: l => s :: replayed (k r r.list) l
  | _, _ => []
/-- After a failed test before the commit point all parties disclose. The coordinator blames a broken commitment, pairs
parties whose keys differ, and else replays all parties and blames those whose messages deviate first. -/
def RoundLog.discloseAndReplay (c : Party G → ℕ) : Coordinator G (Finding G) := do
  let (_, w, _) ← gather t {} false fun j => move (.abort (c j))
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
/-- The coordinator's side up to the commit point. -/
def coordBeforeCommit (key : KeyInfo) : PreCommit G (PrepResult G) → RoundLog G → View G → (Party G → ℕ) → Coordinator G (Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ))
  | .send _ k, h, v, c => do
    let n := h.rounds.length
    let (a, w, at') ← gather t v (n = 0) fun j => if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j))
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
    if n = 3 ∧ ¬ (h.audit t v.broadcast b).2 ∨ n = 2 ∧ ¬ h.SquaresOk t b then .inl <$> h'.discloseAndReplay t c else coordBeforeCommit key (k v'.broadcast v'.broadcast.list) h' v' c
  | .done κ, h, _, c => pure (.inr (κ, h, c))
  | _, h, _, c => .inl <$> h.discloseAndReplay t c

/-- The coordinator's side after it. Nothing is disclosed: blame comes from complaints, wrong codeword symbols and points
that do not fit. -/
def coordAfterCommit (i : Party G) (S : Finset (Party G)) : PostCommit G β → View G → (Party G → Coordinator G (Response G)) → (new opens : Bool) → (Party G → ℕ) → Option Vals →
    Coordinator G (Finding G ⊕ Option β × (Party G → ℕ))
  | .ask z k, v, x, new, opens, c, due => do
    let y ← oracles (State.serve GameState.init.2 ⟨i, ⟨t, []⟩, 0, [], none, none⟩ z); coordAfterCommit i S (k y.1) v x new opens c due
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
    coordAfterCommit i S (k v.broadcast (if s.spread then (v.priv i).received false else v.broadcast.list)) v (fun j => move (.online (.next (c j) v.broadcast (v.priv j))))
      false false c (if s.spread then f 0 else none)
  | p, v, x, _, _, c, _ => do
    let (_, w, _) ← gather t v false x
    let z := if p matches .done _ then sortMessages (t.among (t.parties \ t.signers)) w (· matches .sent _) S else {}
    let y := { z with disputes := (sortMessages t w (fun _ => True) S).disputes }
    pure (if y.Nonempty then .inl y else .inr (match p with | .done b => b | _ => none, c))
/-- The coordinator's side of a fast session. -/
def fastSession (i : Party G) (S : Finset (Party G)) : PostCommit G β → View G → (Party G → Coordinator G (Response G)) → (new : Bool) → (Party G → ℕ) →
    Coordinator G (Option (Finding G))
  | .ask z k, v, x, new, c => do
    let y ← oracles (State.serve GameState.init.2 ⟨i, ⟨t, []⟩, 0, [], none, none⟩ z); fastSession i S (k y.1) v x new c
  | .send s k, v, x, new, c => do
    let (a, w, at') ← gather (t.among t.signers) v new x
    let y := sortMessages (t.among t.signers) w (· matches .sent _) S; let c := if new then (at' · |>.2) else c
    if y.Nonempty then return some y
    if s.step matches .release _ then return none
    let r : Broadcast G := { sum := a.sum }
    fastSession i S (k r 0) { broadcast := r } (fun j => move (.online (.fastNext (c j) r (a.plus j)))) false c
  | _, v, x, _, _ => do
    let (_, w, _) ← gather (t.among t.signers) v false x
    let y := sortMessages (t.among t.signers) w (fun _ => True) S
    pure (if y.disputes ≠ [] then some { disputes := y.disputes } else none)
/-- At most n signing sessions on a ready batch. It gives the finding of the session that fails, and whether the cheaters report that one signed. -/
def signingSessions (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) : ℕ → ReadyBatch → Bool → Coordinator G (Option (Finding G) × Bool)
  | 0, _, signed => pure (none, signed)
  | n + 1, p, signed => do
    let a ← askCorrupt {}
    let some (ts, m) := a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none | pure (none, signed)
    match ← (if a.fast then (·.elim (.inr (none, c)) .inl) <$>
        fastSession t i S (fastSigning t i p ts m) {} (fun j => move (.online (.fastSign (c j) ts m (a.plus j)))) true c
      else coordAfterCommit t i S (signing t i p ts m) {} (fun j => move (.online (.sign (c j) ts m))) true true c none) with
    | .inl y => pure (y, signed)
    | .inr _ => signingSessions i S c n { p with image := fun τ => if τ ∈ ts then none else p.image τ } (signed ∨ (← askCorrupt {}).signed)
/-- One batch with its sessions. -/
def batch (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) : Coordinator G (Option (Finding G) × Bool) := do
  let t : Task G := .batch S.toFinset key K
  let y ← coordBeforeCommit t key (t.plan.party t i) {} {} 0
  let .inr (κ, h, c) := y | pure (y.getLeft?, false)
  let v := h.rounds.getLast?.elim {} (·.2); let word := h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  match ← coordAfterCommit t.afterCommit i t.parties (openMaskedKey t.afterCommit i key word κ.revealed) v (fun j => move (.reply (c j) v.broadcast (v.priv j))) true false c none with
  | .inr (some p, c) => signingSessions t.afterCommit i t.parties c n p false
  | y => pure (y.getLeft?, false)
/-- At most n batches under one selector, each packed where widen allows it, so a coordinator that never packs is this one only if f is below 3 or the committee
has at most 2 f + 2 members. It gives the selector and each failed set with its finding. -/
def lifetime (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Coordinator G (Selector G × List (List (Party G) × Finding G))
  | 0, p => pure (p, [])
  | n + 1, p => do
    let a ← askCorrupt {}
    let (p, some (i :: W)) := p.pick key.committee a.search | pure (p, [])
    let (S, k, w) := p.widen key.committee (i :: W)
    let (y, signed) ← batch S i key ⟨if p.failed then 4 else K, k, w, chosenSigners key.committee (i :: W) a.signers⟩ n
    let p := if signed then { p with failed := false } else p
    let (p', l) ← lifetime key K n (y.elim p (p.note key.committee (i :: W)))
    pure (p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l)

/-- The move x would move a run of the coordinator. -/
def CoordRuns.Holds (s : CoordRuns G) : Move G → Prop
  | .reply c .. | .abort c => c ∈ s.prep
  | .online (.next c ..) | .online (.sign c ..) | .online (.fastSign c ..) | .online (.fastNext c ..) => c ∈ s.online
  | _ => False
/-- The cheaters answer with a state of their own, by programs that leave the coordinator's runs alone. -/
structure Cheaters (G : Setup) where
  (σ : Type) (first : σ) (act : CoordRuns G × View G → σ → Prog (Move G) Move.Reply (CorruptReply G × σ))
  (apart : ∀ x s, Law.Calls (fun z => decide (x.1.Holds z)) (act x s) 0)
/-- The key, the selector, the failed sets with their findings, and the parties that missed. -/
abbrev RunSummary (G : Setup) := KeyInfo × Selector G × List (List (Party G) × Finding G) × Finset (Party G)
/-- The coordinator with the cheaters, as an adversary of the game, for at most n batches. -/
def Cheaters.withCoordinator (B : Cheaters G) (n : ℕ) : Adversary G (RunSummary G) := fun _ =>
  let p : Coordinator G _ := do let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) <$>
    (p.run {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first
/-- The chance that bad holds for a key that an honest party has reported. -/
def odds (B : Cheaters G) (n : ℕ) (bad : RunSummary G → Prop) : ℝ :=
  (game fun y s => pure (decide (bad y ∧ ∃ j, (j, y.1) ∈ s.reports))).chance (B.withCoordinator n)
/-- The error term of the claims on blame. -/
def blameError (G : Setup) : ℝ := 2 * checkError G + G.maxKeys / 2 ^ 146
/-- No honest party is blamed, no two honest parties form a pair, and each finding is sound. -/
def NoHonestBlamed : Prop := ∀ (G : Setup) (B : Cheaters G) n, G.Ok → odds B n (fun (key, p, l, missed) => (∃ i ∈ p.blamed, i ∉ G.corrupt) ∨
  (∃ e ∈ p.disputes, Disjoint e G.corrupt) ∨ ∃ y ∈ l, ¬ y.2.Sound key.committee G.corrupt (G.corrupt ∪ missed) y.1) ≤ blameError G
/-- Each failure gives a finding, but for rare honest failures of at most 2^-22.88 a batch. -/
def FailureGivesFinding : Prop := ∀ (G : Setup) (B : Cheaters G) n, G.Ok → odds B n (fun y => ∃ x ∈ y.2.2.1, ¬ x.2.Nonempty) ≤ blameError G + n / 2 ^ (22.88 : ℝ)
/-- With k ≤ N - max(T, 2 f + 1) parties that are corrupt or miss deadlines, at most maxFailures sets fail with a finding,
and the rule still gives a set. -/
def FailedSetsBounded : Prop := ∀ (G : Setup) (B : Cheaters G) n, G.Ok → odds B n (fun (key, p, l, missed) =>
  let K := (G.corrupt ∪ missed) ∩ G.members key.committee; let e := #(G.members key.committee) - G.minBatch key.committee
  K.card ≤ e ∧ (maxFailures (G.f key.committee) e K.card < l.countP (·.2.Nonempty) ∨ ∃ z, (p.pick key.committee z).2 = none)) ≤ blameError G
def Identification : Prop := NoHonestBlamed ∧ FailureGivesFinding ∧ FailedSetsBounded ∧ SelectionBound ∧ SelectionSound
end MoulinHelped
