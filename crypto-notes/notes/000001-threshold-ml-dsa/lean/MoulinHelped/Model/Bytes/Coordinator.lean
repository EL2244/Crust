import MoulinHelped.Model.Bytes.Game
import MoulinHelped.Model.Coordinator
/-! # The honest coordinator on bytes, and identifiable abort there

The coordinator writes tasks, replies and requests as bytes, tests forms, commitments and points, and replays a batch
from disclosed seeds and run keys through G. The cheaters see all bytes, write those of corrupt parties, say who
misses each deadline, and move no run of this coordinator. The coordinator starts one run at each honest party and
hears that run unchanged, so its links to honest parties are authenticated. -/
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Gains)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- A reply with its private parts, and what honest parties said to it. -/
structure View (G : Setup) where (common : Bytes := []) (own : Party G → Bytes := fun _ => []) (said : Party G → Option Bytes := fun _ => none)
/-- The messages of corrupt parties, the parties that miss the deadline, the report with its committee's hash, and the
choices. -/
structure CorruptReply (G : Setup) where
  (said : Party G → Bytes) (mute : Finset (Party G)) (key : KeyInfo) (committee name : Bytes) (attempts : ℕ)
  (request : Option (List ℕ × Bytes)) (signed : Bool) (search : Search G) (signers : Finset (Party G) := ∅) (fast : Bool := false)
  (sum : Vals := 0)
/-- The coordinator's links, and the parties that missed a deadline or refused a start or a request. -/
abbrev CoordRuns (G : Setup) := List ℕ × Finset (Party G)
/-- The call none gives the number of links, and a view gives the cheaters' answer. -/
abbrev Asks (G : Setup) : Option (CoordRuns G × View G) → Type | none => ℕ | some _ => CorruptReply G
/-- The code of the honest coordinator on bytes. -/
abbrev Coordinator (G : Setup) := StateT (CoordRuns G) (Prog (ByteMove G ⊕ Option (CoordRuns G × View G)) (Two ByteMove.Reply (Asks G)))
/-- A move on bytes. -/
def move (x : ByteMove G) : Coordinator G x.Reply := fun s => .ask (.inl x) fun y => .ret (y, s)
/-- Shows the cheaters a view and gets their answer. -/
def askCorrupt (v : View G) : Coordinator G (CorruptReply G) := fun s => .ask (.inr (some (s, v))) fun y => .ret (y, s)
/-- The number of links so far. -/
def count : Coordinator G ℕ := fun s => .ask (.inr none) fun y => .ret (y, s)
/-- Oracle code, run through the oracle moves. -/
def oracles (p : X β) : Coordinator G β := fun s => (·, s) <$> p.via fun z => .ask (.inl (.ora z)) .ret
/-- G under the label w. -/
def gAt (w : String) (y : List Bytes) : Coordinator G Stream := move (.fn (.g (label w) (encode y)))
/-- The hash under the label w. -/
def hashAt (w : String) (y : List Bytes) : Coordinator G Bytes := List.ofFn <$> move (.fn (.hash (encode (label w :: y))))
/-- Uniform bytes of the coordinator's own source. -/
def drawn (n : ℕ) : Coordinator G Bytes := fun s => (·, s) <$> fresh n
variable (l : Link G)
/-- Makes the move x j at each honest party j, and gathers the bytes of all parties. -/
def gather (v : View G) (opens : Bool) (x : Party G → ByteMove G) : Coordinator G ((Party G → Option Bytes) × (Party G → ℕ)) := do
  let y ← each G.n fun j => if j ∈ l.task.parties \ G.corrupt then do
      let c ← count
      let w : Option Bytes ← match x j with
        | .start i d => move (.start i d) | .reply e a b => move (.reply e a b) | .abort e => move (.abort e)
        | .sign e d => move (.sign e d) | _ => pure none
      let c' ← count
      modify fun s => (s.1 ++ List.Ico c c', s.2)
      pure (w, c)
    else pure (none, 0)
  let a ← askCorrupt { v with said := fun j => (y j).1 }
  modify fun s => (s.1, s.2 ∪ a.mute ∪ {j ∈ l.task.parties | opens ∧ (y j).1 = none})
  pure (fun j => if j ∈ a.mute then none else if j ∈ G.corrupt then a.said j else (y j).1, fun j => (y j).2)

/-- The form of party j's entry in a field. -/
def sentForm (j : Party G) (f : Field G) : List (Form × ℕ) := let t := l.task; let tags := (f.targets t j).map fun _ => ([], 32)
  if j ∉ f.senders t then [] else match f with
  | .nonces => [([], 64)] | .sum _ x | .toCoordinator _ x => [(x, 0)] | .batched _ x => ([x], 0) :: tags
  | .deal _ => (f.targets t j).map fun _ => f.piece t
  | .packed n => (packing t j n {}).map fun x => ([x.1], 0)
  | .octets _ => if l.n = 0 then .replicate t.candidates ([], 192) else if l.n = 1 then (t.partners j).map fun _ => ([], 192)
      else .replicate t.audits ([], 64)
  | _ => (f.entry t j, 0) :: tags
/-- A message cut into its fields. -/
abbrev Parts (G : Setup) := List (Field G × List Bytes)
/-- Parses party j's message, and fails if a length does not fit. -/
def parts (j : Party G) (d : Bytes) : Option (Parts G) := (cutBy (l.fields.flatMap (sentForm l j)) d).map fun p =>
  (l.fields.foldl (fun (o, p) f => let n := (sentForm l j f).length; (o ++ [(f, p.take n)], p.drop n)) ([], p)).1
/-- The party that a complaint of party j names. -/
def complainedOf (j : Party G) (d : Bytes) (S : List (Party G) := l.task.partyList) : Option (Party G) := (S.erase j).find? fun i => d = le 1 (l.task.number i)
/-- Sorts responses into silent parties, dispute pairs and parties blamed for a malformed message. -/
def sortMessages (w : Party G → Option Bytes) (fits : Party G → Bytes → Prop) (S : List (Party G) := l.task.partyList) : Finding G where
  silent := l.task.partyList.filter (w · = none)
  disputes := l.task.partyList.filterMap fun j => ((w j).bind (complainedOf l j · S)).map ({j, ·})
  blamed := l.task.partyList.filter fun j => ∃ d ∈ w j, complainedOf l j d S = none ∧ ¬ fits j d
/-- The bytes for the coordinator alone. -/
def Parts.octets (p : Parts G) : List Bytes := (p.find? (·.1 matches .octets _)).elim [] (·.2)
/-- The values of the first field for which q gives a form. -/
def Parts.values (p : Parts G) (q : Field G → Option Form) : Vals := (p.findSome? fun x => (q x.1).map (unpack · (x.2.headD []))).getD 0
/-- The values for the coordinator alone. -/
def Parts.toCoordinator (p : Parts G) : Vals := p.values fun | .toCoordinator _ f => some f | .batched _ x => some [x] | _ => none
/-- What the coordinator reads as values in party i's message before the commit point. -/
def Parts.body (t : Task G) (i : Party G) (p : Parts G) : Message G := match p.find? (·.1 matches .packed _) with
  | some (.packed 2, y) => { toCoordinator := unpack [(false, (t.slots - 1) * Packed.coverDealings t)] (y.getD 3 []), deal := fun d j => (List.zipWith (fun x y =>
      let l := toldAt t i x; fun g => if x.1 = d ∧ (j, g) ∈ l then unpack [(x.2.1, l.length)] y (l.idxOf (j, g)) else 0) (vectors t 2) y).sum }
  | some (.packed n, y) => { toCoordinator := p.toCoordinator, covered := unpack [(false, Packed.openedIn t n)] (y.headD []) }
  | _ => { toCoordinator := p.toCoordinator }
/-- The reply on the messages m. -/
def formReply (m : Party G → Parts G) (word : Bytes) (given : Bool → Party G → Vals := 0) : View G := let t := l.task; let at' (j : Party G) (n : ℕ) := (m j)[n]?.elim [] (·.2)
  { common := l.fields.zipIdx.flatMap fun (f, n) => match f with
      | .sum s x => pack x (s.map fun j => unpack x ((at' j n).headD [])).sum
      | .nonces | .list _ | .echo .. => (f.senders t).flatMap fun j => (at' j n).headD []
      | .word _ | .image _ | .clear _ => word | _ => []
    own := fun j => l.fields.zipIdx.flatMap fun (f, n) => (f.sources t j).flatMap fun i =>
      let k := (f.targets t i).idxOf j
      match f with
      | .deal _ => (at' i n).getD k [] | .echo .. => (at' i n).getD (k + 1) []
      | .packed e => (vectors t e).flatMap fun x => let g := gotAt t j e x; pack [(x.2.1, g.length)] fun y => given x.1 j (g.getD y 0)
      | .batched .. => pack (f.piece t).1 (codeword t.f (m i).toCoordinator (G.point j)) ++ (at' i n).getD (k + 1) [] | _ => [] }
/-- The coordinator follows a party's link after the reply v, without keys. In a fast session it does not follow the
guarded hash, and nothing reads its value there. -/
def taking (v : View G) : Coordinator G (Link G × Broadcast G × Cut G) := do
  let x := (l.cut v.common (v.own l.party)).getD ⟨[], []⟩
  let sid ← if l.n = 0 then hashAt "rid" (l.parts ++ l.task.partyList.map x.bytes) else pure l.sid
  let l := { l with sid := sid, n := l.n + 1, digest := ← hashAt "view" [if l.n = 0 then sid else l.digest, v.common] }
  let a ← if l.n = 3 then gAt "audit" [sid, x.word] else pure 0
  let r := l.common x ⟨fun _ => [], [], [], [], []⟩ a v.common
  pure ({ l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited }, r, x)

/-- The rounds so far, oldest first: the link before the reply, the messages, the reply, and the reply as values. -/
abbrev RoundLog (G : Setup) := List (Link G × (Party G → Parts G) × View G × Broadcast G)
variable (h : RoundLog G)
/-- The bytes that party i sent to the coordinator alone in round n. -/
def RoundLog.octets (n : ℕ) (i : Party G) : List Bytes := h[n]?.elim [] fun y => (y.2.1 i).octets
/-- Whether a disclosed seed of party i fails its commitment. -/
def RoundLog.fails (i : Party G) (seeds : List (ℕ × Bytes)) : Coordinator G Bool := seeds.anyM fun (c, x) => do
  let nonce := h[0]?.elim [] fun y => (y.2.1 i)[0]?.elim [] (·.2.headD [])
  pure ((← gAt "seed" [x, nonce, le 2 (l.task.number i), le 2 c]).read 0 192 ≠ (h.octets 0 i).getD c [])
/-- Recomputes dither number c of party i from its disclosed seed. -/
def dithers (i : Party G) (c : ℕ) (x : Bytes) : Coordinator G Pair := if l.ditherSalt = [] then pure 0 else
  (fun v => ditherOf l.task.roundingRow (nth v)) <$> each 8 fun j => gAt "dither" (x :: { l with party := i }.dither c ++ [le 2 j])
/-- What party i held, from its disclosed seeds and run keys. -/
def RoundLog.own (i : Party G) (seeds : List Bytes) (keys : Party G → Bytes) : Coordinator G (PartyState G) := do
  let arc (o a b : Party G) : Coordinator G PairStreams := (fun v u => v.getD (uses.idxOf u) 0) <$> uses.mapM fun u =>
    let one (q : Bool) : Coordinator G Stream := (l.streamId a b u q).input.elim (pure 0) fun y => gAt y.1 (keys o :: y.2)
    (fun s s' n => ((s.draw Moulin.P n : Fp), (s'.draw q n : Fq))) <$> one false <*> one true
  let arcs ← (l.task.partners i).mapM fun j => (fun x y => (j, x, y)) <$> arc j i j <*> arc j j i
  let d ← seeds.zipIdx.mapM fun (x, c) => dithers l i c x
  let handed := h.zipIdx.foldl (fun x (y, n) => let li := { y.1 with party := i }
    l.task.receives n x (li.received ((li.cut y.2.2.1.common (y.2.2.1.own i)).getD ⟨[], []⟩))) 0
  pure ⟨fun j => (arcs.lookup j).getD 0, handed, (d.getD · 0)⟩
/-- Disclosure and replay. -/
def RoundLog.discloseAndReplay (c : Party G → ℕ) : Coordinator G (Finding G) := do
  let t := l.task; let many (i : Party G) := if i ∈ t.rounders then t.candidates else 0
  let (w, _) ← gather l {} false fun j => .abort (c j)
  let y := sortMessages l w fun j d => d.length = 64 * (many j + (t.partners j).length)
  if y.Nonempty then return y
  let cut (i : Party G) := pieces (.replicate (many i + (t.partners i).length) 64) ((w i).getD [])
  let key (i j : Party G) := (cut i).getD (many i + (t.partners i).idxOf j) []
  let names ← t.partyList.filterM fun i => do
    let hashes ← (t.partners i).mapM fun j => (·.read 0 192) <$> gAt "key" (key i j :: l.sid :: ({ l with party := i }.ends j).map (le 2 ∘ t.number))
    pure ((← h.fails l i (((cut i).take (many i)).zipIdx.map .swap)) ∨ hashes ≠ h.octets 1 i)
  let pairs := (t.partyList.product t.partyList).filterMap fun (i, j) => if i < j ∧ j ∈ t.partners i ∧ key i j ≠ key j i then some {i, j} else none
  if names ≠ [] ∨ pairs ≠ [] then return { blamed := names, disputes := pairs }
  let own ← each G.n fun i => if i ∈ t.parties then h.own l i ((cut i).take (many i)) (key i) else pure ⟨0, 0, 0⟩
  let same (i : Party G) (b : Message G) (p : Parts G) : Prop := ∀ x ∈ p, match x.1 with
    | .sum _ f => x.2.take 1 ⊆ [pack f b.sum] | .toCoordinator _ f => x.2.take 1 ⊆ [pack f b.toCoordinator]
    | .deal d => x.2 ⊆ [] ∨ x.2 = (x.1.targets t i).map fun j => pack (dealForm t d) (b.deal d j)
    | .packed n => x.2 = (packing t i n b).map fun y => pack [y.1] y.2
    | .list _ | .echo .. => x.2.take 1 ⊆ [pack (x.1.entry t i) (b.entry i)] | _ => True
  let differs (i : Party G) := (List.zipWith (fun s y => ¬ same i (s.body (own i)) (y.2.1 i))
    (replayed (t.plan.party t i) (h.map (·.2.2.2))) h).tail.findIdx id
  pure { blamed := t.partyList.filter fun i => differs i + 1 < h.length ∧ ∀ j ∈ t.parties, differs i ≤ differs j }
/-- The coordinator's side up to the commit point. The link l follows the least party, v is the reply that the coordinator
holds, and r its values. -/
def coordBeforeCommit (key : KeyInfo) (task : Bytes) : PreCommit G (PrepResult G) → Link G → RoundLog G → View G → Broadcast G → (Party G → ℕ) →
    Coordinator G (Finding G ⊕ PrepResult G × Link G × RoundLog G × (Party G → ℕ))
  | .send _ k, l, h, v, r, c => do
    let t := l.task; let n := l.n
    let (w, at') ← gather l v (n = 0) fun j => if n = 0 then .start j task else .reply (c j) v.common (v.own j)
    let y := sortMessages l w fun j d => (parts l j d).isSome; let c := if n = 0 then at' else c
    if y.Nonempty then return .inl y
    let m (j : Party G) := ((w j).bind (parts l j)).getD []
    let typed (h : RoundLog G) : MoulinHelped.RoundLog G := { rounds := h.map fun y => (fun j => (y.2.1 j).body t j, { broadcast := y.2.2.2 }) }
    let b (j : Party G) := (m j).body t j
    let word ← if n = 1 ∨ n = 2 then drawn 64 else if n = (if t.slots = 0 then 3 else 6) then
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
    coordBeforeCommit key task (k r' r'.list) l' h' v' r' c
  | .done κ, l, h, _, _, c => pure (.inr (κ, l, h, c))
  | _, l, h, _, _, c => .inl <$> h.discloseAndReplay l c

/-- The coordinator's side after the commit point. -/
def coordAfterCommit (S : List (Party G)) : PostCommit G β → Link G → View G → (Party G → ByteMove G) → (new opens : Bool) → (Party G → ℕ) → Option Vals →
    Coordinator G (Finding G ⊕ Option β × Link G × (Party G → ℕ))
  | .ask z k, l, v, x, new, opens, c, due => do
    let y ← oracles (State.serve GameState.init.2 ⟨l.party, ⟨l.task, []⟩, 0, [], none, none⟩ z); coordAfterCommit S (k y.1) l v x new opens c due
  | .send s k, l, v, x, new, opens, c, due => do
    let t := l.task; let l := match s.step with | .testValue y => { l with live := (List.range 32).countP (y · ≠ none) } | _ => l
    let (w, at') ← gather l v opens x
    let y := sortMessages l w (fun j d => (parts l j d).isSome) S; let c := if new then at' else c
    if y.Nonempty then return .inl y
    let m (j : Party G) := ((w j).bind (parts l j)).getD []
    let points (j : Party G) := if s.spread ∨ s.echo = ∅ then (m j).toCoordinator else (m j).values fun f => some (f.entry t j)
    let names := t.partyList.filter fun j => ∃ d ∈ due, points j ≠ codeword t.f d (G.point j)
    if names ≠ [] then return .inl { blamed := names }
    let some f := if s.lists ∨ s.echo = ∅ then fit G.point t.parties t.f points else some 0 | return .inl { misfit := points }
    if s.echo = ∅ then return .inr (none, l, c)
    let v := formReply l m []; let (l', r, _) ← taking l v
    coordAfterCommit S (k r (if s.spread then fun j => codeword t.f (points j) (G.point l.party) else r.list))
      { l' with taken := (List.range l.live).countP fun n => (f 0 n).1 = 1 } v (fun j => .reply (c j) v.common (v.own j))
      false false c (if s.spread then f 0 else none)
  | p, l, v, x, _, _, c, _ => do
    let (w, _) ← gather l v false x
    let u := { l with task := l.task.among (l.task.parties \ l.task.signers) }
    let z := if p matches .done _ then sortMessages u w (fun j d => (parts l j d).isSome) S else {}
    let y := { z with disputes := (sortMessages l w (fun _ _ => True) S).disputes }
    pure (if y.Nonempty then .inl y else .inr (match p with | .done b => b | _ => none, l, c))
/-- The coordinator's side of a fast phase, on bytes. -/
def fastSession (S : List (Party G)) : PostCommit G β → Link G → View G → (Party G → ByteMove G) → (new : Bool) → (Party G → ℕ) → Coordinator G (Option (Finding G))
  | .ask z k, l, v, x, new, c => do
    let y ← oracles (State.serve GameState.init.2 ⟨l.party, ⟨l.task, []⟩, 0, [], none, none⟩ z); fastSession S (k y.1) l v x new c
  | .send s k, l, v, x, new, c => do
    let l := match s.step with | .testValue y => { l with live := (List.range 32).countP (y · ≠ none) } | _ => l
    let u := { l with task := l.task.among l.task.signers }; let (w, at') ← gather u v new x
    let y := sortMessages u w (fun j d => (parts l j d).isSome) S; let c := if new then at' else c
    if y.Nonempty then return some y
    if s.step matches .release _ then return none
    let a ← askCorrupt {}; let v : View G := { common := l.fields.flatMap fun | .sum _ f => pack f a.sum | _ => [] }
    let (l', r, _) ← taking l v
    fastSession S (k r 0) l' v (fun j => .reply (c j) v.common []) false c
  | _, l, v, x, _, _ => do
    let u := { l with task := l.task.among l.task.signers }; let (w, _) ← gather u v false x
    let y := sortMessages u w (fun _ _ => True) S
    pure (if y.disputes ≠ [] then some { disputes := y.disputes } else none)
/-- At most n signing sessions on a ready batch. It gives a finding if one fails, and says whether the cheaters report that one signed. -/
def signingSessions (S : List (Party G)) (c : Party G → ℕ) : ℕ → ReadyBatch → Bool → Coordinator G (Option (Finding G) × Bool)
  | 0, _, signed => pure (none, signed)
  | n + 1, p, signed => do
    let a ← askCorrupt {}; let kind := le 1 (if a.fast then 1 else 2)
    let some (ts, m) := a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none | pure (none, signed)
    let l' := { l with digest := ← hashAt "sign" [l.digest, counted ts, m, kind], start := l.n, attempts := ts.length, fast := a.fast }
    let x (j : Party G) : ByteMove G := .sign (c j) (encode [l.sid, counted ts, m, kind])
    match ← (if a.fast then (·.elim (.inr (none, l, c)) .inl) <$> fastSession S (fastSigning l.task l.party p ts m) l' {} x true c
      else coordAfterCommit S (signing l.task l.party p ts m) l' {} x true true c none) with
    | .inl y => pure (y, signed)
    | .inr _ => signingSessions S c n { p with image := fun τ => if τ ∈ ts then none else p.image τ } (signed ∨ (← askCorrupt {}).signed)
/-- A batch with its signing sessions. It also gives its session identifier, once the coordinator hands out the reply at
the commit point. -/
def batch (a : CorruptReply G) (S : List (Party G)) (i : Party G) (K : Size) (n : ℕ) : Coordinator G (Option (Finding G) × Bool × List Bytes) := do
  let t : Task G := .batch S.toFinset a.key K; let T := ofQ (nth a.key.t); let A ← oracles (call (Ora.a a.key.rho))
  let y ← hashAt "key" [List.ofFn a.key.rho, pack [(true, 1536)] T, ← hashAt "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (T n).2)))]]
  let p := [text "moulin-h-1", le 1 (if K.slots = 0 then 2 else 4), le 1 K.attempts, a.committee, counted (S.map G.point), a.name,
    counted (K.signers.sort (· ≤ ·))] ++ (if K.slots = 0 then [] else [le 1 K.slots ++ le 1 K.holderCount]) ++ [y]
  let e ← coordBeforeCommit a.key (encode p) (t.plan.party t i) { party := i, task := t, parts := p, runBelow := .inl 0, first := 0, keys := 0 } [] {} {} 0
  let .inr (κ, l, h, c) := e | pure (e.getLeft?, false, [])
  let v := h.getLast?.elim {} (·.2.2.1); let l := if t.slots = 0 then l else { l with task := t.afterCommit, n := 17 }
  (fun y => (y.1, y.2, [l.sid])) <$> do
    match ← coordAfterCommit t.partyList (openMaskedKey t.afterCommit i a.key (h[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) κ.revealed) l v
      (fun j => .reply (c j) v.common (v.own j)) false false c none with
    | .inr (some p, l, c) => signingSessions l t.partyList c n p false
    | y => pure (y.getLeft?, false)
/-- At most n batches, each on the parties that the planner picks, with the findings of those that failed. -/
def lifetime (a : CorruptReply G) (K : ℕ) : ℕ → Selector G → Coordinator G (Selector G × List (List (Party G) × Finding G) × List Bytes)
  | 0, p => pure (p, [], [])
  | n + 1, p => do
    let b ← askCorrupt {}
    let (p, some (i :: W)) := p.pick a.key.committee b.search | pure (p, [], [])
    let (S, k, w) := p.widen a.key.committee (i :: W)
    let (y, signed, r) ← batch a S i ⟨if p.failed then 4 else K, k, w, chosenSigners a.key.committee (i :: W) b.signers⟩ n
    let p := if signed then { p with failed := false } else p
    let (p', l, r') ← lifetime a K n (y.elim p (p.note a.key.committee (i :: W)))
    pure (p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l, r ++ r')

/-- The move acts on one of the links s. -/
def Holds (s : List ℕ) : ByteMove G → Prop | .reply c .. | .abort c | .sign c _ => c ∈ s | _ => False
/-- The summary of the run, with the session identifiers of the coordinator's batches. -/
abbrev Account (G : Setup) := RunSummary G × List Bytes
/-- bad holds, while the key of each committed batch of the coordinator is reported. -/
def ends (bad : RunSummary G → Prop) (y : Account G) (s : State G) : X Bool := pure (decide (bad y.1 ∧ ∀ a ∈ s.runs,
  List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports))
end MoulinHelped.ByteBlame
