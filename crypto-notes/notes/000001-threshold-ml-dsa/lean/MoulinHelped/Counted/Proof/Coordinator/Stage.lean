import MoulinHelped.Counted.Proof.Coordinator.EndDefs
import MoulinHelped.Counted.Proof.Coordinator.FormLow
import MoulinHelped.Counted.Proof.Coordinator.StageLog
import MoulinHelped.Counted.Proof.Programs.LateStub
open MoulinMajority MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Common MoulinHelped.Counted.Programs
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
variable {G : Setup}

abbrev Tries (G : Setup) := Selector G × List (List (Party G) × Finding G) × List Bytes
abbrev Out (G : Setup) := KeyInfo × Tries G
abbrev At (G : Setup) := Party G → ℕ
structure Life (G : Setup) where (a : ByteBlame.CorruptReply G) (K : ℕ) (failed : List (List (Party G) × Finding G)) (rids : List Bytes)
structure Turn (G : Setup) where (c : Life G) (n : ℕ) (p : Selector G) (i : Party G) (W : List (Party G)) (T : Finset ℕ)
inductive Post (G : Setup) | loading | wave (l : Link G) (c : At G) (n : ℕ) (p : ReadyBatch) (signed short : Bool)
def Post.short : Post G → Bool | .wave _ _ _ _ _ s => s | _ => false
abbrev Ended (G : Setup) := Finding G ⊕ Option (Option ReadyBatch) × Link G × At G

def Life.rest (c : Life G) (n : ℕ) (p : Selector G) : ByteBlame.Coordinator G (Out G) :=
  (fun y => (c.a.key, y.1, c.failed ++ y.2.1, c.rids ++ y.2.2)) <$> ByteBlame.lifetime c.a c.K n p
variable (b : Turn G)
def Turn.widened : List (Party G) × ℕ × ℕ := b.p.widen b.c.a.key.committee (b.i :: b.W)
def Turn.S : List (Party G) := b.widened.1
def Turn.blamed (y : Finding G) : List (Party G) := if y.misfit.isSome then b.i :: b.W else b.S
def Turn.K : ℕ := if b.p.failed then 4 else b.c.K
def Turn.size : Size := ⟨b.K, b.widened.2.1, b.widened.2.2, b.T⟩
def Turn.task : Task G := .batch b.S.toFinset b.c.a.key b.size
def Turn.life (y : Option (Finding G)) (r : List Bytes) : Life G :=
  { b.c with failed := b.c.failed ++ (y.map fun y => (b.blamed y, y)).toList, rids := b.c.rids ++ r }
def Turn.plan (y : Option (Finding G)) (signed : Bool) : Selector G :=
  let p := if signed then { b.p with failed := false } else b.p; y.elim p (p.note b.c.a.key.committee (b.i :: b.W))
def Turn.over (y : Option (Finding G)) (signed : Bool) (r : List Bytes) : ByteBlame.Coordinator G (Out G) := (b.life y r).rest b.n (b.plan y signed)
def Turn.waves (rid : Bytes) (l : Link G) (c : At G) (n : ℕ) (p : ReadyBatch) (signed : Bool) : ByteBlame.Coordinator G (Out G) :=
  ByteBlame.signingSessions l b.task.partyList c n p signed >>= fun y => b.over y.1 y.2 [rid]
def Turn.asks (rid : Bytes) (l : Link G) (c : At G) (n : ℕ) (p : ReadyBatch) (signed : Bool) : ByteBlame.Coordinator G (Out G) :=
  ByteBlame.askCorrupt {} >>= fun a => b.waves rid l c n p (signed ∨ a.signed)
def Post.rest (rid : Bytes) : Post G → Ended G → ByteBlame.Coordinator G (Out G)
  | .loading, .inr (some (some p), l, c) => b.waves rid l c b.n p false | .loading, y => b.over y.getLeft? false [rid]
  | .wave _ _ _ _ signed _, .inl y => b.over y signed [rid] | .wave l c n p signed _, .inr _ => b.asks rid l c n p signed
def Turn.runs (rid : Bytes) (o : Post G) (p : PostCommit G (Option ReadyBatch)) (l : Link G) (v : ByteBlame.View G) (x : Hand G) (new : Bool) (c : At G)
    (due : Option Vals) : ByteBlame.Coordinator G (Out G) :=
  (if o.short then (·.elim (.inr (none, l, c)) .inl) <$> ByteBlame.fastSession b.task.partyList p l v x.move new c
    else ByteBlame.coordAfterCommit b.task.partyList p l v x.move new new c due) >>= o.rest b rid
def lastView (h : ByteBlame.RoundLog G) : ByteBlame.View G := h.getLast?.elim {} (·.2.2.1)
def Turn.passed (l : Link G) : Link G := if b.task.slots = 0 then l else { l with task := b.task.afterCommit, n := 17 }
def loads (h : ByteBlame.RoundLog G) (κ : PrepResult G) : PostCommit G (Option ReadyBatch) :=
  (Start.loading b.c.a.key (h[if b.task.slots = 0 then 3 else 6]?.elim 0 (·.2.2.2.word)) κ.revealed).flow b.task.afterCommit b.i
def Turn.locked : Finding G ⊕ PrepResult G × Link G × ByteBlame.RoundLog G × At G → ByteBlame.Coordinator G (Out G)
  | .inl y => b.over y false []
  | .inr (κ, l, h, c) => ByteBlame.coordAfterCommit b.task.partyList (loads b h κ) (b.passed l) (lastView h) (Hand.reply c (lastView h)).move false false c none >>=
      Post.rest b l.sid .loading

inductive Entry (G : Setup)
  | shut (b : Turn G) (y : Option (Finding G)) (signed : Bool) (r : List Bytes)
  | early (b : Turn G) (task : Bytes) (p : PreCommit G (PrepResult G)) (l : Link G) (h : ByteBlame.RoundLog G) (v : ByteBlame.View G) (r : Broadcast G) (c : At G)
  | ending (b : Turn G) (l : Link G) (h : ByteBlame.RoundLog G) (c : At G)
  | late (b : Turn G) (rid : Bytes) (o : Post G) (p : PostCommit G (Option ReadyBatch)) (l : Link G) (v : ByteBlame.View G) (x : Hand G) (new : Bool)
      (c : At G) (due : Option Vals)
  | life (c : Life G) (n : ℕ) (p : Selector G) | done (o : Out G)
  | waves (b : Turn G) (rid : Bytes) (l : Link G) (c : At G) (n : ℕ) (p : ReadyBatch) (signed : Bool)
  | asks (b : Turn G) (rid : Bytes) (l : Link G) (c : At G) (n : ℕ) (p : ReadyBatch) (signed : Bool)
  | sums (b : Turn G) (rid : Bytes) (o : Post G) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (l : Link G) (c : At G)
def Entry.rest : Entry G → ByteBlame.Coordinator G (Out G)
  | shut b y s r => b.over y s r | early b task p l h v r c => ByteBlame.coordBeforeCommit b.c.a.key task p l h v r c >>= b.locked
  | ending b l h c => h.discloseAndReplay l c >>= fun y => b.over y false []
  | late b rid o p l v x new c due => b.runs rid o p l v x new c due
  | life c n p => c.rest n p | done o => pure o | waves b rid l c n p s => b.waves rid l c n p s | asks b rid l c n p s => b.asks rid l c n p s
  | sums b rid o _ k l c => ByteBlame.askCorrupt {} >>= fun a => ByteBlame.taking l (summed l a.sum) >>= fun x =>
      b.runs rid o (k x.2.1 0) x.1 (summed l a.sum) (.reply c (summed l a.sum)) false c none
def Post.entry (rid : Bytes) : Post G → Ended G → Entry G
  | .loading, .inr (some (some p), l, c) => .waves b rid l c b.n p false | .loading, y => .shut b y.getLeft? false [rid]
  | .wave _ _ _ _ signed _, .inl y => .shut b y signed [rid] | .wave l c n p signed _, .inr _ => .asks b rid l c n p signed
inductive After (G : Setup)
  | early (task : Bytes) (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (h : ByteBlame.RoundLog G) (r : Broadcast G) (c : At G)
  | ending (h : ByteBlame.RoundLog G)
  | flight (rid : Bytes) (o : Post G) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (new : Bool) (c : At G)
      (due : Option Vals)
  | last (rid : Bytes) (o : Post G) (y : Option (Option ReadyBatch)) (c : At G)
def After.short : After G → Bool | .flight _ o .. | .last _ o .. => o.short | _ => false
def crowd (short : Bool) (t : Task G) : Task G := if short then t.among t.signers else t
inductive Stage (G : Setup)
  | first (n : ℕ) | pick (c : Life G) (n : ℕ) (p : Selector G)
  | gathered (b : Turn G) (l : Link G) (v : ByteBlame.View G) (opens : Bool) (y : Heard G) (o : After G)
  | wave (b : Turn G) (rid : Bytes) (l : Link G) (c : At G) (n : ℕ) (p : ReadyBatch) (signed : Bool)
  | asks (b : Turn G) (rid : Bytes) (l : Link G) (c : At G) (n : ℕ) (p : ReadyBatch) (signed : Bool)
  | done (o : Out G)
  | sums (b : Turn G) (rid : Bytes) (o : Post G) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (l : Link G) (c : At G)
inductive Next (G : Setup)
  | stop (s : Stage G) | gather (b : Turn G) (l : Link G) (v : ByteBlame.View G) (opens : Bool) (x : Hand G) (o : After G)

def earlyStep (task : Bytes) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (l : Link G) (h : ByteBlame.RoundLog G) (r : Broadcast G)
    (c : At G) (y : Finding G × (Party G → Parts G)) : Acts G (Entry G) :=
  if y.1.Nonempty then pure (.shut b y.1 false []) else do
  let word ← wordLow l b.c.a.key h r y.2
  let v := answer l h y.2 word; let x ← takingLow l v; let h' := h ++ [(l, y.2, v, x.2.1)]
  let next := Entry.early b task (k x.2.1 x.2.1.list) x.1 h' v x.2.1 c
  if l.n = 2 ∧ ¬ Squares l h y.2 then pure (.ending b l h' c) else
  if l.n = 3 then Ending.seedNames l h y.2 >>= fun names => if names ≠ [] then pure (.shut b (some { blamed := names }) false []) else
    (fun d => if ¬ Audits l h r y.2 d then .ending b l h' c else next) <$> Ending.seedDithers l y.2 else pure next
def flightStep (rid : Bytes) (o : Post G) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (l : Link G)
    (c : At G) (due : Option Vals) (y : Finding G × (Party G → Parts G)) : Acts G (Entry G) :=
  if y.1.Nonempty then pure (o.entry b rid (.inl y.1)) else
  (tested' l s.spread s.lists (s.echo = ∅) y.2 due).elim (fun y => pure (o.entry b rid (.inl y))) fun f =>
    if s.echo = ∅ then pure (o.entry b rid (.inr (none, l, c))) else let v := ByteBlame.formReply l y.2 []
    (fun x => .late b rid o (k x.2.1 (if s.spread then f.2.2 else x.2.1.list)) { x.1 with taken := f.2.1 } v (.reply c v) false c
      (if s.spread then f.1 else none)) <$> takingLow l v
def shortStep (rid : Bytes) (o : Post G) (s : Outgoing G OutputShares) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (l : Link G)
    (c : At G) (y : Finding G) : Entry G :=
  if y.Nonempty then o.entry b rid (.inl y) else if s.step matches .release _ then o.entry b rid (.inr (none, l, c)) else .sums b rid o s k l c
def takenOf (l : Link G) (s : Finset (Party G)) (w : Party G → Option Bytes) (S : List (Party G)) : Finding G :=
  ByteBlame.sortMessages { l with task := l.task.among s } w (fun j d => (ByteBlame.parts l j d).isSome) S
def lastOf (l : Link G) (short done : Bool) (w : Party G → Option Bytes) (S : List (Party G)) : Finding G :=
  { (if ¬ short ∧ done then takenOf l (l.task.parties \ l.task.signers) w S else {}) with
    disputes := (ByteBlame.sortMessages { l with task := crowd short l.task } w (fun _ _ => True) S).disputes }
def After.step (l : Link G) (w : Party G → Option Bytes) (at' : At G) : After G → Acts G (Entry G)
  | .early task _ k h r c => earlyStep b task k l h r (if l.n = 0 then at' else c) (heard l w)
  | .ending h => (fun y => .shut b (some y) false []) <$> Ending.closing l h w
  | .flight rid o s k new c due => if o.short then pure (shortStep b rid o s k l (if new then at' else c) (takenOf l l.task.signers w b.task.partyList))
      else flightStep b rid o s k l (if new then at' else c) due (heard l w b.task.partyList)
  | .last rid o y c => let x := lastOf l o.short y.isSome w b.task.partyList
    pure (o.entry b rid (if x.Nonempty then .inl x else .inr (y, l, c)))
def keyLow (key : KeyInfo) : Acts G Bytes := do
  let T := ofQ (nth key.t); let A ← oraLow (call (Ora.a key.rho))
  hashLow "key" [List.ofFn key.rho, pack [(true, 1536)] T, ← hashLow "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (T n).2)))]]
def Turn.parts (y : Bytes) : List Bytes :=
  [text "moulin-h-1", le 1 (if b.size.slots = 0 then 2 else 4), le 1 b.K, b.c.a.committee, counted (b.S.map G.point), b.c.a.name,
    counted (b.T.sort (· ≤ ·))] ++
    (if b.size.slots = 0 then [] else [le 1 b.size.slots ++ le 1 b.size.holderCount]) ++ [y]
def Turn.link (y : Bytes) : Link G := { party := b.i, task := b.task, parts := b.parts y, runBelow := .inl 0, first := 0, keys := 0 }
def Turn.opens : Acts G (Entry G) :=
  (fun y => .early b (encode (b.parts y)) (b.task.plan.party b.task b.i) (b.link y) [] {} {} 0) <$> keyLow b.c.a.key
def Opens (p : ReadyBatch) (y : List ℕ × Bytes) : Prop := y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none
def taking (p : ReadyBatch) (ts : List ℕ) : ReadyBatch := { p with image := fun τ => if τ ∈ ts then none else p.image τ }
def kindOfWave (short : Bool) : Bytes := le 1 (if short then 1 else 2)
def startOf (short : Bool) (p : ReadyBatch) (y : List ℕ × Bytes) : Start := if short then .short p y.1 y.2 else .signing p y.1 y.2
def waveStep (rid : Bytes) (l : Link G) (c : At G) (n : ℕ) (p : ReadyBatch) (s short : Bool) (y : List ℕ × Bytes) : Acts G (Entry G) :=
  (fun d => .late b rid (.wave l c n (taking p y.1) s short) ((startOf short p y).flow l.task l.party)
    { l with digest := d, start := l.n, attempts := y.1.length, fast := short } {} (.wave c (encode [l.sid, counted y.1, y.2, kindOfWave short]))
    true c none) <$> hashLow "sign" [l.digest, counted y.1, y.2, kindOfWave short]
def sumStep (rid : Bytes) (o : Post G) (k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)) (l : Link G) (c : At G) (x : Vals) :
    Acts G (Entry G) :=
  (fun y => .late b rid o (k y.2.1 0) y.1 (summed l x) (.reply c (summed l x)) false c none) <$> takingLow l (summed l x)
def pickStep (c : Life G) (n : ℕ) (p₀ : Selector G) (T : Finset (Party G)) : Selector G × Option (List (Party G)) → Acts G (Entry G)
  | (p, some (i :: W)) => Turn.opens ⟨c, n, p, i, W, chosenSigners c.a.key.committee (i :: W) T⟩ | _ => pure (.done (c.a.key, p₀, c.failed, c.rids))
def triesOf (n : ℕ) : ℕ := if n ∈ [8, 12, 16, 20, 24, 28, 32] then n else 4
def Stage.step (a : ByteBlame.CorruptReply G) : Stage G → Acts G (Entry G)
  | first n => pure (.life ⟨a, triesOf a.attempts, [], []⟩ n {}) | pick c n p => pickStep c n p a.signers (p.pick c.a.key.committee a.search)
  | gathered b l _ _ y o => o.step b l (wordsOf a y) fun j => (y j).2
  | wave b rid l c n p s => (a.request.filter (Opens p ·)).elim (pure (.shut b none s [rid])) (waveStep b rid l c n p s a.fast)
  | asks b rid l c n p s => pure (.waves b rid l c n p (s ∨ a.signed)) | done o => pure (.done o)
  | sums b rid o _ k l c => sumStep b rid o k l c a.sum

def lifeAt (c : Life G) : ℕ → Selector G → Stage G | 0, p => .done (c.a.key, p, c.failed, c.rids) | n + 1, p => .pick c n p
def overAt (y : Option (Finding G)) (s : Bool) (r : List Bytes) : Stage G := lifeAt (b.life y r) b.n (b.plan y s)
def alive (l : Link G) : Step → Link G | .testValue y => { l with live := (List.range 32).countP (y · ≠ none) } | _ => l
def serveLow (l : Link G) (z : Ask) : Acts G z.Ans := Prod.fst <$> oraLow (State.serve GameState.init.2 ⟨l.party, ⟨l.task, []⟩, 0, [], none, none⟩ z)
def lateAt (rid : Bytes) (o : Post G) (l : Link G) (v : ByteBlame.View G) (x : Hand G) (new : Bool) (c : At G) (due : Option Vals) :
    PostCommit G (Option ReadyBatch) → Acts G (Next G)
  | .ask z k => serveLow l z >>= fun y => lateAt rid o l v x new c due (k y)
  | .send s k => pure (.gather b (alive l s.step) v new x (.flight rid o s k new c due))
  | .done y => pure (.gather b l v false x (.last rid o (some y) c)) | .fail => pure (.gather b l v false x (.last rid o none c))
def endingAt (l : Link G) (h : ByteBlame.RoundLog G) (c : At G) : Next G := .gather b l {} false (.stop c) (.ending h)
def Entry.enter : Entry G → Acts G (Next G)
  | shut b y s r => pure (.stop (overAt b y s r))
  | early b task (.send s k) l h v r c => pure (.gather b l v (l.n = 0) (if l.n = 0 then .start task else .reply c v) (.early task s k h r c))
  | early b _ (.done κ) l h _ _ c => lateAt b l.sid .loading (b.passed l) (lastView h) (.reply c (lastView h)) false c none (loads b h κ)
  | early b _ _ l h _ _ c => pure (endingAt b l h c) | ending b l h c => pure (endingAt b l h c)
  | late b rid o p l v x new c due => lateAt b rid o l v x new c due p
  | life c n p => pure (.stop (lifeAt c n p)) | done o => pure (.stop (.done o))
  | waves b rid _ _ 0 _ s => pure (.stop (overAt b none s [rid])) | waves b rid l c (n + 1) p s => pure (.stop (.wave b rid l c n p s))
  | asks b rid l c n p s => pure (.stop (.asks b rid l c n p s)) | sums b rid o s k l c => pure (.stop (.sums b rid o s k l c))

def Stage.view : Stage G → ByteBlame.View G | gathered _ _ v _ y _ => { v with said := fun j => (y j).1 } | _ => {}
def Stage.mark (a : ByteBlame.CorruptReply G) : Stage G → ByteBlame.CoordRuns G → ByteBlame.CoordRuns G
  | gathered _ l _ opens y o => missing (crowd o.short l.task) opens y a | _ => id
def Stage.rest : Stage G → ByteBlame.Coordinator G (Out G)
  | done o => pure o | s => do let a ← ByteBlame.askCorrupt s.view; modify (s.mark a); let e ← onLow (s.step a); e.rest
def Next.rest : Next G → ByteBlame.Coordinator G (Out G)
  | stop s => s.rest | gather b l v opens x o => sends (crowd o.short l.task) x.move >>= fun y => (Stage.gathered b l v opens y o).rest
end MoulinHelped.Counted.Cheaters.Coordinator
