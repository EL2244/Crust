import Refine.OgiveGame.Statement
import Refine.Ogive.Proof.Once
/-! # The keeper of the text under the keeper of the model, and its public part -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common
open Common.Hop (eval)
open _root_.Ogive (Setting Hash Key Seats Seated Listed below sdOf stream)
open Single (Base Old)
variable {f : Shape} {Y : Setup f}

/-! ## Notes -/
def bareP (x : Pool) : Pool := { x with links := [], shares := [], common := [], kits := x.kits.map fun _ => default, link := x.link.map fun _ => [] }
def bareA (x : Attempt) : Attempt := { x with drawn := [] }
def bareB (x : Block) : Block := { x with sd := [], cm := [], drawn := [] }
def bareL (l : Listing) : Listing :=
  { l with attempts := l.attempts.map bareA, opened := [], stage := noted l.stage.places l.stage.called, chain := .new }
/-- The keeper with all secret fields left blank. -/
def bare (K : Keeper) : Keeper :=
  ⟨{ K.s with piece := fun _ => 0 }, K.pools.map bareP, K.blocks.map bareB, K.free.map bareA, K.lists.map bareL, K.named⟩
/-- What each call of the text keeps, whatever the hashes are. -/
structure Tidy (K : Keeper) : Prop where
  base : Base K
  live : ∀ x, K.live.count x ≤ 1 ∧ (0 < K.live.count x → Old (·.next) K x)
  ids : (K.lists.map (·.id)).Nodup

/-! ## What the forms add -/
@[reducible] def Extra : Shape → Setting → Type | .three, Γ => Ogive.Three.Kits Γ | .pairs _, _ => Ogive.Pairs.Links
@[reducible] def Later : Shape → Setting → Type | .three, Γ => Ogive.Three.After Γ | .pairs _, _ => Ogive.Pairs.After
@[reducible] def Pieces : Shape → Setting → Type | .three, Γ => Γ.Party → Pair | .pairs _, _ => Fin 2 → Pair
abbrev Kept (Y : Setup f) := _root_.Ogive.Keeper f Y.Γ (Extra f Y.Γ) (Later f Y.Γ)
abbrev Held (Y : Setup f) := _root_.Ogive.Pool f Y.Γ (Extra f Y.Γ)
/-- The groups of a place, in the order of the text. -/
def own : (f : Shape) → Fin f.places → List (Fin f.groups)
  | .three, p => [p, p + 2] | .pairs _, p => [Ogive.Pairs.groupOf p]
/-- A table with functions that read it, the seed and matrix, the vector t and the pieces. -/
structure World (Y : Setup f) where
  (K : Calls Y) (g : Y.Tables) (a : Rho × Mat) (t : Vec 6 Fq) (s : Pieces f Y.Γ) (fit : Y.Fit) (drawn : Drawn g)

open _root_.Ogive.Three in
def PoolMore : {f : Shape} → {Y : Setup f} → World Y → Pool → Hash → Held Y → Prop
  | .three, _, W, x, pid, P => x.shares = (own .three P.p).map (triple W.s P.S) ∧
      x.common = bits (W.g (.inr (.inr (.common (univ.image P.S) pid)))) ∧ x.kits.length = P.more.count ∧ P.more.count ≤ 4096 ∧
      x.counter = P.more.next ∧ (∀ m, x.counter ≤ m → m < P.more.count → x.kits[m]! = Three.kit W.g pid P.S P.more.named P.p m) ∧
      x.link = none
  | .pairs _, _, W, x, pid, P => x.shares = [Rime.scaled (W.s (Ogive.Pairs.groupOf P.p))] ∧ P.toss = pid ∧ x.kits = [] ∧
      x.link = P.more.string.map (fun z => bits (eval W.g (Ogive.Pairs.taken pid P.S P.p z))) ∧
      x.taken = bits (P.more.string.getD 0)
def PickIs (x : Pick) (y : _root_.Ogive.Pick) : Prop := x.ctilde = y.ctilde ∧ x.c = y.c ∧ y.ctilde.length = 48
def ListMore : {f : Shape} → {Y : Setup f} → World Y → Listing → Hash → Listed (Later f Y.Γ) → Held Y → Prop
  | .three, _, W, l, d, L, P => l.slots = 0 ∧ l.chain = .new ∧ match L.more.phase with
    | .listed => l.last = .listed ∧ l.done = 0 ∧ l.stage = .new (bits d) ∧ L.more.pb = d
    | .scored coin d₂ e done st => let s := st.places.length
      l.last = .tested ∧ l.coin = joined coin ∧ l.opened = bits d₂ ∧ l.done = done ∧ l.stage.d = bits e ∧ l.stage.pb = bits L.more.pb ∧
      s ≤ 64 ∧ l.stage.places = st.places.map (·.1) ∧ List.Forall₂ PickIs l.stage.picks (st.places.map (·.2.2)) ∧
      (∀ y ∈ st.places, L.places[y.1]? = some y.2.1) ∧ l.stage.kits = upTo s (fun k => Three.kit W.g L.pid P.S P.more.named P.p (st.kit + k)) ∧
      l.stage.o = first s (fun k => ((st.o P.p k).val, (st.o (P.p + 2) k).val)) ∧ (∀ e, st.o e = below s (st.o e)) ∧ l.stage.called = 0
    | .released sealed called => l.last = .released ∧ l.stage.sealed = bits sealed ∧ l.stage.called = called ∧ l.stage.places = []
  | .pairs slots, _, W, l, d, L, P => l.slots = L.more.w ∧ (_root_.Ogive.Form.pairs slots).Slots l.slots ∧ l.stage = .new (bits d) ∧
    match L.more.chain with
    | none => l.last = .listed ∧ l.done = 0 ∧ l.chain = .new
    | some c => let far (b : Fin 2) := bits (eval W.g (Ogive.Pairs.link L.pid P.S
        (Ogive.Pairs.seat (Ogive.Pairs.groupOf P.p + 1) b)))
      l.last = .tested ∧ l.coin = joined c.coin ∧ l.opened = bits c.d ∧ l.done = c.done ∧ l.chain.ch = bits c.ch ∧ l.chain.far = [far 0, far 1] ∧
      ∀ n, Option.Rel (fun x y => x.shown = bits y.shown ∧ x.flag = y.flag ∧ x.sent = y.sent ∧ PickIs x.pick y.pick ∧ L.places[n]? = some y.x)
        (l.chain.places.find? (·.k = n)) (c.kept n)

/-! ## The relation -/
variable (W : World Y) (i : Y.Party)
structure PoolIs (x : Pool) (pid : Hash) (P : Held Y) : Prop where
  names : x.gid = Y.gid ∧ x.i = i + 1 ∧ x.pid = bits pid ∧ x.toss = bits P.toss
  set : Seated f P.S ∧ x.set = seats P.S ∧ x.places = List.ofFn (fun l => (P.S l).val + 1) ∧ x.p = P.p ∧ P.S P.p = i
  counts : x.J = P.J ∧ x.next = P.next ∧ P.next ≤ P.J ∧ P.J ≤ 4096
  links : x.links = (own f P.p).map fun e => link (W.g (.inr (.inr (.pool (P.S.group e) pid)))) pid (P.S.group e)
  more : PoolMore W x pid P
/-- The draws of the own groups for attempt j. -/
def DrawnIs (pid : Hash) (P : Held Y) (j : ℕ) (d : List Ogive.Drawn) : Prop := List.Forall₂ (fun d e =>
  eval W.g (_root_.Ogive.nonce W.a.2 pid P.S P.toss j e) = some d.y ∧
  (f = .three → ∃ ξ ∈ eval W.g (stream pid P.S e (.noise P.toss j)), ∀ y c X, Y.ρ.count y c X d.noise = Y.Γ.D.count ξ y c X) ∧
  (f ≠ .three → d.coins = eval W.g (stream pid P.S e (.accept j)))) d (own f P.p)
variable (K : Keeper) (k : Kept Y)
/-- Both keepers hold the pool with this name. -/
def Has (id : Bytes) (pid : Hash) (P : Held Y) : Prop := k.pools pid = some P ∧ ∃ x ∈ K.pools, x.id = id ∧ PoolIs W i x pid P
def AttemptIs (x : Attempt) (y : _root_.Ogive.Attempt) : Prop := ∃ P, Has W i K k x.pool y.pid P ∧ x.set = seats P.S ∧ x.j = y.j ∧
  y.j < 4096 ∧ x.ct = bits y.ct ∧ x.w = y.w ∧ y.toss = P.toss ∧ DrawnIs W y.pid P y.j x.drawn
def BlockIs (b : Block) : Prop := ∃ pid P, Has W i K k b.pool pid P ∧ 1 ≤ b.count ∧ b.count ≤ 64 ∧ b.first + b.count ≤ P.J ∧
  let sd := eval W.g (sdOf (f := f) i pid b.first b.count)
  b.sd = bits sd ∧ b.cm = bits (W.g (.inr (.inl (.commit pid b.first b.count i sd)))).1 ∧ b.drawn.length = b.count ∧
  (∀ m < b.count, DrawnIs W pid P (b.first + m) b.drawn[m]!) ∧
  ((b.opened = none ∧ k.blocks (pid, b.first) = some (.committed b.count)) ∨ ∃ cm sum ct, sum = below b.count sum ∧
    b.opened = some (joined cm, sumVals b.count sum, bits ct) ∧ k.blocks (pid, b.first) = some (.opened b.count cm sum ct))
def ListIs (l : Listing) : Prop := ∃ d L P, l.d1 = bits d ∧ l.id = nameOf (bits d) ∧ k.lists d = some L ∧ Has W i K k l.pool L.pid P ∧
  l.mu = L.mu ∧ L.mu.length = 64 ∧ L.places.length ≤ 64 ∧ List.Forall₂ (AttemptIs W i K k) l.attempts L.places ∧
  (∀ x ∈ l.attempts, x.set = seats P.S) ∧ ListMore W l d L P
/-- The model's keeper holds all that the text's keeper holds. It may hold more, which the notes hide. -/
structure Holds : Prop where
  signer : K.s.g = Y.group W.a W.t ∧ K.s.i = i + 1 ∧ K.s.key = keyName (i + 1) ∧ K.s.seed = seedName
  pools : ∀ x ∈ K.pools, ∃ pid P, k.pools pid = some P ∧ PoolIs W i x pid P
  seen : (∀ pid ∈ k.seen, nameOf (bits pid) ∈ K.named) ∧ ∀ pid, (k.pools pid).isSome → pid ∈ k.seen
  blocks : ∀ b ∈ K.blocks, BlockIs W i K k b
  free : ∀ x ∈ K.free, ∃ y, k.free (y.pid, y.j) = some y ∧ AttemptIs W i K k x y
  lists : ∀ l ∈ K.lists, ListIs W i K k l
/-- Each List in the model's log is in the host's, and it was approved if its party is an approver. -/
def Logged (log : List (Ogive.Entry f Y.Γ)) (approved : List (Y.Party × Replied)) : Prop :=
  ∀ e ∈ log, ∃ own, (e.i, ⟨own, bits e.d₁, seats e.r.S, e.r.msg⟩) ∈ approved ∧ (e.i ∈ e.r.approvers → own = true)

/-! ## Three signers -/
namespace Three
variable {Y : Setup} (K : Calls Y) (g : Y.Tables) (a : Rho × Mat) (x : Option Pair)
/-- The model's answers. -/
def handler : (y : Ogive.Ora .three Y.Γ ⊕ Model Y) → Ogive.Three.State Y.Γ →
    Ogive.Code .three Y.Γ (Ogive.Three.Reply Y.Γ y × Ogive.Three.State Y.Γ)
  | .inl z, σ => (·, σ) <$> z.answer | .inr m, σ => Ogive.Three.answer a x m σ
/-- The host's state s, the notes n and the model's state σ. -/
structure Rel (fit : Y.Fit) (drawn : Drawn g) (s : Hosted Y) (n : Notes Y) (σ : Ogive.Three.State Y.Γ) : Prop where
  ideal : s.σ.dealt = σ.dealt ∧ n.dealt = σ.dealt ∧ s.σ.key = σ.key ∧ s.σ.making = σ.making ∧ n.making = σ.making ∧ s.σ.attempts = σ.attempts
  early : (¬ σ.dealt → σ.key = none) ∧ (σ.key = none → (∀ pid, σ.making pid = none) ∧ ∀ i, (s.keepers i).pools = [] ∧ (s.keepers i).named = [])
  sized : ∀ pid, ∀ P ∈ σ.making pid, Ogive.Three.Sized P.S P.J P.J'
  key : ∀ all ∈ σ.key, n.t = Ogive.Three.vector a.2 all ∧ ∀ i, (s.keepers i).s = (keepers a n.t all i).s
  notes : ∀ i, n.keepers i = bare (s.keepers i)
  tidy : ∀ i, Tidy (s.keepers i)
  holds : ∀ i, i ≠ Y.u → Holds (⟨K, g, a, n.t, σ.key.getD 0, fit, drawn⟩ : World Y) i (s.keepers i) (σ.keepers i)
  log : Logged σ.log s.log
/-- On the request r the text and the model behind the front give one reply, and the relation stays. -/
def Same (r : Request) : Prop := ∀ (Y : Setup) (K : Calls Y) g a x fit drawn s n σ i, Rel K g a fit drawn s n σ → i ≠ Y.u →
  let z := eval g ((shared (wire i) (.of a n.t) (n.keepers i) (after a n.t i (n.keepers i)) r).serve (handler a x) σ)
  let y := @Request.run (shake g) (K.φ g) (s.keepers i) r
  z.1.1 = y.1 ∧ Rel K g a fit drawn { s with keepers := update s.keepers i y.2, log := (r.answered y).map (i, ·) ++ s.log }
    { n with keepers := update n.keepers i z.1.2 } z.2
end Three

/-! ## Two pairs -/
namespace Pairs
variable {slots : Bool} {Y : Setup slots} (K : Calls Y) (g : Y.Tables) (a : Rho × Mat) (x : Option Pair)
def handler : (y : Ogive.Ora (.pairs slots) Y.Γ ⊕ Model Y) → Ogive.Pairs.State slots Y.Γ →
    Ogive.Code (.pairs slots) Y.Γ (Ogive.Pairs.Reply slots Y.Γ y × Ogive.Pairs.State slots Y.Γ)
  | .inl z, σ => (·, σ) <$> z.answer | .inr m, σ => Ogive.Pairs.answer a x m σ
/-- A run of Toss in the text, in the notes and in the model. -/
def RunIs (runs : List (Option (Ogive.Pairs.Tossed slots Y.Γ))) (u : Y.Party × Making)
    (v : ℕ × Ogive.Pairs.Tossed slots Y.Γ) : Prop :=
  runs[v.1]? = some (some v.2) ∧ u.1 = v.2.S v.2.p ∧ u.1 ≠ Y.u ∧ Seated _ v.2.S ∧ v.2.J ≤ 4096 ∧
  u.2 = ⟨Y.τ, ⟨formOf (.pairs slots), Y.gid, seats v.2.S, v.2.J, 0⟩, u.1 + 1, Y.τ.places (seats v.2.S), v.2.p, 1, bits v.2.r ++ zeros 48, [], none⟩
structure Rel (fit : Y.Fit) (drawn : Drawn g) (s : Hosted Y) (n : Notes Y) (σ : Ogive.Pairs.State slots Y.Γ) : Prop where
  ideal : s.σ.dealt = σ.dealt ∧ n.dealt = σ.dealt ∧ s.σ.key = σ.key ∧ s.attempts = σ.attempts ∧ n.attempts = σ.attempts ∧ n.sent = σ.runs.length
  early : (¬ σ.dealt → σ.key = none) ∧ (σ.key = none → s.runs = [] ∧ ∀ i, (s.keepers i).pools = [] ∧ (s.keepers i).named = [])
  capped : #σ.attempts ≤ Y.Qa
  runs : List.Forall₂ (Option.Rel (RunIs σ.runs)) s.runs n.runs ∧ (n.runs.reduceOption.map (·.1)).Nodup
  key : ∀ all ∈ σ.key, n.t = Ogive.Pairs.vector a.2 all ∧ ∀ i, (s.keepers i).s = (keepers a n.t all i).s
  notes : ∀ i, n.keepers i = bare (s.keepers i)
  tidy : ∀ i, Tidy (s.keepers i)
  holds : ∀ i, i ≠ Y.u → Holds (⟨K, g, a, n.t, σ.key.getD 0, fit, drawn⟩ : World Y) i (s.keepers i) (σ.keepers i)
  log : Logged σ.log s.log
def Same (r : Request) : Prop := ∀ slots (Y : Setup slots) (K : Calls Y) g a x fit drawn s n σ i, Rel K g a fit drawn s n σ → i ≠ Y.u →
  let next := opened (s.keepers i) s.attempts r
  next.card ≤ Y.Qa →
  let z := eval g ((shared (wire i) (.of a n.t) (n.keepers i) (after a n.t i (n.keepers i)) r).serve (handler a x) σ)
  let y := @Request.run (shake g) (K.φ g) (s.keepers i) r
  let used := if y.1.isSome then next else s.attempts
  z.1.1 = y.1 ∧ Rel K g a fit drawn
    { s with keepers := update s.keepers i y.2, log := (r.answered y).map (i, ·) ++ s.log, attempts := used }
    { n with keepers := update n.keepers i z.1.2, attempts := used } z.2
end Pairs
end Refine.Ogive.Play
