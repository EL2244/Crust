import KeyMoves.Bytes.Proof.Fine
import KeyMoves.Proof.Facts

/-! # The state on bytes and the state on symbols -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable (X : Case F) (b : Book F)

abbrev Name (d n : ℕ) : Prop := X.Stays b (·.name X.G d) n
abbrev Key (k k' : Key (On T)) : Prop := X.Stays b (·.key X.G (Bytes.bits k)) k'
/-- Two tables, by digests and by names. -/
structure Maps {α β : Type} (R : ℕ → α → β → Prop) (f : ℕ → Option α) (f' : ℕ → Option β) : Prop where
  rel : ∀ d n, X.Name b d n → Option.Rel (R n) (f d) (f' n)
  left : ∀ d, (f d).isSome → ∃ n, X.Name b d n
  right : ∀ n, (f' n).isSome → ∃ d, X.Name b d n
def Nodes (y : Layout) (j : ℕ) (f f' : Finset ℕ → KeyMoves.Key (On T)) : Prop := ∀ W ∈ y.nodes, j ∉ W → X.Key b (f W) (f' W)
structure Run (p : Place) (r r' : Run (On T)) : Prop where
  all : X.Stays b (·.run X.G r) { r' with node := fun _ => .own 0 }
  node : ∀ K kind I, r.invite = .setup K kind I → r.step = 4 → X.Nodes b (F.design.forest K kind r.sets.1) r.me.index r.node r'.node
  out : ∀ l a a', r.out l = some a → r'.out l = some a' → a'.ct.secret = .kept p (r'.invite.side l.new) l.index a.ek
structure Setup (j : ℕ) (s s' : Setup (On T)) : Prop where
  K : s'.K = X.G.com s.K
  kind : s'.kind = s.kind
  L : s'.L = s.L
  admitted : s'.admitted = s.admitted
  rid : X.Name b s.rid s'.rid
  pair : ∀ l ∈ s.L.erase j, X.Key b (s.pair l) (s'.pair l)
  node : X.Nodes b (F.design.forest s.K s.kind s.L) j s.node s'.node
def Stored (x x' : Stored (On T)) : Prop := x'.point = x.point ∧ Option.Rel (fun y y' => y'.1 = y.1 ∧ X.Stays b (·.sheet X.G y.2) y'.2) x.row x'.row
def Work (w w' : Work (On T)) : Prop := X.Name b w.su w'.su ∧ X.Stays b (·.use X.G w.use) w'.use ∧ w'.shift = w.shift
def Load (l l' : Load (On T)) : Prop :=
  X.Stays b (·.order X.G l.order) l'.order ∧ l'.wire = l.wire ∧ Option.Rel (fun y y' => X.Name b y.1 y'.1 ∧ y'.2 = y.2) l.last l'.last
def Asked (p : Place) (y y' : Request (On T) × ℕ) : Prop :=
  y'.2 = y.2 % 256 ∧ X.Stays b (·.request X.G y.1) y'.1 ∧ y'.1.ct.secret = .kept p y'.1.K y'.2 (y.2 / 256) ∧ y.2 / 256 < F.cap
structure Local (p : Place) (x x' : Local (On T)) : Prop where
  seat : x'.seat = x.seat.map fun y => (X.G.com y.1, y.2)
  gen : Option.Rel (fun g g' => X.Stays b (·.genesis X.G g) g') x.gen x'.gen
  gone : x'.gone = x.gone
  count : x'.count = x.count
  view : x'.view = x.view
  kept : ∀ K j, x'.kept (X.G.com K) j = x.kept K j
  runs : ∀ n, Option.Rel (X.Run b p) (x.runs n) (x'.runs n)
  firsts : X.Maps b (fun _ => Eq) x.firsts x'.firsts
  rows : List.Forall₂ (fun y y' => X.Name b y.1 y'.1 ∧ X.Stored b y.2 y'.2) x.rows x'.rows
  setups : X.Maps b (fun _ => X.Setup b ((x.seat.map (·.2)).getD 0)) x.setups x'.setups
  works : X.Maps b (fun _ => X.Work b) x.works x'.works
  salt : Option.Rel (fun y y' => X.Stays b (·.nonce X.G y.1) y'.1 ∧ X.Name b y.2.1 y'.2.1 ∧ X.Name b y.2.2 y'.2.2) x.salt x'.salt
  loads : X.Maps b (fun _ => X.Load b) x.loads x'.loads
  asked : ∀ n, Option.Rel (X.Asked b p) (x.asked n) (x'.asked n)
  claims : List.Forall₂ (fun y y' => y'.1 = X.G.com y.1 ∧ y'.2.1 = y.2.1 ∧ X.Name b y.2.2.1 y'.2.2.1 ∧ y'.2.2.2 = y.2.2.2) x.claims x'.claims
  cells : ∀ j, X.Maps b (fun _ y y' => y'.1 = y.1 ∧ Option.Rel (X.Key b) y.2 y'.2) (x.cells · j) (x'.cells · j)
  caps : ∀ K j m, x'.kept K j = some m → b.Has (.cap (.kept p K j m))
structure Rel (s s' : State (On T)) : Prop where
  place : ∀ p, X.Local b p (s.place p) (s'.place p)
  bound : List.Forall₂ (fun y y' => X.Key b y.1 y'.1 ∧ y'.2 = y.2) s.bound s'.bound
  births : ∀ g, Option.Rel (fun x x' => X.Stays b (·.birth X.G x) x') (s.births g) (s'.births g)
  gens : ∀ σ, Option.Rel (fun x x' => X.Stays b (·.genesis X.G x) x') (s.gens σ) (s'.gens σ)
  chain : ∀ σ, s'.chain σ = (s.chain σ).map X.G.block
  accepted : ∀ j, X.Maps b (fun _ => X.Setup b j) (s.past.accepted · j) (s'.past.accepted · j)
  lost : s'.past.lost = s.past.lost
  triggers : s'.past.triggers = s.past.triggers.map fun y => (y.1, X.G.com y.2)
/-- The keys of the nodes of the set-up with the name `n`. -/
def Seeds (n : ℕ) (f f' : Finset ℕ → KeyMoves.Key (On T)) : Prop := ∀ K kind L h list, n = X.G.H (.su (X.G.H (.rid (.setup K kind L) h)) list) →
  ∀ W ∈ (X.G.D.forest K kind L).nodes, X.Key b (f W) (f' W)
structure Named (m m' : Named (On T)) : Prop where
  points : X.Maps b (fun _ => Eq) m.points m'.points
  seeds : X.Maps b (X.Seeds b) m.seeds m'.seeds
  pieces : X.Maps b (fun _ => Eq) m.pieces m'.pieces

/-! ## Terms and the course of the table game -/
variable (s : State (On T)) (tr : List (State (On T)))
/-- No place binds a cell under this salt from now on. -/
def Spent (k : KeyMoves.Key (On T)) : Prop := k ∈ s.bound.map (·.1) ∨ ∀ p rid K u, k = KeyMoves.saltOf X.G.D p rid K u → p < F.n →
  Passed (s :: tr) rid ∨ ∃ m r, Was (s :: tr) p m r ∧ 2 ≤ r.step ∧ r.rid = rid ∧ r.me.new = true ∧ (s.place p).runs m = none
/-- No honest place sends keys under this stream. -/
def Idle (k : KeyMoves.Key (On T)) : Prop :=
  (∃ a g x K kind L h, k = .prf a (X.G.H (.send (X.G.H (.rid (.setup K kind L) h)) g x)) ∧ X.G.host K g = none) ∨
  ∃ a q h R c, k = .prf a (X.G.H (.saltPad q h R c)) ∧ F.n ≤ h
/-- An honest place tests no tag on this word. -/
def Stale (w : Word (On T)) : Prop := (∃ i j th c y, w = .tag 2 i j th c (.part y) ∧ ¬ X.G.Takes th j) ∨
  ∃ q t a, w = .answer q t a ∧ (q.K.line q.asker).isSome ∧ X.G.host q.K q.asker = none
/-- What holds of a term in the book of the namer. -/
def Sound : Term T → Prop
  | .hash (.order o) => ∀ nc ∈ o.salts, F.n ≤ nc.1 ∨ nc.2 < (s.place nc.1).count
  | .seal k => k ∈ s.bound.map (·.1)
  | .cell k _ => X.Spent s tr k
  | .pad k _ => s.Knows X.G.D k ∨ X.Idle k
  | .cover k i x => ∃ w ∈ s.logs.wraps, w.stream = k ∧ w.keys[i]? = some x
  | .cap k | .sec k => ∀ p K j n, k = .kept p K j n → n < (s.place p).count ∧ K.Ok X.G.D ∧ (s.place p).seat.isSome ∧ (K.line j).isSome
  | _ => True
/-- What holds of a term that the translator has read. -/
def Open : Term T → Prop
  | .key k => s.Knows X.G.D k
  | .nonce p n => n < (s.place p).count
  | .mac k n => s.Knows X.G.D k ∨ (k, n) ∈ s.logs.tags ∨ ∃ w, n = X.G.H w ∧ X.Stale w
  | _ => True
/-- The terms that the translator reads in the move in which they are named. -/
def Prompt : Term T → Prop | .pad .. | .cover .. | .cap _ => True | _ => False
/-- The slots that were read, against the seats and counts on symbols. -/
structure Linked (u : Store F) : Prop where
  early : ∀ x, (u.links x).isSome → x.2.1.val < (s.place x.1).count
  slot : ∀ p own i K j n x, (s.place p).seat = some (X.G.com own, i) → slot X.G.P F p own K j n = some x → let k := KeyMoves.Key.kept p (X.G.com K) j n
    u.book.Has (.cap k) → u.links x = some ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)
/-- The namer and both states, apart from the translator. -/
structure Base (C : Picks (On T)) (k : ℕ → T.V) (u : Store F) (s s' : State (On T)) (tr : List (State (On T))) : Prop where
  wf : X.Wf u
  good : X.Good u.book
  zero : 0 ∈ X.miss ∧ 0 ∈ X.lost
  rel : X.Rel u.book s s'
  sealed : ∀ y, y ∈ u.book.sealed ↔ y ∈ s'.bound
  sigs : ∀ y ∈ u.signed, ∃ n, (y.1, n) ∈ s'.logs.sigs ∧ X.Name u.book y.2 n
  sound : ∀ σ, u.book.Has σ → X.Sound s' tr σ
  linked : X.Linked s' u
  trace : Trace X.G.D (X.G.picks C) k (s' :: tr)
end Case

end KeyMoves.Bytes
