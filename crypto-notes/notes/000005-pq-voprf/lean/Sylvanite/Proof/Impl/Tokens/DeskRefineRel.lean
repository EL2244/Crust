import Sylvanite.Proof.Impl.Tokens.DeskParts
import Sylvanite.Proof.Impl.Tokens.IndIdeal
import Sylvanite.Proof.Impl.Tokens.VisitsRefineCore
/-! The rules of desk.rs over the simulator of whole clients, and the ideal client: the relation. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)

variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists}

/-- All that is fixed in a run. -/
structure Ctx (S : Scheme Q R Leak) (Λ : Keys.Lists) where
  X : S.ClientSim
  H : ∀ q, R q
  F : Feed Λ
  l : Limits
  (D P w o : ℕ)
  k : Kind
  ok : accept.Config → Prop
  (code : U8)
  short : Bytes → Comp Q R (Option Bytes)
  mac : Bytes → Bytes → Comp Q R Bytes
  r : ℕ∞
  keeps : Keeps X mac short H
  sound : Consistent F D P k ok w o

abbrev Bl (S : Scheme Q R Leak) (X : S.ClientSim) := Blinded S.CK X.St
abbrev Left (X : S.ClientSim) (Λ : Keys.Lists) := Hall Λ × ((ℕ → Whole) × Ind.Notes) × Bl S X
abbrev Right (X : S.ClientSim) (Λ : Keys.Lists) := (Ideal Λ × Counts × (ℕ → Note)) × Bl S X

variable (Z : Ctx S Λ)

noncomputable def Ctx.under : ∀ q : Obs leakage, ((ℕ → Whole) × Ind.Notes) × Bl S Z.X →
    Comp Q R (q.Ans × ((ℕ → Whole) × Ind.Notes) × Bl S Z.X) :=
  Tok.Ind.right Z.k Z.r Z.l 300 Z.code Z.mac Z.short (fun _ => True) Z.X
noncomputable abbrev Ctx.sim := simulation Z.l Z.D Z.P Z.k Z.ok Z.code Z.X.one Z.short (rom Q R) Leak
noncomputable def Ctx.left : ∀ q : Query Λ, Left Z.X Λ → Comp Q R (q.Ans × Left Z.X Λ) :=
  stack Z.under (hall Z.F Z.l Z.D Z.P Z.ok)
noncomputable def Ctx.right : ∀ q : Query Λ, Right Z.X Λ → Comp Q R (q.Ans × Right Z.X Λ) :=
  stack (core Z.X false Z.r) (ideal Z.F Z.l Z.D Z.P Z.k Z.sim)

/-- What clients share: time, keys issued, and the keys that the OPRF holds. -/
structure Env where
  t : ℕ
  issued : Issued
  held : Bytes → Prop

def env (x : Left Z.X Λ) : Env := ⟨x.1.now.1, x.1.issued, fun r => (x.2.2.keys.lookup r).isSome⟩

structure Globe (w : Hall Λ) (σ : Ind.Notes) (c : Bl S Z.X) (s : Ideal Λ) (σ' : Counts) (c' : Bl S Z.X) : Prop where
  now : s.now = w.now ∧ σ.time = w.now.1 ∧ w.now.1 < 2 ^ 62 ∧ Z.F.Reached w.now
  keys : s.issued = w.issued ∧ s.newest = w.newest
  counts : σ.users = w.count ∧ σ'.users = w.count ∧ σ'.starts = σ.starts
  chosen : ∀ t r, (t, r) ∈ σ.chosen ↔ ∃ m, t = (m + 1) * Z.P ∧ w.issued m = some r
  core : c.sessions = c'.sessions ∧ c.rejected = c'.rejected ∧ ∀ r, c.keys.lookup r = c'.keys.lookup r
  selects : ∀ m ref, w.issued m = some ref → ∃ n, m = n + 1 ∧ n ≤ era Z.P w.now.1 ∧ Selects Z.P Z.k w.now.2 n ref
  newest : (w.newest = none → ∀ m, w.issued m = none) ∧
    ∀ ref ∈ w.newest, ∃ m, w.issued m = some ref ∧ ∀ m', (w.issued m').isSome → m' ≤ m

/-- The record 1 for the token key `ref`. -/
def Stored (sealed : Bool) (no : ℕ) (ref b : Bytes) : Prop :=
  ∃ pk l ck sh, Gives Z.H (S.validate pk (some ref)) (l, some ck) ∧ Gives Z.H (Z.short pk) (some sh) ∧
    pk.length ≤ Z.k.maxPublicKey ∧ sh.length ≤ Z.k.maxPublicKey ∧ if sealed then ∃ tag,
      Gives Z.H (Z.mac (.replicate no 0) (Client.keyText L ⟨Z.k.value, ref, 0, 0⟩)) tag ∧ b = sh ++ tag else b = pk

def times (b : Bytes) : List ℕ := (Rec.readTimes b).getD []
/-- The mark of the period, the cells that have it, and the sessions on the count that began in period `m`. -/
def tick (t : ℕ) : ℕ := era Z.P t * Z.P + 1
def marks (t : ℕ) (dir : Bytes) : ℕ := (times dir).count (tick Z t)
def counted (m : ℕ) (count : Bytes) : ℕ := (times count).countP (· / Z.P = m)

structure Settings (c : accept.Config) (lead : ℕ) : Prop where
  ok : Client.ConfigOk (cfgV (completed c))
  kind : (cfgV (completed c)).kind = Z.k
  period : (cfgV (completed c)).period = Z.P ∧ Z.P ≤ 2 ^ 32
  window : (cfgV (completed c)).window = Z.w
  cells : (cfgV (completed c)).cells.length = c.cells.length ∧ 2 * c.cells.length ≤ (cfgV (completed c)).failures
  heads : (heads c).Nodup
  lead : lead ≤ Z.D

/-- The records of a client after `N` inputs. -/
structure Records (e : Env) (N : ℕ) (c : accept.Config) (lead : ℕ) (u : Shelf) (a : Whole) : Prop where
  dir : (Rec.readTimes a.dir).isSome ∧ a.dir.length ≤ 130 ∧ (times a.dir = [] ∨ (times a.dir).length = c.cells.length) ∧
    ∀ m ∈ times a.dir, m ≤ tick Z e.t
  count : (Rec.readTimes a.count).isSome ∧ a.count.length ≤ 8194 ∧ (∀ x ∈ times a.count, x / Z.P ≤ era Z.P e.t) ∧
    (∀ m, counted Z m a.count ≤ c.cells.length) ∧ counted Z (era Z.P e.t) a.count ≤ marks Z e.t a.dir
  key : (u.key = none → a.key = []) ∧ ∀ ref ∈ u.key, (∃ m, e.issued m = some ref) ∧ e.held ref ∧
    Stored Z (cfgV (completed c)).sealed a.no ref a.key
  lease : u.lease.2 ≤ e.t + lead + 4200 ∧ (u.lease.2 ≠ 0 → 1 ≤ e.t)
  version : ∀ s, (a.stock s).version ≤ N
  tokens : ∀ s, ∀ x ∈ (a.stock s).held, x.inp.kind = Z.k.value ∧ (pileOf x).1 ∈ heads c ∧ ∃ m, x.ends = (m + 1) * Z.P ∧
    m % 3 = s ∧ m ≤ era Z.P e.t + 1 ∧ ∃ ref, e.issued m = some ref ∧ x.inp.keyId = sha256 ref
  few : ∀ s y, (a.stock s).held.countP (pileOf · = y) ≤ 31

def stageOf : Phase → Stage
  | .idle => .idle | .bar => .barring | .list => .list | .peek => .peek | .hold => .take | .unbar => .unbar
  | .barred => .barred | .release => .release | _ => .pass

def opOf : Phase → Option U8
  | .idle => none | .look | .take => some 0#u8 | .bar | .read | .clear => some 3#u8 | _ => some 1#u8

def life (op : U8) : ℕ := if op = 1#u8 then 3600 else 300
/-- The object can still act. -/
def Live (t : ℕ) (j : Job) : Prop := t ≤ j.began + life j.op
abbrev Within' (p : Phase) (a b : Phase) : Prop := a.ctorIdx ≤ p.ctorIdx ∧ p.ctorIdx ≤ b.ctorIdx
def Holding (j : Job) : Prop := Within' j.phase .unbar .release

def outOf : Client.End Unit Unit → Out | .count n => .count n | .fail e => .fail e | .show _ => .file

/-- A result that has a Rust value. -/
def Mild : Client.End Unit Unit → Prop | .count n => n ≤ 31 | .fail e => ∃ x, errV x = e | .show _ => False

/-- A wallet as read, against the stored one. -/
def Snap (fresh : Bool) (old now : Stock) : Prop := if fresh then old = now else old.version < now.version

/-- Position and action of the machine in each phase. `n` is the reading at the start. -/
def Doing (e : Env) (c : Client.Config L) (n : ℕ) (a : Whole) (j : Job) (z : Note) (b : Busy) : Prop :=
  let live := Live e.t j
  let is (pos : Pos) (act : Client.Action Unit Unit Stock) := b.pos = pos ∧ b.todo = rust act ∧ b.swap = writes act
  let p₀ := Client.plan c 1 j.cell n
  let p : Client.Plan := { p₀ with key := z.key, url := z.url }
  let new (old : Bytes) := L.writeTimes (Client.marked (times old) c.cells.length j.cell (Client.tick c n))
  let marked (old : Bytes) := (Rec.readTimes old).isSome ∧ old.length ≤ 130 ∧ (times old)[j.cell.val]? ≠ some (Client.tick c n) ∧
    (live → if j.fresh .marks then old = a.dir else marks Z e.t old < marks Z e.t a.dir)
  let room := live → counted Z (era Z.P e.t) a.count < marks Z e.t a.dir
  let got (k : Entry) := List.replicate (Visits.batch c) (Visits.blank c p k)
  let keyed (f : Entry → Prop) := ∃ k, z.key = some k ∧ f k
  match j.phase with
  | .idle | .release => False
  | .look => is (.takeRead (Client.plan c 0 j.cell n)) .readW
  | .take => ∃ x old, let y := Client.pick Z.k.value (Client.plan c 0 j.cell n) old.held
      y.1 = some x ∧ is (.takeSwap x) (.swapW old ⟨old.version + 1, y.2⟩) ∧ Snap (j.fresh .wallet) old (a.stock j.shelf)
  | .bar | .read => is .forgetRead .readW
  | .clear => ∃ old, is .forgetSwap (.swapW old ⟨old.version + 1, []⟩) ∧ Snap (j.fresh .wallet) old (a.stock j.shelf)
  | .marks => is (.dueRead p₀) (.read 0)
  | .list => ∃ old, is (.list p₀ old (new old)) .list ∧ marked old
  | .peek | .hold | .unbar | .mark => ∃ old, is (.dueSwap p) (.swap 0 old (new old)) ∧ marked old
  | .key => keyed fun k => is (.keyRead p k) (.read 1) ∧ room
  | .fetch => keyed fun k => ∃ old, is (.keyGet p k old) (.get (Client.keyUrl c k) Z.k.maxPublicKey) ∧ room ∧
      old.length ≤ 2 ^ 24 ∧ (live → old = a.key)
  | .keep => keyed fun k => ∃ old y, is (.keySwap p k) (.swap 1 old y) ∧ room ∧ old.length ≤ 2 ^ 24 ∧ (live → old = a.key) ∧
      e.held k.key ∧ Stored Z c.sealed a.no k.key y
  | .count => keyed fun k => is (.beginRead p k 0) (.read 3) ∧ room
  | .raise => keyed fun k => ∃ old, is (.beginSwap p k 0) (.swap 3 old (L.writeTimes (Client.recent (times old) n ++ [n]))) ∧ room ∧
      old.length ≤ 8194 ∧ (Client.recent (times old) n).length < c.failures ∧
      b.asked + j.began = z.asked + n ∧ (live → old = a.count)
  | .post => keyed fun k => b.pos = .post p k (.replicate (Visits.batch c) ()) ∧ (b.todo matches .Post ..) ∧ b.swap = none ∧
      b.opened = z.opened ∧ b.drawn
  | .shelf => keyed fun k => is (.addRead p (got k)) .readW ∧ b.drawn
  | .barred | .add => keyed fun k => ∃ old, is (.addSwap p (got k)) (.swapW old (Visits.added Z.k old p (got k))) ∧ b.drawn ∧
      Snap (j.fresh .wallet) old (a.stock j.shelf)
  | .tally => ∃ y, Mild y ∧ z.result = outOf y ∧ is (.refundRead n y 0) (.read 3) ∧ b.drawn
  | .refund => ∃ y old, Mild y ∧ z.result = outOf y ∧ is (.refundSwap n y 0) (.swap 3 old (L.writeTimes ((times old).erase n))) ∧
      b.drawn ∧ old.length ≤ 8194 ∧ (live → old = a.count)

/-- An operation under way. -/
structure Busy' (e : Env) (c : accept.Config) (lead : ℕ) (u : Shelf) (a : Whole) (h : ℕ) (cl : Clerk) (j : Job) (z : Note) : Prop where
  op : opOf j.phase = some j.op
  began : cl.began = j.began + lead ∧ j.began ≤ e.t + 300
  shelf : cl.shelf = j.shelf
  last : cl.last = if j.phase = .raise then min (cl.began + 3600) (z.asked + lead + 300) else cl.began + life j.op
  cell : j.op ≠ 3#u8 → j.cell.val < c.cells.length
  shown : j.op = 0#u8 → j.shelf = cl.began / Z.P % 3
  due : j.op = 1#u8 → 3600 ≤ cl.began % Z.P ∧ cl.began % Z.P < Z.P - 7200 ∧ j.shelf = (cl.began / Z.P + 1) % 3
  /-- Once the list is read: from `peek` to `add`. -/
  key : Within' j.phase .peek .add → z.url.length ≤ 2 ^ 18 ∧ ∀ k ∈ z.key, L.entryOk k = true ∧ k.kind = Z.k.value ∧
    e.issued (cl.began / Z.P + 1) = some k.key
  mem : Within' j.phase .marks .mark → (a.seats true (3 * h + cl.shelf)).mem = {}
  none : Within' j.phase .marks .raise → z.opened = []
  hold : j.phase = .hold → if j.fresh .lease then u.lease = (cl.version, cl.till) ∧ u.lease.2 < e.t + lead + 300 else cl.version < u.lease.1
  lease : Holding j → Live e.t j → u.lease = (cl.version + 1, cl.began + 3900)
  bar : Within' j.phase .mark .barred → Live e.t j → j.fresh .bar = !u.bar
  release : j.phase = .release → (∀ n, passed n cl.todo = some z.result) ∧ z.result.ends
  doing : j.phase ≠ .release → ∃ b, (a.seats true (3 * h + cl.shelf)).busy = some b ∧ b.began.val = cl.began ∧ cl.todo = b.todo ∧
    (Within' j.phase .marks .raise → b.drawn = false ∧ b.opened = []) ∧     Doing Z e (cfgV (completed c)) cl.began a j z b

/-- The object `h` on both sides. -/
structure Tab' (e : Env) (c : accept.Config) (lead : ℕ) (u : Shelf) (a : Whole) (h : ℕ) (cl : Clerk) (j : Job) (z : Note) : Prop where
  same : j.owner = cl.owner ∧ j.op = cl.op ∧ j.site = cl.site ∧ cl.op ∈ [0#u8, 1#u8, 3#u8] ∧ cl.dead = false
  stage : cl.stage = stageOf j.phase
  shelf : cl.shelf < 3
  holds : (cl.op = 1#u8 → j.phase ≠ .idle → (cl.holds ↔ Holding j)) ∧ (cl.op ≠ 1#u8 ∨ j.used = false → cl.holds = false)
  visit : cl.op = 0#u8 → if j.used then (a.seats true (3 * h + cl.shelf)).mem.shown else
    ∀ s < 3, (a.seats true (3 * h + s)).mem.shown = false
  once : cl.op ≠ 0#u8 → j.used = cl.started ∧ (j.used = false → j.phase = .idle ∧ z.opened = [] ∧ ∀ s < 3, (a.seats true (3 * h + s)).mem = {})
  busy : j.phase ≠ .idle → Busy' Z e c lead u a h cl j z

structure Knit (N : ℕ) (x : Left Z.X Λ) (y : Right Z.X Λ) : Prop where
  glob : Globe Z x.1 x.2.1.2 x.2.2 y.1.1 y.1.2.1 y.2
  bare : ∀ n, (x.1.users n).cfg = none → x.1.users n = {} ∧ x.2.1.1 n = {} ∧ y.1.1.clients n = none
  client : ∀ n c lead, (x.1.users n).cfg = some (c, lead) → (x.2.1.1 n).cfg = some (c, lead.val) ∧ Settings Z c lead ∧
    Records Z (env Z x) N c lead (x.1.users n) (x.2.1.1 n) ∧
    y.1.1.clients n = some (c, (x.1.users n).mem Z.P (x.2.1.1 n) x.1.newest x.1.now.1 (c, lead))
  free : ∀ h, x.1.clerks h = none → y.1.1.jobs h = none ∧ (y.1.2.2 h).opened = [] ∧
    ∀ n, ∀ s < 3, ((x.2.1.1 n).seats true (3 * h + s)).mem = {}
  tab : ∀ h cl, x.1.clerks h = some cl → ∃ j c lead, y.1.1.jobs h = some j ∧ (x.1.users cl.owner).cfg = some (c, lead) ∧
    Tab' Z (env Z x) c lead (x.1.users cl.owner) (x.2.1.1 cl.owner) h cl j (y.1.2.2 h)
  /-- Of the live refills of one client, at most one has the lease. -/
  one : ∀ h h' j j', y.1.1.jobs h = some j → y.1.1.jobs h' = some j' → j.owner = j'.owner → Holding j → Holding j' →
    Live x.1.now.1 j → Live x.1.now.1 j' → h = h'

/-- One input. -/
def Tied (q : Query Λ) (N : ℕ) (x : Left Z.X Λ) (y : Right Z.X Λ) : Prop :=
  Lf Z.H (fun o o' => o.1 = o'.1 ∧ Knit Z (N + cost q) o.2 o'.2) (Z.left q x) (Z.right q y)

/-- A step of an object in the phase `p` that is admitted and in time. -/
def Goes (p : Phase) : Prop := ∀ {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} (Z : Ctx S Λ) N x y h (r : Reply) j c, N < 2 ^ 63 → Knit Z N x y →
  y.1.1.jobs h = some j → y.1.1.clients j.owner = some c → j.phase = p → r.jitter ≤ 300 →
  (p = .list → Z.F.Admits x.1.now r) → x.1.now.1 + r.jitter ≤ j.began + life j.op → Tied Z (.go h r) N x y

/-- A start of the operation `op`. -/
def Starting (op : U8) : Prop := ∀ {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} (Z : Ctx S Λ) N x y h field jit j, N < 2 ^ 63 → Knit Z N x y →
  y.1.1.jobs h = some j → j.op = op → Tied Z (.start h field jit) N x y

/-- The other inputs. -/
def Others : Prop := ∀ {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} (Z : Ctx S Λ) N x y, Knit Z N x y →
  (∀ n c lead, Tied Z (.setup n c lead) N x y) ∧ (∀ n h op site, Tied Z (.make n h op site) N x y) ∧
    (∀ z, Tied Z (.ask z) N x y) ∧ ∀ n, Tied Z (.look n) N x y

end Sylvanite.Tok.Desk
