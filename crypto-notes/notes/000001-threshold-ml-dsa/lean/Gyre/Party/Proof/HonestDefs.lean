import Gyre.Party.Proof.Outputs
import Gyre.Party.Proof.AlgebraBlocks
import Gyre.Party.Proof.AlgebraPoly
import Gyre.Engine.Proof.Natural
/-! # An honest batch: the state of the coordinator and of the members at one node of the program

One program on pairs holds all others. Its first part is a polynomial, whose value at `i` is the share of member `i` and whose
value at 0 is the clear value. Its second part is what the coordinator holds. -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
open Gyre.Engine (Plan)

abbrev Two := Fq[X] × Fq
/-- The share of member `i`, or the clear value at 0. -/
def pt (i : ℕ) (a : Two) : Fq := a.1.eval (i : Fq)
/-- The task, the batch, and the identity, link seed and fresh bytes of each party. -/
structure Cast where (x : Task) (B : Batch) (me : ℕ → Identity) (link fresh : ℕ → Bytes)
variable (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
  (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))) (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
/-- What a member gets in the next round. -/
def delivery (c : Lead) (i : ℕ) : Bytes :=
  (List.range' (c.seen.getD (c.place i) 0) (c.log.length - c.seen.getD (c.place i) 0)).flatMap (c.frame · i)
/-- Each message of the log is short, and the book holds no objection. -/
def Thin (c : Lead) : Prop := (∀ e ∈ c.log, 8 + e.common.length + (e.own.map List.length).sum < 2 ^ 40) ∧ c.book.objections = []
/-- The count of openings after the lock, of key generation or of the current set of attempts, on arrival at a node. -/
def shownOn {S : Type} (P : Plan S) (locked : Bool) (shown : ℕ) : ℕ := match P with
  | .show _ note _ => if ¬ locked then 0 else if note = [] then shown + 1 else 1
  | _ => shown
namespace Cast
variable (K : Cast)
abbrev L : List ℕ := K.B.listed
structure Fine : Prop where
  (sound : Sound O) (sid : K.B.sid.length = 64) (rise : K.L.Pairwise (· < ·))
  (range : ∀ i ∈ K.L, 1 ≤ i ∧ i ≤ 128 ∧ i ∈ K.x.who.all) (f : K.B.f = K.x.who.f) (pos : 1 ≤ K.B.f)
  (many : 2 * K.B.f + 1 ≤ K.x.who.T ∧ K.x.who.T ≤ K.L.length)
def seed (i : ℕ) : Bytes := seedOf O K.x K.link K.fresh K.B i
def hedge (i : ℕ) : Bytes := O.hedgeSeed (K.link i) (K.fresh i) (K.x.name O)
/-- The identity of party `i` in its call number `n`. -/
def id (i n : ℕ) : Identity := { K.me i with fresh := O.hedge (K.hedge O i) n }
/-- The key that `i` deals to `l`, and the keys that a member gets. -/
def key (i l : ℕ) : Bytes := O.dealtKey (K.seed O i) K.B.sid i l
def got (i : ℕ) : List Bytes := K.L.map fun l => if l = i then zeros 32 else K.key O l i
def run (i : ℕ) (V : Bytes) (P : Plan Fq) (locked : Bool) (shown : ℕ) : Run := ⟨K.L, K.got O i, V, P, locked, shown, .none⟩
def all : Request := ⟨K.L, upTo K.L.length⟩
/-- The member is party `i` in this batch. -/
structure Is (i : ℕ) (y : Member) : Prop where
  (task : y.task = K.x) (me : y.me = i) (link : y.link = K.link i) (seed : y.seed = K.seed O i) (batch : y.batch = K.B)
  (hedge : y.hedge = K.hedge O i)
/-- It stands at the node `P` with the view `V`. -/
structure At (i : ℕ) (V : Bytes) (P : Plan Fq) (locked : Bool) (shown seen : ℕ) (ap : Option Bytes) (y : Member) : Prop
    extends K.Is O i y where
  (seen : y.seen = seen) (approved : y.approved = ap) (stored : y.stored = none) (phase : y.phase = .running (K.run O i V P locked shown))
def stmt (V : Bytes) (kind : ℕ) (body : Bytes) : Bytes := O.digest 17 (byte kind :: K.B.sid ++ V ++ body)
/-- The tag of `i` for `l`, and its tags for all others. -/
def tag (i l : ℕ) (y : Bytes) : Bytes := O.tag (O.tagKey (K.key O l i) K.B.sid l i) K.B.sid i l y
def tags (i : ℕ) (y : Bytes) : Bytes := (K.L.filter (· ≠ i)).flatMap (K.tag O i · y)
/-- The parcels of member `i` for the newcomers, and its gift in its call number `n`. -/
def parcels (i : ℕ) (V : Bytes) (v : List Fq) : List Bytes := K.x.target.elim [] fun c => c.all.map fun j =>
  (linkTo O (K.link i) (c.linkKey j)).elim [] fun (ct, secret) =>
    ct ++ pack ((List.range 1280).map fun t => O.givePad secret K.B.sid i j V ct t + v.getD (1280 * (j - 1) + t) 0)
def gift (i n : ℕ) (V : Bytes) (v : List Fq) : Bytes := let D := (K.parcels O i V v).flatMap (O.digest 23)
  8 :: D ++ (K.id O i n).sign O "gyre/given" (O.digest 22 (K.x.name O ++ K.B.sid ++ V ++ D)) ++ (K.parcels O i V v).flatten
/-- The reply and the state of member `i` on arrival at a node. -/
def Entered (i : ℕ) (V : Bytes) (P : Plan Fq) (locked : Bool) (shown seen : ℕ) (ap : Option Bytes) (rep : Bytes) (y : Member) : Prop :=
  match P with
  | .sum v _ => rep = y.parts O (K.run O i V P locked shown) v K.all ∧ K.At O i V P locked shown seen ap y
  | .echo _ => rep = 4 :: K.tags O i (K.stmt O V (if locked then 3 else 1) (zeros 64)) ∧ K.At O i V P locked shown seen ap y
  | .show v _ _ => rep = 5 :: pack v ++ K.tags O i (K.stmt O V (if locked then 3 + shown else 2) (O.digest 19 (pack v))) ∧
      K.At O i V P locked shown seen ap y
  | .tell v k => if K.x.kind = .reshare then (∃ n, rep = K.gift O i n V v) ∧ K.At O i V k locked shown seen ap y
    else rep = 10 :: pack v ∧ K.At O i (O.view V 15 []) k locked shown seen ap y
  | .store rho t s1 => let s := made O K.B.sid V rho t
    rep = [7] ∧ if Ends rho then ∃ n, y.stored = some (⟨s, K.x.who.name O, i, K.x.wide, s1, K.link i⟩,
      7 :: (K.id O i n).sign O "gyre/certificate" (O.digest 6 (K.x.name O ++ (PK.of (rho, E rho) t).encode ++ s.name))) else y.stored = none
  | _ => False
/-- Nobody has lied, fallen silent or objected. -/
structure Calm (c : Lead) : Prop where
  (task : c.task = K.x) (batch : c.batch = K.B) (members : c.members = K.L) (side : c.side = .none) (objections : c.objections = [])
  (lied : ∀ k, c.book.lied.getD k false = false) (silent : ∀ k, c.book.silent.getD k false = false)
  (away : ∀ k, c.away.getD k false = false) (behind : ∀ k, c.behind.getD k false = false) (seen : c.seen.length = K.L.length)
/-- All members have answered the last message. -/
def Caught (c : Lead) : Prop := ∀ i ∈ K.L, c.seen.getD (c.place i) 0 = c.log.length
/-- The coordinator stands at the node `M`, and the next deliveries bring all members there. -/
structure Ready (c : Lead) (xs : ℕ → Member) (V : Bytes) (M : Plan Two) (locked : Bool) (shown : ℕ) (ap : Option Bytes) : Prop where
  (calm : K.Calm c) (mode : c.mode = .running) (view : c.view = V) (plan : c.plan = M.map Prod.snd) (lock : c.locked = locked)
  (count : c.shown = shown) (long : 2 ≤ c.log.length ∧ c.log.length ≤ 2 ^ 20) (thin : Thin c) (clean : ∀ i ∈ K.L, (xs i).stored = none)
  (sums : ∀ v k, M = .sum v k → c.sums = v.map (fun _ => 0) ∧ c.request = K.all)
  (arrive : ∀ i ∈ K.L, ∃ rep y, (xs i).step O H E Ends (some (K.me i)) (delivery c i) = (.ok rep, y) ∧
    K.Entered O E Ends i V (M.map (pt i)) locked shown c.log.length ap rep y)
/-- The state after the sorting of replies that all came. -/
structure Sorted (c d : Lead) : Prop where
  (eq : d = { c with seen := d.seen, sent := d.sent, log := d.log, lacking := [] }) (len : d.log.length = c.log.length)
  (calm : K.Calm d) (caught : K.Caught d) (thin : Thin c → Thin d)
end Cast
/-- The node after sums, with or without a challenge. -/
def Then (V : Bytes) (P : Plan Two) (V' : Bytes) (N : Plan Two) : Prop := (P = N ∧ V' = V) ∨
  ∃ f, P = .coin f ∧ N = f (O.challenge V) ∧ V' = O.view V 14 (pack (List.ofFn (O.challenge V)))
/-- The rest of `Lead.shares` after an opening. -/
def afterOpening (c d : Lead) (own : List Bytes) (o : List Fq) (P : Plan Fq) : Event × Lead :=
  let d := { d with set := Lead.feed (c.shown = 1) d.set o }
  let spent := { d with tried := d.tried + d.set.length }
  match P with
  | .stop => if c.locked then (.exhausted spent.tried, { spent with mode := .over }) else d.vote
  | .lock P => if c.task.kind = .sign then (.ready, ((d.enter H E (.lock P)).send [6] own .running).2)
    else if P matches .stop then d.fail else (d.enter H E (.lock P)).send [6] own .running
  | .show v note P => ((if note = [] then d else spent).enter H E (.show v note P)).send [6] own .running
  | P => (spent.enter H E P).send [6] own .running
end Gyre.Party
