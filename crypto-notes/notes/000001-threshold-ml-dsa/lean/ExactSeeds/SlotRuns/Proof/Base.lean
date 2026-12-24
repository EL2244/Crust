import ExactSeeds.SlotRuns.Statement.Simulator
import ExactSeeds.Proof.Rules
import Common.Tools.OracleTable
/-! The data of one game, paths of views, true replies, lucky coins, and the table of the oracle. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open ExactSeeds.Proof (chalOf hintOf)
open scoped ENNReal

/-- The data of one game. -/
structure Setup where
  (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (cap k : ℕ) (a : Rho × Mat) (s : Pair)
  (fits : G.Fits C k)

namespace Setup
variable (X : Setup)
abbrev A : Mat := X.a.2
abbrev t : Vec 6 Fq := image X.a.2 X.s
abbrev pk : Online.Key := (X.a, image X.a.2 X.s)
abbrev St := Protocol.State X.Γ.N (Held X.ρ)
abbrev Mem := X.G.Mem X.ρ
abbrev Tb := Tab (Hash.Ans (G := X.G))

/-! ## Paths of views -/

/-- The challenges after the reply `e`. -/
def ch (u : X.G.Sight) (e : X.G.Msg) : ℕ → Bytes × Chal := chalOf X.Γ X.H X.pk u.req (u.view ++ [u.said X.t e]).head?
/-- The view after the reply `e` and the answer `y` of the chain. -/
def next (u : X.G.Sight) (e : X.G.Msg) (y : X.G.Dg × X.G.Coins) : X.G.Sight := u.next X.t e (X.ch u e) y
/-- A party with the view `u` may take the reply `e` with the answer `y`. -/
def Takes (u : X.G.Sight) (e : X.G.Msg) (y : X.G.Dg × X.G.Coins) : Prop := u.Goes X.t ∧ u.keep X.t e = e ∧ ¬ u.Stops X.t y.2
/-- One round. -/
def Follows (u v : X.G.Sight) : Prop := ∃ e y, X.Takes u e y ∧ v = X.next u e y
/-- Any number of rounds. -/
abbrev After := Relation.ReflTransGen X.Follows
/-- A first view, of a request within the caps that names no attempt twice. -/
def First (u : X.G.Sight) : Prop := u.req.attempts.length ≤ X.G.most ∧ u.req.attempts.Nodup ∧ ∃ m : X.Mem, u = m.first u.req u.plan u.g
/-- A view that a path from a first view reaches. -/
def Grown (u : X.G.Sight) : Prop := ∃ u₀, X.First u₀ ∧ X.After u₀ u

/-! ## Values -/

/-- The values of all wires, and all streams. -/
structure Vals where (val : (c : Rg) → Wire c → c.V) (t : X.G.Streams)
variable {X}
/-- The hands of values on an attempt, and the one hand that stands in all slots. -/
def Vals.hand (V : X.Vals) (s : X.G.Seen) : X.G.Hands := Engine.hand (wires V.val 0 none) V.t s.tag none
def Vals.flat (V : X.Vals) (s : X.G.Seen) : X.G.Hand := V.hand s X.G.base
/-- The true reply of a place. -/
def Vals.truth (V : X.Vals) (s : X.G.Seen) (one : Bool) : X.G.One := fun y => y.pr (∑ n, s.term X.A (V.hand s) one y n)
/-- All rows of the ring under the check are zero. -/
def Vals.Rows (V : X.Vals) (s : X.G.Seen) (short : Bool) (k : Check) (c : Rg) : Prop :=
  ∀ x, Covers short k c x → ∑ n, s.row X.A (V.hand s) c x n = 0
/-- The kept values of the levels below `n` are true. -/
def Vals.Kept (V : X.Vals) (s : X.G.Seen) (one : Bool) (c : Rg) (n : ℕ) : Prop :=
  ∀ (i : Fin X.G.deep) (m : Fin 14), i.val < n → m.val + 2 < 2 * (X.G.blocks one c).getD i 0 →
    s.got (.level c i m) = V.truth s one (.level c i m)
/-- The error of the claim after `n` levels. -/
def Vals.error (V : X.Vals) (s : X.G.Seen) (one : Bool) (c : Rg) (n : ℕ) : X.G.K c :=
  (s.folded X.A (V.hand s) one c n).error ((X.G.blocks one c).drop n).prod
/-- In the ring `c` the view is true for the check `k` on the attempt at position `a`. -/
def Vals.True (V : X.Vals) (u : X.G.Sight) (k : Check) (a : ℕ) (c : Rg) : Prop :=
  V.Rows (u.seen a) (X.Γ.short u.req) k c ∧ (Folds X.Γ k c → V.Kept (u.seen a) u.one c (X.G.blocks u.one c).length ∧
    ∀ n, (u.seen a).got (.opened c n) = V.truth (u.seen a) u.one (.opened c n))
/-- The values of the tested wires. -/
def Vals.tested (V : X.Vals) (u : X.G.Sight) (k : Check) (a : ℕ) (c : Rg) (i : Option X.G.Sl) : X.G.K c :=
  ∑ n, (u.seen a).tested X.A (V.hand (u.seen a)) u.one k u.last c i n
/-- The coins of this call are lucky: weights hide a false row, or the coin of a level hides an error or a false kept value. -/
def Vals.Luck (V : X.Vals) (u : X.G.Sight) (e : X.G.Msg) (y : X.G.Dg × X.G.Coins) : Prop :=
  let v := X.next u e y
  ∃ c, (∃ a, v.level X.t c = some (a, 0) ∧ ¬ V.Rows (v.seen a) false .first c ∧ V.error (v.seen a) v.one c 0 = 0) ∨
    (∃ k a, v.check X.t = some (k, a) ∧ ¬ Folds X.Γ k c ∧ ¬ V.Rows (v.seen a) (X.Γ.short v.req) k c ∧ V.tested v k a c none = 0) ∨
    ∃ a n, u.level X.t c = some (a, n) ∧ V.error (v.seen a) v.one c (n + 1) = 0 ∧
      ¬ (V.error (v.seen a) v.one c n = 0 ∧ (V.Kept (v.seen a) v.one c n → V.Kept (v.seen a) v.one c (n + 1)))
/-- A path with no lucky call. -/
inductive Vals.Fair (V : X.Vals) : X.G.Sight → Prop
  | first {u} : X.First u → V.Fair u
  | next {u e y} : V.Fair u → X.Takes u e y → ¬ V.Luck u e y → V.Fair (X.next u e y)

/-! ## The table of the oracle -/

/-- The digest that an answer gives. -/
def gives : (z : X.G.Hash) → z.Ans → X.G.Dg | .name _, g => g | .chain .., y => y.1
variable (X)
/-- The request lies within the caps, names no attempt twice, names batches that have gone on, and names attempts of these batches. -/
def Named (m : X.Mem) (r : RunReq X.Γ.N) : Prop :=
  r.attempts.length ≤ X.G.most ∧ r.gates.length ≤ X.G.most ∧ r.attempts.Nodup ∧
    (∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16 ∧ m.digest y.1 ≠ none) ∧
    ∀ y ∈ r.attempts, ∃ q, m.reqs[y.1]? = some q ∧ y.2 < q.attempts.length
/-- One round whose call the table holds. -/
def Steps (T : X.Tb) (u v : X.G.Sight) : Prop :=
  ∃ e y, X.Takes u e y ∧ T (.chain (u.round + 1) u.g e) = some y ∧ v = X.next u e y
/-- The table holds all calls from the name to the view. -/
def Leads (m : X.Mem) (T : X.Tb) (u : X.G.Sight) : Prop :=
  ∃ r l g, X.Named m r ∧ T (.name (m.naming r l)) = some g ∧ Relation.ReflTransGen (X.Steps T) (m.first r l g) u
/-- No two calls gave one digest, and no two batches have one, also under offers. -/
structure Tidy (m : X.Mem) (T : X.Tb) : Prop where
  calls : ∀ z z' y y', T z = some y → T z' = some y' → gives z y = gives z' y' → z = z'
  batches : ∀ b b' g, m.digest b = some g → m.digest b' = some g → b = b'
  offers : ∀ b g y, m.digest b = some g → m.offers g = some y → y.b = b
/-- No call on a path of the table was lucky. -/
def Safe (m : X.Mem) (T : X.Tb) (V : X.Vals) : Prop :=
  ∀ u e y, X.Leads m T u → X.Takes u e y → T (.chain (u.round + 1) u.g e) = some y → ¬ V.Luck u e y
/-- A new answer gives a digest that another call gave, or that this or an earlier call of the chain holds. -/
def ClashCall (T : X.Tb) (z : X.G.Hash) (y : z.Ans) : Prop :=
  (∃ z' y', T z' = some y' ∧ gives z' y' = gives z y) ∨
    ∃ r e, T (.chain r (gives z y) e) ≠ none ∨ z = .chain r (gives z y) e
/-- The digest of a new offer is that of a batch or of another offer, or stands in a name within the caps that was called. -/
def ClashDraw (m : X.Mem) (T : X.Tb) (g : X.G.Dg) : Prop :=
  (∃ b, m.digest b = some g) ∨ m.offers g ≠ none ∨ ∃ x : X.G.Named, T (.name x) ≠ none ∧ x.attempts.length ≤ X.G.most ∧ x.gates.length ≤ X.G.most ∧
    ∃ y ∈ x.attempts ++ x.gates, y.1 = g
/-- A bad step from the memory `m` and the table `T` to `m'`, `T'` and the values `V'`, where `d` is the digest that the step drew. -/
def Break (m : X.Mem) (T : X.Tb) (d : Option X.G.Dg) (m' : X.Mem) (T' : X.Tb) (V' : X.Vals) : Prop :=
  (∃ z y, T z = none ∧ T' z = some y ∧ X.ClashCall T z y) ∨ (∃ g, d = some g ∧ X.ClashDraw m T g) ∨ ¬ X.Safe m' T' V'
end Setup
end ExactSeeds.SlotRuns.Proof
