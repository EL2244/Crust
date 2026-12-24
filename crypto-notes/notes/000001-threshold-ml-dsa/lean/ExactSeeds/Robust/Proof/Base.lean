import ExactSeeds.Robust.Statement.Simulation
import ExactSeeds.Robust.Proof.RulesPlan
import Common.Tools.OracleTable
/-! The data of one game on points, paths of views, true replies, lucky coins, and the table of the oracle. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Product Wire)
open scoped ENNReal

/-- The data of one game. -/
structure Setup where
  (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (cap : ℕ) (a : Rho × Mat) (s : Pair) (fits : G.Fits)

namespace Setup
variable (X : Setup)
abbrev C : Finset X.G.H := X.G.corrupt
abbrev A : Mat := X.a.2
abbrev t : Vec 6 Fq := image X.a.2 X.s
abbrev pk : Online.Key := (X.a, image X.a.2 X.s)
abbrev St := State X.Γ (Held X.ρ)
abbrev Mem := X.G.Mem X.ρ
abbrev Tb := Tab (Hash.Ans (G := X.G))
/-- A refused attempt with its last digest and what the party holds on it. -/
abbrev Shut := Refusal X.Γ × X.G.Dg × X.G.Seen

/-! ## Paths of views -/

variable {X} in
/-- The request of a run, or the list of an audit. -/
def _root_.ExactSeeds.Robust.Engine.Sight.key {Γ : Profile} {G : Engine Γ} (u : G.Sight) : Request Γ ⊕ List (Refusal Γ) :=
  match u.task with | .run r _ => .inl r | .audit l => .inr l
/-- The number of attempts of a view. -/
def _root_.ExactSeeds.Robust.Engine.Sight.count {Γ : Profile} {G : Engine Γ} (u : G.Sight) : ℕ :=
  u.key.elim (·.attempts.length) List.length
/-- The challenges after the reply `e`. -/
def ch (u : X.G.Sight) (e : X.G.Msg) : ℕ → Bytes × Chal :=
  u.key.elim (fun r => chalOf X.H X.pk r (u.view ++ [u.said X.t e]).head?) fun _ _ => ([], 0)
/-- The view after the reply `e` and the answer `y` of the chain. -/
def next (u : X.G.Sight) (e : X.G.Msg) (y : X.G.Dg × X.G.Coins) : X.G.Sight := u.next X.t e (X.ch u e) y
/-- A party with the view `u` may take the reply `e` with the answer `y`. -/
def Takes (u : X.G.Sight) (e : X.G.Msg) (y : X.G.Dg × X.G.Coins) : Prop := u.Goes X.t ∧ u.keep X.t e = e ∧ ¬ u.Stops X.t y.2
/-- One round. -/
def Follows (u v : X.G.Sight) : Prop := ∃ e y, X.Takes u e y ∧ v = X.next u e y
/-- Any number of rounds. -/
abbrev After := Relation.ReflTransGen X.Follows
/-- A first view of a run, on a request within the caps that names no attempt twice. -/
def Opening (u : X.G.Sight) : Prop :=
  ∃ (m : X.Mem) (r : Request X.Γ) (l : List X.G.Lay), r.attempts.length ≤ X.G.most ∧ r.attempts.Nodup ∧ u = m.first r l u.g
/-- The reply `e` to the view `u` refuses an attempt, which leaves the entry `z`. -/
def Shuts (u : X.G.Sight) (e : X.G.Msg) (y : X.G.Dg × X.G.Coins) (z : X.Shut) : Prop :=
  ∃ r a, u.key = .inl r ∧ a < r.attempts.length ∧ u.Ends X.t ∧ r.Refuses ((X.next u e y).hints X.t) u.view (u.said X.t e) a ∧
    z = (⟨r, u.view ++ [u.said X.t e], a⟩, y.1, (X.next u e y).seen a)
/-- The list may be audited: at most five distinct attempts under one online set. -/
def Listed (l : List X.Shut) : Prop := l.length ≤ 5 ∧ (l.map (·.1.name)).Nodup ∧ ∀ z ∈ l, ∀ z' ∈ l, z'.1.req.O = z.1.req.O
/-- A first view: of a run, or of an audit on entries that paths from first views of runs leave. -/
def First (u : X.G.Sight) : Prop := X.Opening u ∨ ∃ z zs g, u = auditing X.t z zs g ∧ X.Listed (z :: zs) ∧
  ∀ w ∈ z :: zs, ∃ u₀ u' e y, X.Opening u₀ ∧ X.After u₀ u' ∧ X.Takes u' e y ∧ X.Shuts u' e y w
/-- A view that a path from a first view reaches. -/
def Grown (u : X.G.Sight) : Prop := ∃ u₀, X.First u₀ ∧ X.After u₀ u

/-! ## Values -/

/-- The values of all wires, and all streams. -/
structure Vals where (val : (c : Rg) → Wire c → c.V) (t : X.G.Streams)
/-- The value that a point of the values' ring stands for. -/
def down (c : Rg) : X.G.P c → c.V := invFun (X.G.up c)
variable {X}
/-- The store of values. A wire, a mask and a blind have one value in all slots, and words vanish. -/
def Vals.store (V : X.Vals) : X.G.Store where
  wire c w _ := X.G.up c (V.val c w)
  mask x y _ := ∑ U, y.up (V.t.mask x U y)
  blind x c i _ := ∑ U, V.t.blind x c i U
  word := 0
  tally := 0
/-- The true replies at a place of Table 2, at a level and at Open. -/
def Vals.plain (V : X.Vals) (s : X.G.Seen) (cubic : Bool) (c : Rg) (x : Place X.Γ.σ c) : c.V :=
  X.down c (∑ n, s.part X.A V.store cubic c x n)
def Vals.level (V : X.Vals) (x : X.G.Test) (c : Rg) (n : Fin X.G.deep) (m : Fin 14) : X.G.K c :=
  ∑ s, ∑ k ∈ range ((x.blocks c).drop (n + 1)).prod, (x.atNode X.A V.store c n m s k).1 * (x.atNode X.A V.store c n m s k).2 -
    V.store.mask (x.seen 0).tag (.level x.au c n m) 0
def Vals.opened (V : X.Vals) (x : X.G.Test) (c : Rg) (s : X.G.Sl) : X.G.K c := (x.folded X.A V.store c (x.blocks c).length).X s 0
/-- The true reply of a place on a view. -/
def Vals.truth (V : X.Vals) (u : X.G.Sight) (a : ℕ) : X.G.One
  | .plain c x => V.plain (u.seen a) u.full c x
  | .level _ c n m => V.level (u.test .first a) c n m
  | .opened _ c s => V.opened (u.test .first a) c s
/-- All rows of the ring under the test are zero. -/
def Vals.Rows (V : X.Vals) (x : X.G.Test) (c : Rg) : Prop := ∀ i y, x.covers i c y → ∑ n, (x.seen i).row X.A V.store c y n = 0
/-- The kept values of the levels below `n` are true. -/
def Vals.Kept (V : X.Vals) (x : X.G.Test) (c : Rg) (n : ℕ) : Prop :=
  ∀ (i : Fin X.G.deep) (m : Fin 14), i.val < n → m.val + 2 < 2 * (x.blocks c).getD i 0 → (x.seen 0).got (.level x.au c i m) = V.level x c i m
/-- The error of the claim after `n` levels. -/
def Vals.error (V : X.Vals) (x : X.G.Test) (c : Rg) (n : ℕ) : X.G.K c := (x.folded X.A V.store c n).error ((x.blocks c).drop n).prod
/-- In the ring `c` the test is true. -/
def Vals.True (V : X.Vals) (x : X.G.Test) (c : Rg) : Prop :=
  V.Rows x c ∧ (x.Folds c → V.Kept x c (x.blocks c).length ∧ ∀ s, (x.seen 0).got (.opened x.au c s) = V.opened x c s)
/-- The values of the tested wires. -/
def Vals.tested (V : X.Vals) (x : X.G.Test) (w : (c : Rg) → X.G.Wt c) (c : Rg) (i : Option X.G.Sl) : X.G.K c :=
  ∑ n, x.tested X.A V.store w c i n
/-- The newest weights of the view hide a false row. -/
def Vals.Hidden (V : X.Vals) (v : X.G.Sight) : Prop :=
  ∃ c, (∃ a, v.level X.t c = some (a, 0) ∧ ¬ V.Rows (v.folding X.t) c ∧ V.error (v.folding X.t) c 0 = 0) ∨
    ∃ x, v.check X.t = some x ∧ ¬ x.Folds c ∧ ¬ V.Rows x c ∧ V.tested x v.last c none = 0
/-- The coins of this call of the chain are lucky: weights hide a false row, or the coin of a level hides an error or a false kept value. -/
def Vals.Luck (V : X.Vals) (u : X.G.Sight) (e : X.G.Msg) (y : X.G.Dg × X.G.Coins) : Prop :=
  let v := X.next u e y
  V.Hidden v ∨ ∃ c a n, u.level X.t c = some (a, n) ∧ V.error (v.test .first a) c (n + 1) = 0 ∧
    ¬ (V.error (v.test .first a) c n = 0 ∧ (V.Kept (v.test .first a) c n → V.Kept (v.test .first a) c (n + 1)))
/-- A path with no lucky call since its first view. -/
inductive Vals.Fair (V : X.Vals) : X.G.Sight → Prop
  | first {u} : X.First u → ¬ V.Hidden u → V.Fair u
  | next {u e y} : V.Fair u → X.Takes u e y → ¬ V.Luck u e y → V.Fair (X.next u e y)

/-! ## The table of the oracle -/

/-- The digest that an answer on a name or a chain gives. -/
def gives : (z : X.G.Hash) → z.Ans → Option X.G.Dg
  | .name _, g => some g
  | .audit _, y | .chain .., y => some y.1
  | _, _ => none
/-- The input of the name of an audit. -/
def listing (l : List X.Shut) : List (X.G.Tag × X.G.Dg) := l.map fun z => (z.2.2.tag, z.2.1)
variable (X)
/-- The request lies within the caps, names no attempt twice, names batches that have gone on, and names attempts of these batches. -/
def Named (m : X.Mem) (r : Request X.Γ) : Prop :=
  r.attempts.length ≤ X.G.most ∧ r.gates.length ≤ X.G.most ∧ r.attempts.Nodup ∧
    (∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16 ∧ m.digest y.1 ≠ none) ∧
    ∀ y ∈ r.attempts, ∃ q, m.reqs[y.1]? = some q ∧ y.2 < q.attempts.length
/-- One round whose call the table holds. -/
def Steps (T : X.Tb) (u v : X.G.Sight) : Prop :=
  ∃ e y, X.Takes u e y ∧ T (.chain (u.round + 1) u.g e) = some y ∧ v = X.next u e y
/-- The table holds all calls from the name of a run to the view. -/
def InRun (m : X.Mem) (T : X.Tb) (u : X.G.Sight) : Prop :=
  ∃ r l g, X.Named m r ∧ T (.name (m.naming r l)) = some g ∧ Relation.ReflTransGen (X.Steps T) (m.first r l g) u
/-- A round of the table from the view `u` leaves the entry `z`. -/
def Closes (T : X.Tb) (u : X.G.Sight) (z : X.Shut) : Prop :=
  ∃ e y, X.Takes u e y ∧ T (.chain (u.round + 1) u.g e) = some y ∧ X.Shuts u e y z
/-- The list may be audited, and runs of the table leave its entries. -/
def Due (m : X.Mem) (T : X.Tb) (l : List X.Shut) : Prop := X.Listed l ∧ ∀ z ∈ l, ∃ u, X.InRun m T u ∧ X.Closes T u z
/-- The table holds all calls that lead to the view. -/
def Leads (m : X.Mem) (T : X.Tb) (u : X.G.Sight) : Prop := X.InRun m T u ∨
  ∃ z zs g, X.Due m T (z :: zs) ∧ T (.audit (listing (z :: zs))) = some g ∧ Relation.ReflTransGen (X.Steps T) (auditing X.t z zs g) u
/-- The view `u` stands directly before `v`: by a round, or by a round that leaves an entry of the audit that starts at `v`. -/
def Before (m : X.Mem) (T : X.Tb) (u v : X.G.Sight) : Prop := X.Steps T u v ∨
  ∃ z zs g, X.Due m T (z :: zs) ∧ T (.audit (listing (z :: zs))) = some g ∧ v = auditing X.t z zs g ∧ ∃ w ∈ z :: zs, X.Closes T u w
/-- No two calls gave one digest, and no two batches have one, also under offers. -/
structure Tidy (m : X.Mem) (T : X.Tb) : Prop where
  calls : ∀ z z' y y' d, T z = some y → T z' = some y' → gives z y = some d → gives z' y' = some d → z = z'
  batches : ∀ b b' g, m.digest b = some g → m.digest b' = some g → b = b'
  offers : ∀ b g y, m.digest b = some g → m.offers g = some y → y.b = b
/-- No call on a path of the table was lucky. -/
def Safe (m : X.Mem) (T : X.Tb) (V : X.Vals) : Prop :=
  (∀ u e y, X.Leads m T u → X.Takes u e y → T (.chain (u.round + 1) u.g e) = some y → ¬ V.Luck u e y) ∧
    ∀ z zs g, X.Due m T (z :: zs) → T (.audit (listing (z :: zs))) = some g → ¬ V.Hidden (auditing X.t z zs g)
/-- A new answer gives a digest that another call gave, or that this or an earlier call of a chain or of a short list holds. -/
def ClashCall (T : X.Tb) (z : X.G.Hash) (y : z.Ans) : Prop := ∃ d, gives z y = some d ∧
  ((∃ z' y', T z' = some y' ∧ gives z' y' = some d) ∨ (∃ r e, T (.chain r d e) ≠ none ∨ z = .chain r d e) ∨
    ∃ x, x.length ≤ 5 ∧ (T (.audit x) ≠ none ∨ z = .audit x) ∧ d ∈ x.map (·.2))
/-- The digest of a new offer was shown before, or stands in a name within the caps that was called. -/
def ClashDraw (m : X.Mem) (T : X.Tb) (g : X.G.Dg) : Prop :=
  (∃ b, m.digest b = some g) ∨ m.offers g ≠ none ∨ m.shown g ∨
    (∃ x : X.G.Named, T (.name x) ≠ none ∧ x.attempts.length ≤ X.G.most ∧ x.gates.length ≤ X.G.most ∧ ∃ y ∈ x.attempts ++ x.gates, y.1 = g) ∨
    ∃ x, x.length ≤ 5 ∧ T (.audit x) ≠ none ∧ g ∈ x.map (·.1.1)
/-- A bad step from the memory `m` and the table `T` to `m'`, `T'` and the values `V'`, where `d` is the digest that the step drew. -/
def Break (m : X.Mem) (T : X.Tb) (d : Option X.G.Dg) (m' : X.Mem) (T' : X.Tb) (V' : X.Vals) : Prop :=
  (∃ z y, T z = none ∧ T' z = some y ∧ X.ClashCall T z y) ∨ (∃ g, d = some g ∧ X.ClashDraw m T g) ∨ ¬ X.Safe m' T' V'
end Setup
end ExactSeeds.Robust.Proof
