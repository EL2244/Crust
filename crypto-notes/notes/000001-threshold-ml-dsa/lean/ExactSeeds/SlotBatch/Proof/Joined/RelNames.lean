import ExactSeeds.SlotBatch.Proof.Joined.Plan
/-! # The memory of a party under other numbers of batches -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open Protocol (Local Hold Item partsOf)

section Names
variable {N : ℕ} (φ : ℕ → ℕ)
def onName (x : Name) : Name := (φ x.1, x.2)
def onBatch (r : BatchReq N) : BatchReq N := { r with attempts := r.attempts.map fun p => (onName φ p.1, onName φ p.2) }
def onRun (r : RunReq N) : RunReq N := { r with attempts := r.attempts.map (onName φ), gates := r.gates.map (onName φ) }
def onHold (k : Item) : Hold → Hold
  | .locked n => .locked (if k = .gate then n else φ n)
  | .bound a => .bound (onName φ a)
  | .gone => .gone
  | .free => .free
def onWire : (c : Rg) → Wire c → Wire c
  | .two, .top x k i => .top (onName φ x) k i
  | .two, .rows x P j h => .rows (onName φ x) P j h
  | .two, .columns x P j l => .columns (onName φ x) P j l
  | .two, .lam x P j => .lam (onName φ x) P j
  | .short, .a x P j h => .a (onName φ x) P j h
  | .short, .b x P j i => .b (onName φ x) P j i
  | .short, .zeta x P j => .zeta (onName φ x) P j
  | .long, .kept x i => .kept (onName φ x) i
  | .long, .fresh x i => .fresh (onName φ x) i
  | .long, .gate x k => .gate (onName φ x) k
  | .long, .scaled x k => .scaled (onName φ x) k
  | _, w => w
/-- An ask on items and runs under other numbers and another rule. -/
def onAsk {ρ ρ' : Rule} : Protocol.Ask N ρ → Protocol.Ask N ρ'
  | .approve i msg => .approve i msg
  | .join i b => .join i (φ b)
  | .verdict i b pass => .verdict i (φ b) pass
  | .start i r => .start i (onRun φ r)
  | .approved i n => .approved i n
  | .reply i n x => .reply i n x
  | .closeRun i n => .closeRun i n
  | .closeAttempt i a => .closeAttempt i (onName φ a)
  | .drop i k x => .drop i k (onName φ x)
  | .restart i => .restart i
  | _ => .top default

/-- The memory `p'` is the memory `p` of a party with `n` batches, under the numbers `φ`. -/
structure Minds (n : ℕ) (p p' : Local N) : Prop where
  inj : ∀ b < n, ∀ b' < n, φ b = φ b' → b = b'
  approves : p'.approves = p.approves
  tokens : p'.tokens = p.tokens
  runs : p'.runs = p.runs.map fun u => { u with req := onRun φ u.req }
  within : ∀ b < n, (∀ k j, p'.hold k (φ b, j) = onHold φ k (p.hold k (b, j))) ∧ (∀ j, p'.ready (φ b, j) = p.ready (b, j)) ∧
    p'.joined (φ b) = p.joined b ∧ p.joined b ≠ none
  outside : ∀ b', (∀ b < n, φ b ≠ b') → (∀ k j, p'.hold k (b', j) = .gone) ∧ (∀ j, p'.ready (b', j) = false) ∧ p'.joined b' = none
  above : ∀ b, n ≤ b → (∀ k j, p.hold k (b, j) = .gone) ∧ (∀ j, p.ready (b, j) = false) ∧ p.joined b = none
  inside : (∀ k x a, p.hold k x = .bound a → a.1 < n) ∧ (∀ k x b, k ≠ .gate → p.hold k x = .locked b → b < n) ∧
    ∀ u ∈ p.runs, ∀ x ∈ u.req.attempts ++ u.req.gates, x.1 < n
end Names

variable {Γ : Profile} {G : Engine Γ}
/-- The step of the view reads the gate of the attempt at position `a`. -/
def ReadsGate (t : Vec 6 Fq) (u : G.Sight) (a : ℕ) : Prop :=
  ∃ g, u.step t = .low a g ∨ (∃ D, u.step t = .band a g D) ∨ u.step t = .verdict .second a g ∨ u.step t = .verdict .third a g
/-- What a party holds on an attempt, without names. -/
def nameless (s : G.Seen) : G.Seen := { s with name := default, kept := default, fresh := default, gate := default }
/-- The view `u'` is the view `u` under the numbers `φ`, and its names are those of the requests in `m`. -/
structure Sights (φ : ℕ → ℕ) (t : Vec 6 Fq) (m : G.Mem noRule) (u u' : G.Sight) : Prop where
  req : u'.req = onRun φ u.req
  plan : u'.plan = u.plan
  same : u'.view = u.view ∧ u'.sub = u.sub ∧ u'.round = u.round ∧ u'.g = u.g ∧ u'.last = u.last
  seen : ∀ a, nameless (u'.seen a) = nameless (u.seen a)
  names : ∀ (a : ℕ) (x : Name), u.req.attempts[a]? = some x → (u.seen a).name = x ∧ (u.seen a).tag = m.tag x ∧
    (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some ((u.seen a).kept, (u.seen a).fresh) ∧ (u'.seen a).name = onName φ x ∧
    (u'.seen a).kept = onName φ (u.seen a).kept ∧ (u'.seen a).fresh = onName φ (u.seen a).fresh
  gate : ∀ a, ReadsGate t u a → (u.seen a).gate ∈ u.req.gates ∧ (u'.seen a).gate = onName φ (u.seen a).gate

variable {J : Setup Γ G}
/-- Part or attempt `x` comes from a pass and gave output. -/
def Gave (books : List J.Book) (P : Part) (x : Name) : Prop := ∃ B ∈ books[x.1]?, ∃ o ∈ B.out, J.gives B.x o.shown P x.2
/-- Gate `x` comes from a pass. -/
def HasGate (books : List J.Book) (x : Name) : Prop := ∃ B ∈ books[x.1]?, B.out ≠ none ∧ x.2 < B.req.gates
/-- Attempt `x` and both its parts gave output. -/
def Whole (books : List J.Book) (x : Name) : Prop :=
  Gave books .low x ∧ ∃ B ∈ books[x.1]?, ∃ p ∈ B.req.attempts[x.2]?, Gave books .kept p.1 ∧ Gave books .fresh p.2
/-- The wires on which a party holds true points, in the slots in which it holds a point. -/
def Sure (books : List J.Book) : (c : Rg) → Wire c → Prop
  | .two, .top x .. => Gave books .low x
  | .two, .rows x P j h => Gave books P x ∧ j < Γ.σ.count P ∧ h < 34
  | .two, .columns x P j l => Gave books P x ∧ j < Γ.σ.count P ∧ l < 32
  | .two, .lam x P j => Gave books P x ∧ j < Γ.σ.count P
  | .short, .a x P j h => Gave books P x ∧ j < Γ.σ.count P ∧ h < P.height
  | .short, .b x P j i => Gave books P x ∧ j < Γ.σ.count P ∧ i < P.width
  | .short, .zeta x P j => Gave books P x ∧ j < Γ.σ.count P
  | .long, .kept x _ => Gave books .kept x
  | .long, .fresh x _ => Gave books .fresh x
  | .long, .gate x _ => HasGate books x
  | .long, .scaled x _ => Gave books .low x
  | _, _ => True
/-- All that a party may still use gave output. -/
structure Usable (p : J.Party) : Prop where
  items : ∀ x, (p.mind.hold .kept x ≠ .gone → Gave p.books .kept x) ∧ (p.mind.hold .fresh x ≠ .gone → Gave p.books .fresh x) ∧
    (p.mind.hold .gate x ≠ .gone → HasGate p.books x) ∧ (p.mind.ready x = true → Whole p.books x)
  runs : ∀ u ∈ p.mind.runs, (∀ x ∈ u.req.attempts, Whole p.books x) ∧ (∀ x ∈ u.req.gates, HasGate p.books x) ∧
    (∀ x ∈ u.req.attempts ++ u.req.gates, x.2 < 2 ^ 16) ∧ u.req.S ⊆ u.req.O ∧ #u.req.S = Γ.approvers ∧ #u.req.O = Γ.T
  filled : ∀ u ∈ p.mind.runs, u.req.attempts ≠ []
  unsent : ∀ u ∈ p.mind.runs, u.sent = false → Γ.approval = true
  carried : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B → #B.req.prep = Γ.M ∧ ∀ y ∈ B.req.attempts,
    (y.1.1 ≠ n → y.1.1 < n ∧ Gave p.books .kept y.1) ∧ (y.2.1 ≠ n → y.2.1 < n ∧ Gave p.books .fresh y.2)
  request : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B →
    ∃ number, (∀ rid, ∀ m ∈ number rid, m < n) ∧ J.request B.x n number = some B.req
  waiting : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B → p.mind.joined n = some true → B.out = none
  sights : p.sights.length = p.mind.runs.length ∧
    ∀ (n : ℕ) b (u : G.Sight), p.sights[n]? = some (some (b, u)) → ∃ x ∈ p.mind.runs[n]?, x.req = u.req
  admits : ∀ o ∈ p.sights, ∀ y ∈ o, Admits p.books y.2.req y.2.plan
  planned : ∀ u ∈ p.mind.runs, ∃ l, Admits p.books u.req l
  gated : ∀ u ∈ p.mind.runs, u.req.gates ≠ []
end ExactSeeds.SlotBatch.Joined.Proof
