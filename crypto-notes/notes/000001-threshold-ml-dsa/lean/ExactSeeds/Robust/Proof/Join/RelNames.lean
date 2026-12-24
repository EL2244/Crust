import ExactSeeds.Robust.Proof.Join.Plan
/-! # The memory of a party under other numbers of batches -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open Shares (Rg Wire)
open Protocol (Hold Item partsOf)

section Names
variable {Γ : Profile} (φ : ℕ → ℕ)
def onName (x : Name) : Name := (φ x.1, x.2)
def onBatch {N : ℕ} (r : BatchReq N) : BatchReq N := { r with attempts := r.attempts.map fun p => (onName φ p.1, onName φ p.2) }
def onRun (r : Request Γ) : Request Γ := { r with attempts := r.attempts.map (onName φ), gates := r.gates.map (onName φ) }
def onRefusal (y : Refusal Γ) : Refusal Γ := { y with req := onRun φ y.req }
def onTask {G : Engine Γ} : G.Task → G.Task | .run r l => .run (onRun φ r) l | .audit l => .audit (l.map (onRefusal φ))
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
  | _, w => w
/-- An ask on items and runs under other numbers and another rule. -/
def onAsk {ρ ρ' : Rule} : Robust.Ask Γ ρ → Robust.Ask Γ ρ'
  | .approve i msg => .approve i msg
  | .join i b => .join i (φ b)
  | .verdict i b pass => .verdict i (φ b) pass
  | .start i r => .start i (onRun φ r)
  | .audit i l => .audit i (l.map (onRefusal φ))
  | .reply i n x => .reply i n x
  | .closeRun i n => .closeRun i n
  | .closeAttempt i a => .closeAttempt i (onName φ a)
  | .drop i k x => .drop i k (onName φ x)
  | .restart i => .restart i
  | _ => .top default

/-- The memory `p'` is the memory `p` of a party with `n` batches, under the numbers `φ`. -/
structure Minds (n : ℕ) (p p' : Local Γ) : Prop where
  inj : ∀ b < n, ∀ b' < n, φ b = φ b' → b = b'
  approves : p'.approves = p.approves
  refused : p'.refused = p.refused.map (onRefusal φ) ∧ p'.audits = p.audits.map (·.map (onRefusal φ))
  runs : p'.runs = p.runs.map fun u => { u with req := onRun φ u.req }
  within : ∀ b < n, (∀ k j, p'.hold k (φ b, j) = onHold φ k (p.hold k (b, j))) ∧ (∀ j, p'.ready (φ b, j) = p.ready (b, j)) ∧
    p'.joined (φ b) = p.joined b ∧ p.joined b ≠ none
  outside : ∀ b', (∀ b < n, φ b ≠ b') → (∀ k j, p'.hold k (b', j) = .gone) ∧ (∀ j, p'.ready (b', j) = false) ∧ p'.joined b' = none
  above : ∀ b, n ≤ b → (∀ k j, p.hold k (b, j) = .gone) ∧ (∀ j, p.ready (b, j) = false) ∧ p.joined b = none
  inside : (∀ k x a, p.hold k x = .bound a → a.1 < n) ∧ (∀ k x b, k ≠ .gate → p.hold k x = .locked b → b < n) ∧
    (∀ u ∈ p.runs, ∀ x ∈ u.req.attempts ++ u.req.gates, x.1 < n) ∧
    ∀ y ∈ p.refused ++ p.audits.flatten, ∀ x ∈ y.req.attempts ++ y.req.gates, x.1 < n
  placed : ∀ y ∈ p.refused ++ p.audits.flatten, y.a < y.req.attempts.length
end Names

variable {Γ : Profile} {G : Engine Γ}
/-- What a party holds on an attempt, without names. -/
def nameless (s : G.Seen) : G.Seen := { s with name := default, kept := default, fresh := default, gate := default }
/-- What is held on the attempt `x` of the request `r`, under the numbers `φ`. The gate is named once it is bound. -/
structure Seens (φ : ℕ → ℕ) (m : G.Mem noRule) (r : Request Γ) (x : Name) (y y' : G.Seen) : Prop where
  same : nameless y' = nameless y
  own : y.name = x ∧ y.tag = m.tag x ∧ (m.reqs[x.1]?).bind (·.attempts[x.2]?) = some (y.kept, y.fresh) ∧ m.digest x.1 ≠ none
  names : y'.name = onName φ x ∧ y'.kept = onName φ y.kept ∧ y'.fresh = onName φ y.fresh
  gate : (y.gate = default ∧ y'.gate = default) ∨ (y.gate ∈ r.gates ∧ y'.gate = onName φ y.gate)
/-- The view `u'` is the view `u` under the numbers `φ`, and its names are those of the requests in `m`. -/
structure Sights (φ : ℕ → ℕ) (m : G.Mem noRule) (u u' : G.Sight) : Prop where
  task : u'.task = onTask φ u.task
  same : u'.view = u.view ∧ u'.sub = u.sub ∧ u'.round = u.round ∧ u'.g = u.g ∧ u'.prev = u.prev ∧ u'.last = u.last
  seen : ∀ a, nameless (u'.seen a) = nameless (u.seen a)
  run : ∀ r l, u.task = .run r l → ∀ (a : ℕ) (x : Name), r.attempts[a]? = some x → Seens φ m r x (u.seen a) (u'.seen a)
  audit : ∀ l, u.task = .audit l → ∀ (a : ℕ) y, l[a]? = some y → Seens φ m y.req y.name (u.seen a) (u'.seen a)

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
  | _, _ => True
/-- All that a party may still use gave output. -/
structure Usable (p : J.Party) : Prop where
  items : ∀ x, (p.mind.hold .kept x ≠ .gone → Gave p.books .kept x) ∧ (p.mind.hold .fresh x ≠ .gone → Gave p.books .fresh x) ∧
    (p.mind.hold .gate x ≠ .gone → HasGate p.books x) ∧ (p.mind.ready x = true → Whole p.books x)
  runs : ∀ u ∈ p.mind.runs, (∀ x ∈ u.req.attempts, Whole p.books x) ∧ (∀ x ∈ u.req.gates, HasGate p.books x) ∧
    (∀ x ∈ u.req.attempts ++ u.req.gates, x.2 < 2 ^ 16) ∧ 2 * Γ.f + 1 ≤ #u.req.O
  filled : ∀ u ∈ p.mind.runs, u.req.attempts ≠ []
  carried : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B → 2 * Γ.f + 1 ≤ #B.req.prep ∧ ∀ y ∈ B.req.attempts,
    (y.1.1 ≠ n → y.1.1 < n ∧ Gave p.books .kept y.1) ∧ (y.2.1 ≠ n → y.2.1 < n ∧ Gave p.books .fresh y.2)
  request : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B →
    ∃ number, (∀ rid, ∀ m ∈ number rid, m < n) ∧ J.request B.x n number = some B.req
  waiting : ∀ (n : ℕ) (B : J.Book), p.books[n]? = some B → p.mind.joined n = some true → B.out = none
  tasks : (p.notes.tasks false).length = p.mind.runs.length ∧ ∀ au (n : ℕ) (u : G.Sight), (p.notes.tasks au)[n]? = some (some u) →
    u.au = au ∧ ∀ r l, u.task = .run r l → (∃ x ∈ p.mind.runs[n]?, x.req = r) ∧ Admits p.books r l
  ended : ∀ y ∈ p.notes.ended, (∃ x ∈ p.mind.runs, x.req = y.1.req) ∧ y.1.a < y.1.req.attempts.length ∧
    ∃ l, Admits p.books y.1.req l ∧ y.2.2.lay = l.getD y.1.a (Classical.arbitrary _) ∧ y.2.2.slot = y.1.req.slot y.1.a
  planned : ∀ u ∈ p.mind.runs, ∃ l, Admits p.books u.req l
  gated : ∀ u ∈ p.mind.runs, u.req.gates ≠ []
  laid : ∀ au (n : ℕ) (u : G.Sight), (p.notes.tasks au)[n]? = some (some u) → ∀ r l, u.task = .run r l →
    ∀ a, (u.seen a).lay = l.getD a (Classical.arbitrary _) ∧ (u.seen a).slot = r.slot a
  audited : ∀ au (n : ℕ) (u : G.Sight), (p.notes.tasks au)[n]? = some (some u) → ∀ ys, u.task = .audit ys → ∀ (a : ℕ) y, ys[a]? = some y →
    (∃ x ∈ p.mind.runs, x.req = y.req) ∧ y.a < y.req.attempts.length ∧
    ∃ l, Admits p.books y.req l ∧ (u.seen a).lay = l.getD y.a (Classical.arbitrary _) ∧ (u.seen a).slot = y.req.slot y.a
end ExactSeeds.Robust.Join.Proof
