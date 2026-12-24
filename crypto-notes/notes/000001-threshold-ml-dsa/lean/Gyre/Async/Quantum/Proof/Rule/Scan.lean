import Common.OracleGames.Statement.HidePlain
/-! # Search with honest reads

A handler answers each call under a table. For a message, it reads the inputs of one class in a list of at most `w`,
each after the inputs before it. For a call of an oracle, it reads at most one input of the class and keeps its state.
Each input has a set of bad answers of probability at most ε. Earlier inputs and inputs outside the class fix that
set. `Found` bounds the probability p of an event that needs a bad answer among the inputs that messages read. For n
messages and `Rule` at ε, it gives sqrt p ≤ sqrt (n w ε + e) + x.

Each input has its own answer type and its own distribution. A message may read again, at no cost, an input that an
earlier message read. The field `rank` orders the inputs of the class, so that the proof can draw each input after the
inputs before it.

The user has three duties:
- The event is read at the end of the run, not at an arbitrary stage.
- `point` reads no table, so drawn values outside the class that choose it must be fixed first.
- One finite list `S` must serve all draws and tables. -/
open Common Common.Ahead
noncomputable section
namespace Gyre.Async.Ahead
open Classical Function
open scoped ENNReal
variable {X Q σ α : Type} {Y : X → Type} {R : Q → Type}

/-- Starts from the table `ρ` and draws a new answer from `ν x` at each input `x` of the list. Inputs outside the list
keep their value in `ρ`. -/
def anew (ν : (x : X) → PMF (Y x)) (ρ : (x : X) → Y x) : List X → PMF ((x : X) → Y x)
  | [] => pure ρ
  | x :: S => do let τ ← anew ν ρ S; let a ← ν x; pure (update τ x a)
/-- A handler under a table. It records the inputs of the class that a message reads, the input that a call of an oracle
reads, the bad answers of each input, and an event `E` on the state. -/
structure Scan (X : Type) (Y : X → Type) (Q : Type) (R : Q → Type) (σ : Type) where
  /-- The handler answers a call in a state under a table and returns the answer and the next state. -/
  h : ((x : X) → Y x) → (x : Q) → σ → R x × σ
  /-- The inputs of the class that a message reads under a table in a state, in the order of reading. -/
  reads : ((x : X) → Y x) → Q → σ → List X
  /-- The input of the class, if any, that a call of an oracle reads. It depends on no table. -/
  point : Q → σ → Option X
  /-- The class of inputs whose answers are drawn fresh. -/
  call : X → Prop
  /-- The inputs of the class that must be drawn before `y`, because the bad answers of `y` may depend on them. -/
  pre : X → List X
  /-- The set of bad answers at the input `y` under a table. -/
  bad : ((x : X) → Y x) → (y : X) → Set (Y y)
  /-- `Ok U s` says that `U` holds each input on which the state `s` rests. -/
  Ok : (X → Prop) → σ → Prop
  /-- The event on the final state under a table whose probability `Found` bounds. -/
  E : ((x : X) → Y x) → σ → Prop
namespace Scan
variable (D : Scan X Y Q R σ) (ν : (x : X) → PMF (Y x)) (o : Q → Bool)
/-- The tables `τ` and `τ'` agree at every input outside the class. -/
def Off (τ τ' : (x : X) → Y x) : Prop := ∀ y, ¬ D.call y → τ' y = τ y
/-- The premises of `Found` on the handler, for at most `w` reads per message and the share `ε`. A call `x` with `o x` is
a call of an oracle. The other calls are messages. -/
structure Good (w : ℕ) (ε : ℝ≥0∞) : Prop where
  still : ∀ τ x s, o x → (D.h τ x s).2 = s
  ask : ∀ τ τ' x s, o x → D.Off τ τ' → (∀ y ∈ D.point x s, τ' y = τ y) → D.h τ' x s = D.h τ x s
  rank : ∃ r : X → ℕ, ∀ y, D.call y → ∀ z ∈ D.pre y, r z < r y
  loc : ∀ U τ τ' x s, ¬ o x → D.Ok U s → D.Off τ τ' → (∀ y, U y → τ' y = τ y) → (∀ y ∈ D.reads τ x s, τ' y = τ y) →
    D.h τ' x s = D.h τ x s
  ord : ∀ U τ τ' x s j, ¬ o x → D.Ok U s → D.Off τ τ' → (∀ y ∈ (D.reads τ x s).take j, τ' y = τ y) →
    (D.reads τ' x s).take (j + 1) = (D.reads τ x s).take (j + 1)
  len : ∀ U τ x s, ¬ o x → D.Ok U s → (D.reads τ x s).length ≤ w
  isCall : ∀ τ x s, ¬ o x → ∀ y ∈ D.reads τ x s, D.call y
  before : ∀ U τ x s j y, ¬ o x → D.Ok U s → (D.reads τ x s)[j]? = some y → ∀ z ∈ D.pre y, z ∈ (D.reads τ x s).take j
  badLoc : ∀ τ τ' y, D.Off τ τ' → (∀ z ∈ D.pre y, τ' z = τ z) → D.bad τ' y = D.bad τ y
  share : ∀ τ y, (ν y).toOuterMeasure (D.bad τ y) ≤ ε
  mono : ∀ (U U' : X → Prop) s, D.Ok U s → (∀ y, U y → U' y) → D.Ok U' s
  keep : ∀ U τ x s, ¬ o x → D.Ok U s → (∀ y ∈ D.reads τ x s, U y) → D.Ok U (D.h τ x s).2
  last : ∀ U τ s, D.Ok U s → (∀ y, U y → τ y ∉ D.bad τ y) → ¬ D.E τ s
/-- The list `S` holds each input that a message reads in the run of the program under `τ`, along every outcome of its
draws. -/
def Along (S : List X) (τ : (x : X) → Y x) : Prog Q R α → σ → Prop
  | .ret _, _ => True
  | .draw p k, s => ∀ b ∈ p.support, Along S τ (k b) s
  | .ask x k, s => (¬ o x → D.reads τ x s ⊆ S) ∧ Along S τ (k (D.h τ x s).1) (D.h τ x s).2
end Scan
/-- Take a program that meets `Rule` at ε, sends at most n messages, starts in a state resting on no input, and keeps its
reads in `S` under each table that equals `ρ` outside `S`. Redrawing the values at `S` makes the probability p of `E`
satisfy sqrt p ≤ sqrt (n w ε + e) + x. -/
def Found : Prop := ∀ (X Q σ α : Type) (Y : X → Type) (R : Q → Type) (D : Scan X Y Q R σ) ν o (w n : ℕ) (ε x e : ℝ)
  (a : Prog Q R α) (s : σ) (ρ : (x : X) → Y x) (S : List X), 0 ≤ ε → D.Good ν o w (.ofReal ε) → Rule o a ε x e →
  Law.Calls (fun c => !o c) a n → D.Ok (fun _ => False) s → (∀ τ, (∀ y ∉ S, τ y = ρ y) → D.Along o S τ a s) →
  Near (mean (anew ν ρ S) fun τ => val (D.h τ) (fun _ s => ind (D.E τ s)) a s).toReal (n * w * ε) x e
/-- The bound of `Found` under `RuleOn β`, the rule for whole stems. Here `β` maps each call to its stem, and calls with
one stem read the same `point`, so they read one input of the class. -/
def FoundOn : Prop := ∀ (X Q σ α : Type) (Y : X → Type) (R : Q → Type) (D : Scan X Y Q R σ) ν o (w n : ℕ) (ε x e : ℝ)
  (a : Prog Q R α) (s : σ) (ρ : (x : X) → Y x) (S : List X) (β : Q → Q), (∀ c s, D.point (β c) s = D.point c s) →
  0 ≤ ε → D.Good ν o w (.ofReal ε) → RuleOn β o a ε x e → Law.Calls (fun c => !o c) a n → D.Ok (fun _ => False) s →
  (∀ τ, (∀ y ∉ S, τ y = ρ y) → D.Along o S τ a s) →
  Near (mean (anew ν ρ S) fun τ => val (D.h τ) (fun _ s => ind (D.E τ s)) a s).toReal (n * w * ε) x e
end Gyre.Async.Ahead
