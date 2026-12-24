import Cost.Statement.Budgets
import Cost.Statement.StockQuantum
import Cost.Statement.Leak
import Cost.Statement.Gyre
/-! # Controls: what the run clauses of the ladder leave a program

The claims of the ladder put prices on steps, queries, circuits and tables into their run clauses. A looser clause breaks no proof.
These controls read each price back from the clause, as a bound on plain ways to spend work. -/
noncomputable section
namespace Cost.Budgets
open Classical Common Val Circuit Shape Cost.Ladder
open Data (code)

/-- A wait in the first step takes under `T` steps. On the branch that serves queries of `H`, which `kind` tells by the value 0, a constant that
is tested has under `c` bits and a wait takes under `u` units. The bounds are read on the empty query. `Cost.Witness.Charges` gives routines of
these forms for the clauses with the fewest units. -/
structure Tight (M : Reduction) (kind : Code) (T c u : ℕ) : Prop where
  start : ∀ f k, M.first = .comp f (wait k) → 2 * k < T
  constant : ∀ f f' f'' m, M.ans = .ite kind f' (.ite (.num m) f f'') → m.size < c
  units : ∀ f f' k, M.ans = .ite kind f' (.comp f (wait k)) → 2 * k < u
/-- Three units leave no room for a test of the kind. So the constant stands at the head of the routine, and the routine does not wait.
A routine of these forms makes no call, so it can serve `H` alone. -/
structure Bare (M : Reduction) (T c : ℕ) : Prop where
  start : ∀ f k, M.first = .comp f (wait k) → 2 * k < T
  constant : ∀ f f' m, M.ans = .ite (.num m) f f' → m.size < c
  units : ∀ f k, M.ans = .comp f (wait k) → k = 0
/-- A branch for `H` that ends in a call spends the price of this call. Beside it, a constant has under `c` bits and a wait takes under `u` units. -/
structure Calling (M : Reduction) (kind : Code) (c u : ℕ) : Prop where
  constant : ∀ x f' f'' m, M.ans = .ite kind f' (.ite (.num (m + 1)) (.comp .ask x) f'') → (m + 1).size < c
  units : ∀ x f' k, M.ans = .ite kind f' (.comp (.comp .ask x) (wait k)) → 2 * k < u
/-- The tag of a query, and the tag behind one more tag. -/
def outer : Code := .comp .fst .fst
def inner : Code := .comp .fst (.comp .snd .fst)

/-- **A call pays for its blocks,** those that it absorbs and those of a whole answer, below and at the private oracle. -/
def Tolls : Prop := ∀ (O : Oracles) (v : Val) j, O.g * (v.size / 1088 + O.ρ / 1088 + 1) = O.library.toll (.inl v) ∧
  O.library.toll (.inr (j, v)) = O.library.toll (.inl v) ∧ ∀ H g ζ, g * (v.size / 1088 + 2) = (Gyre.library H g ζ).fee 2 v
/-- `H` alone. -/
def only (g : ℕ) : Oracles :=
  { Z := Empty, V := fun _ => Unit, query := ⟨nofun⟩, query_inj := nofun, answer_inj := nofun, ρ := 2050, g, hash_fits := le_rfl, fits := nofun }
/-- **Both prices bind on the empty query.** A routine that gives the answer 0 as a constant pays its 2,050 bits from the toll, which needs `g ≥ 1023`.
If it also waits, it is too large as a circuit at each `g`. If it tests a constant first, it pays these bits too. The same holds for the leak machine. -/
def Forwarding : Prop := ∀ k m s, let waits := answering (.comp (.num (256 ^ 256)) (wait k)); let tests := answering (.ite (.num (m + 1)) (.num (256 ^ 256)) .id)
  (∀ g, ((only g).Forwards waits s ↔ k = 0 ∧ 1023 ≤ g) ∧ ((only g).Forwards tests s ↔ (m + 1).size + 2046 ≤ 2 * g)) ∧
  ∀ O, (Leak.Passes O waits s ↔ k = 0 ∧ 2046 ≤ O.toll 0) ∧ (Leak.Passes O tests s ↔ (m + 1).size + 2046 ≤ O.toll 0)
/-- **The run clauses.** Each holds its steps, the price of a classical query and the units of a query of `H`. -/
def Clauses : Prop := ∀ (O : Oracles) (α' : Type) [Data α'] [Nonempty α'] (M : Reduction) T (i : Instance), (code i).size ≤ 2 ^ 18 →
  let tight (kind : Code) := Tight M kind T (O.toll 0 + 2 ^ 15 + 30) (O.g + 256) ∧ Calling M kind (2 ^ 15 + 30) 256
  (∀ B : Instance → Prog O.Q O.R (Bytes × Sig), O.Runs Instance α' M B T → Bare M T (O.toll 0 + 10)) ∧
  (∀ (B : Instance → Prog O.Call O.Reply (Bytes × Sig)) n, O.RunsProgrammed Instance α' M B n T → tight inner) ∧
  (∀ A n q d h, O.Carries Instance α' M A n T q d h → tight inner) ∧
  (∀ F [Coded F] A B q, O.RunsRecorded F α' M A B q T → tight outer) ∧
  (∀ S [Short.Coded S] (A : ShortLived.Adversary S), Short.Runs O α' M A T → tight outer) ∧
  (∀ D, Leak.Runs O M D T → Bare M T (O.toll 0 + 10)) ∧
  ∀ H g ζ B f k, Gyre.Runs Gyre.Nothing α' (Gyre.library H g ζ) M B T → M.first = .comp f (wait k) → 2 * k < T
/-- **A programmed table.** A query of another oracle has twelve units, and a query of up to 135 bytes gets the value of `H` there. The table
holds under `16 (n + 1)` cells, and an answer to a request changes under 16. The same counts hold in the recipe and for one signer. -/
def Tables : Prop := ∀ (O : Oracles) (M : Reduction) s (C : Finset Val),
  let holds (n : ℕ) := Differ C (num 0) s.fst → C.card < 16 * (n + 1)
  let writes (x : Val) (n : ℕ) := ∀ r m, run O.library M.host (pair x s) = pure (r, m) → Differ C s.fst r.snd.fst → C.card < 16 * n
  (∀ n, O.Programs M n s → (∀ f k, M.ans = .comp f (wait k) → 2 * k < 12) ∧
    (∀ (w : Val → Val) (x : Bytes), x.length ≤ 135 → value O.library (w ·) M.ans (pair (code (.inl (.inl x) : O.Call)) s) = w (code (.inl x : O.Q))) ∧
    holds n ∧ ∀ y : Bytes, writes (code (.inr y : O.Call)) 1) ∧
  (∀ F [Coded F] n m, O.Records F M n m s → holds n ∧ ∀ y : F.Call, writes (code (.inr y : Bytes ⊕ F.Call)) (2 * m + 1)) ∧
  ∀ S [Short.Coded S], Short.Answers O S M s → holds S.cap ∧ ∀ k, writes (code (.answer k : ShortLived.Move S.X S.Off)) 1
/-- **An end on a kept state pays** its forward pass and, for a call, the permutation and the copy of the state. -/
def EndPaid : Prop := ∀ L a g E M φ step q n n' s, (∀ f j, Kept L a g E M φ ⟨step, .comp f (wait j)⟩ q n n' s → ∀ m, 2 * j < n' m 1 .none) ∧
  (L.out = (fun _ _ => some (bits 2049)) → Kept L a g E M φ ⟨step, .comp .ask (.pair (.num 0) (.comp .snd .fst))⟩ q n n' s → ∀ m, g + 1600 < n' m 1 .all)
/-- **The caps on forgers are exact.** A forger makes a query of any length, sends one request and outputs `y`. The request and the output count by
their bits, and the query does not count. -/
def Capping : Prop := ∀ (z : Bytes) (y : Bytes × Sig) q w,
  (∀ (O : Oracles) m, (O.Short (fun _ => .ask (.inl (.inl z)) fun _ => .ask (.inr m) fun _ => .ret y) w ↔ 8 * m.length + 5 ≤ w ∧ (code y).size ≤ w) ∧
    (O.Brief (fun _ : Unit => .ask (.inl z) fun _ => .ret y) w ↔ (code y).size ≤ w)) ∧
  (∀ F [Coded F] (x : F.Call), Capped (F := F) (.ask (.inl z) fun _ => .ask (.inr x) fun _ => .ret y) q w ↔
    1 ≤ q ∧ (code x).size + 3 ≤ w ∧ (code y).size ≤ w) ∧
  ∀ x, Gyre.Short (fun _ => .ask (.inr x) fun _ => .ret y) w ↔ 8 * x.2.length + 2 ≤ w ∧ (code y).size ≤ w
end Cost.Budgets
