import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
/-! The compiled argument, the attacker and the extractor (Section A of the note). Definitions only. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

/-! ### The compiled argument -/

/-- The tree of positions with h classes and R + 1 challenge positions, and the reading of an input X of the hash
as a position, a slot for each child and a data symbol. -/
structure Format (Pos X Sym Dg Y : Type) (h R : ℕ) where
  root : Pos
  par : Pos → Pos
  cls : Pos → Fin h
  cls_lt : ∀ b, b ≠ root → cls b < cls (par b)
  chain : Finset Pos
  chain_up : ∀ c ∈ chain, c ≠ root → par c ∈ chain
  e : Fin (R + 1) → Pos
  e_chain : ∀ r, e r ∈ chain
  e_lt : ∀ r r', r < r' → Relation.TransGen (fun b a => b ≠ root ∧ par b = a) (e r) (e r')
  e_last : e (Fin.last R) = root
  stmt : Finset Pos
  pos : X → Pos
  slot : X → Pos → Dg
  dat : X → Sym
  blank : Sym
  dig : Y → Dg

variable {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ}

/-- Position b lies in the subtree of a. -/
def Format.Below (F : Format Pos X Sym Dg Y h R) (b a : Pos) : Prop :=
  Relation.ReflTransGen (fun b a => b ≠ F.root ∧ F.par b = a) b a

/-- Every digest has density at most p among the values of the hash. -/
def Format.Flat [Fintype Y] (F : Format Pos X Sym Dg Y h R) (p : ℝ) : Prop :=
  ∀ v, ((univ.filter fun y => F.dig y = v).card : ℝ) ≤ p * Fintype.card Y

/-- An oracle proof: its verifier, its relation and an extractor. A transcript is a symbol for each position,
a challenge for each round and the last message. -/
structure Iop (F : Format Pos X Sym Dg Y h R) (Last Wit : Type) where
  acc : (Pos → Sym) → (Fin (R + 1) → Y) → Last → Prop
  rel : (F.stmt → Sym) → Wit → Prop
  ext : (Pos → Sym) → (Fin (R + 1) → Y) → Last → Wit

/-- The transcript before challenge r: the symbols under e r and the earlier challenges. -/
abbrev Format.Pre (F : Format Pos X Sym Dg Y h R) (r : Fin (R + 1)) : Type :=
  ({b // F.Below b (F.e r)} → Sym) × ({r' // r' < r} → Y)
def Format.pre (F : Format Pos X Sym Dg Y h R) (r : Fin (R + 1)) (f : Pos → Sym) (y : Fin (R + 1) → Y) : F.Pre r :=
  (fun b => f b, fun r' => y r')

variable {F : Format Pos X Sym Dg Y h R}

/-- B gives the lucky challenges: they have density at most ε, and without one an accepted transcript yields a witness. -/
structure Iop.Lucky [Fintype Y] (P : Iop F Last Wit) (ε : ℝ) (B : ∀ r, F.Pre r → Finset Y) : Prop where
  few : ∀ r τ, ((B r τ).card : ℝ) ≤ ε * Fintype.card Y
  wit : ∀ f y l, P.acc f y l → (∀ r, y r ∉ B r (F.pre r f y)) → P.rel (fun b => f b) (P.ext f y l)
/-- Round errors at most ε. -/
def Iop.RoundErrors [Fintype Y] (P : Iop F Last Wit) (ε : ℝ) : Prop := ∃ B, P.Lucky ε B

/-- A proof written out in full: the opened positions I, a pair (x a, y a) for each, and the last message. -/
structure Record (Pos X Y Last : Type) where
  I : Finset Pos
  x : Pos → X
  y : Pos → Y
  last : Last

/-- All checks of the verifier but y a = H (x a). The oracle proof's verifier accepts whatever lies outside I. -/
structure Iop.Accepting (P : Iop F Last Wit) (π : Record Pos X Y Last) : Prop where
  chain : F.chain ⊆ π.I
  stmt : F.stmt ⊆ π.I
  tag : ∀ a ∈ π.I, F.pos (π.x a) = a
  up : ∀ b ∈ π.I, b ≠ F.root → F.par b ∈ π.I
  dig : ∀ b ∈ π.I, b ≠ F.root → F.dig (π.y b) = F.slot (π.x (F.par b)) b
  acc : ∀ f, (∀ a ∈ π.I, f a = F.dat (π.x a)) → P.acc f (fun r => π.y (F.e r)) π.last

/-- The argument's verifier accepts π under the oracle H. -/
def Iop.Verifies (P : Iop F Last Wit) (H : X → Y) (π : Record Pos X Y Last) : Prop :=
  P.Accepting π ∧ ∀ a ∈ π.I, H (π.x a) = π.y a
/-- The pairs of a record. -/
def Record.pairs (π : Record Pos X Y Last) : Finset (X × Y) := π.I.image fun a => (π.x a, π.y a)

/-- The statement that a record proves. -/
def Format.claim (F : Format Pos X Sym Dg Y h R) (π : Record Pos X Y Last) : F.stmt → Sym := fun b => F.dat (π.x b)

/-! ### The extractor's reading of a database -/

abbrev DB (X Y : Type) := X → Option Y

/-- The input x names the digest v at position b: b is a child of its position, and v is in the slot for b. -/
def Format.Names (F : Format Pos X Sym Dg Y h R) (x : X) (b : Pos) (v : Dg) : Prop :=
  b ≠ F.root ∧ F.par b = F.pos x ∧ F.slot x b = v

/-- The walk from z reaches z, and each entry whose digest is named by an input already reached.
The rule N for naming is Format.Names, or its variant for the salted argument. -/
inductive Format.Reach (F : Format Pos X Sym Dg Y h R) (N : X → Pos → Dg → Prop) (Γ : DB X Y) (z : X) : X → Prop
  | top : F.Reach N Γ z z
  | down {x' x y} : F.Reach N Γ z x' → Γ x = some y → N x' (F.pos x) (F.dig y) → F.Reach N Γ z x

namespace Format
variable (F) (N : X → Pos → Dg → Prop) (Γ : DB X Y) (z : X)
/-- The walk is unambiguous, and assigns every chain position that it names. -/
def Complete : Prop := (∀ x x', F.Reach N Γ z x → F.Reach N Γ z x' → F.pos x = F.pos x' → x = x') ∧
  ∀ c ∈ F.chain, ∀ x' v, F.Reach N Γ z x' → N x' c v → ∃ x, F.Reach N Γ z x ∧ F.pos x = c
/-- The input that the walk assigns to position b. -/
def asg (b : Pos) : Option X := if k : ∃ x, F.Reach N Γ z x ∧ F.pos x = b then some k.choose else none
/-- The symbols that the walk reads. -/
def syms (b : Pos) : Sym := (F.asg N Γ z b).elim F.blank F.dat
/-- The challenges that the walk reads; y0 stands where the walk has no value below z. -/
def chals (y0 : Y) (r : Fin (R + 1)) : Y :=
  if F.e r = F.pos z then y0 else ((F.asg N Γ z (F.e r)).bind Γ).getD y0
end Format

/-- The extractor's output for the record π. -/
def Iop.extract (P : Iop F Last Wit) (N : X → Pos → Dg → Prop) (π : Record Pos X Y Last) (Γ : DB X Y) : Wit :=
  P.ext (F.syms N Γ (π.x F.root)) (F.chals N Γ (π.x F.root) (π.y F.root)) π.last
/-- Extraction fails: the walk from the root's input is not complete, or the output is no witness. -/
def Iop.Fail (P : Iop F Last Wit) (N : X → Pos → Dg → Prop) (π : Record Pos X Y Last) (Γ : DB X Y) : Prop :=
  ¬ F.Complete N Γ (π.x F.root) ∨ ¬ P.rel (F.claim π) (P.extract N π Γ)
/-- Extraction fails for some accepting record whose pairs are in the log. -/
def Iop.Lost (P : Iop F Last Wit) (log : Finset (X × Y)) (Γ : DB X Y) : Prop :=
  ∃ π, P.Accepting π ∧ (∀ a ∈ π.I, (π.x a, π.y a) ∈ log) ∧ P.Fail F.Names π Γ

/-! Outputs whose length depends on the position: position a returns only the part tr a y of a value y. -/
def Format.short (F : Format Pos X Sym Dg Y h R) (tr : Pos → Y → Y) (H : X → Y) : X → Y := fun x => tr (F.pos x) (H x)
def Format.shortDB (F : Format Pos X Sym Dg Y h R) (tr : Pos → Y → Y) (Γ : DB X Y) : DB X Y :=
  fun x => (Γ x).map (tr (F.pos x))
/-- Round errors at most ε, with the density taken over the short challenges. -/
def Iop.ShortErrors [Fintype Y] (P : Iop F Last Wit) (tr : Pos → Y → Y) (ε : ℝ) : Prop := ∃ B : ∀ r, F.Pre r → Finset Y,
  (∀ r τ, ((univ.filter fun y => tr (F.e r) y ∈ B r τ).card : ℝ) ≤ ε * Fintype.card Y) ∧
  ∀ f y l, P.acc f y l → (∀ r, y r ∉ B r (F.pre r f y)) → P.rel (fun b => f b) (P.ext f y l)

/-! ### The attacker -/

/-- Basis states: a memory M, which holds the log, n query registers and n answer registers. -/
abbrev St (M X Y : Type) (n : ℕ) := M × (Fin n → X) × (Fin n → Y)

/-- Stage 0, batch 0, stage 1, …, batch S - 1, stage S. A stage is any contraction. Stage t may write the width of
batch t and of later batches, and leaves the widths of earlier batches alone. -/
structure Attacker (M X Y : Type) (n : ℕ) [Fintype M] [Fintype X] [Fintype Y] where
  S : ℕ
  init : St M X Y n → ℂ
  stage : ℕ → Matrix (St M X Y n) (St M X Y n) ℂ
  wid : ℕ → M → ℕ
  init_le : ∑ w, ‖init w‖ ^ 2 ≤ 1
  con : ∀ t v, ∑ w, ‖(stage t *ᵥ v) w‖ ^ 2 ≤ ∑ w, ‖v w‖ ^ 2
  keep : ∀ t w' w, stage t w' w ≠ 0 → ∀ s < t, wid s w'.1 = wid s w.1

namespace Attacker
variable {M : Type} {n : ℕ} [Fintype M] [Fintype X] [Fintype Y] [AddCommGroup Y] (A : Attacker M X Y n)
/-- Batch s maps |x i, η i⟩ to |x i, η i + H (x i)⟩ for each i below its width. -/
def batch (H : X → Y) (s : ℕ) (v : St M X Y n → ℂ) : St M X Y n → ℂ := fun w =>
  v (w.1, w.2.1, fun i => if (i : ℕ) < A.wid s w.1 then w.2.2 i - H (w.2.1 i) else w.2.2 i)
/-- The state after stage t. -/
def state (H : X → Y) : ℕ → St M X Y n → ℂ
  | 0 => A.stage 0 *ᵥ A.init
  | t + 1 => A.stage (t + 1) *ᵥ A.batch H t (state H t)
def final (H : X → Y) : St M X Y n → ℂ := A.state H A.S
/-- At most T queries, on every log. -/
def Queries (T : ℕ) : Prop := ∀ m, ∑ s ∈ range A.S, A.wid s m ≤ T
/-- At most D nonempty batches, on every log. -/
def Depth (D : ℕ) : Prop := ∀ m, ((range A.S).filter fun s => A.wid s m ≠ 0).card ≤ D
/-- The pairs in the final log are pairs of the oracle. -/
def Logged (log : M → Finset (X × Y)) : Prop := ∀ H w, A.final H w ≠ 0 → ∀ q ∈ log w.1, H q.1 = q.2
/-- The final state, on the branch where a verifier finds that the pairs in the log are pairs of the oracle. -/
def checked (log : M → Finset (X × Y)) (H : X → Y) (w : St M X Y n) : ℂ :=
  if ∀ q ∈ log w.1, H q.1 = q.2 then A.final H w else 0
end Attacker

/-! ### Probabilities -/
section prob
variable {W : Type} [Fintype W] [Fintype X] [Fintype Y]

/-- The probability of E for a uniform H, when the state ψ H is measured. -/
def real (ψ : (X → Y) → W → ℂ) (E : (X → Y) → W → Prop) : ℝ :=
  (∑ H, ∑ w, if E H w then ‖ψ H w‖ ^ 2 else 0) / Fintype.card (X → Y)

/-- α = φ − ⊥, with φ the uniform state on Y. -/
def alpha (v : Option Y) : ℝ := v.elim (-1) fun _ => 1 / √(Fintype.card Y)
/-- S = 1 − αα†, the reflection that swaps φ and ⊥. -/
def swap : Matrix (Option Y) (Option Y) ℂ := fun v v' => (if v = v' then 1 else 0) - (alpha v * alpha v' : ℝ)
/-- The amplitude of (w, Γ) when H is held in uniform superposition and S is applied to every register. -/
def amp (ψ : (X → Y) → W → ℂ) (w : W) (Γ : DB X Y) : ℂ :=
  (∑ H : X → Y, (∏ x, swap (Γ x) (some (H x))) * ψ H w) / (√(Fintype.card (X → Y)) : ℝ)
/-- The probability of E when the attacker's registers and the compressed database are measured. -/
def compressed (ψ : (X → Y) → W → ℂ) (E : W → DB X Y → Prop) : ℝ :=
  ∑ w, ∑ Γ, if E w Γ then ‖amp ψ w Γ‖ ^ 2 else 0
end prob

/-- The bound of Theorem 1(a), for N positions in h classes. -/
def boundA (N h D T : ℕ) (ε p : ℝ) : ℝ :=
  (√(6 * D * T * ε) + √((6.03 * N + 27 * h) * D * T ^ 2 * p)) ^ 2 + 2 * T * p
/-- The bound of Theorem 1(b). -/
def boundB (T : ℕ) (ε p : ℝ) : ℝ := 6 * T ^ 2 * ε + 6.02 * T ^ 3 * p + 2 * T * p

end DepthBound
