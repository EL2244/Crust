import QuantumEngine.BitRegisters
/-! The two worlds, the distinguisher and the simulator. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
attribute [instance 2000, default_instance 200] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
namespace SpongeIndiff

section general
variable {A B B' : Type} [Fintype A] [Fintype B] [Fintype B']
/-- Euclidean length. -/
def nm (v : B → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ B)‖
/-- The least element with p, in a fixed order on B. -/
def least (p : B → Prop) : Option B :=
  Option.map (Fintype.equivFin B).symm (univ.filter fun i => p ((Fintype.equivFin B).symm i)).min
/-- A compression is given by par: par b = some e says that b is e with one more entry. -/
def kids (par : B → Option B) (e : B) : Finset B := univ.filter fun b => par b = some e
/-- |e⟩ minus the uniform superposition of the kids of e. -/
def dif (par : B → Option B) (e b : B) : ℝ := (if b = e then 1 else 0) - if b ∈ kids par e then (√(kids par e).card)⁻¹ else 0
/-- The reflection that exchanges each |e⟩ with the uniform superposition of its kids. -/
def swp (par : B → Option B) : Matrix B B ℂ := of fun b' b =>
  (if b' = b then 1 else 0) - ∑ e, if (kids par e).Nonempty then ((dif par e b' * dif par e b : ℝ) : ℂ) else 0
/-- M a on the second register when the first holds a. -/
def bk (M : A → Matrix B' B ℂ) : Matrix (A × B') (A × B) ℂ := of fun x' x => if x'.1 = x.1 then M x.1 x'.2 x.2 else 0
/-- v on the first register. -/
def lft (v : Matrix A A ℂ) : Matrix (A × B) (A × B) ℂ := of fun x' x => if x'.2 = x.2 then v x'.1 x.1 else 0
/-- The state of A when ω is uniform and B is traced out. -/
def dens {Ω : Type} [Fintype Ω] (φ : Ω → A × B → ℂ) : Matrix A A ℂ :=
  of fun a a' => (∑ ω, ∑ b, φ ω (a, b) * star (φ ω (a', b))) / Fintype.card Ω
def Purifies (Ψ : A × B → ℂ) (ρ : Matrix A A ℂ) : Prop := ∀ a a', ∑ b, Ψ (a, b) * star (Ψ (a', b)) = ρ a a'
/-- The two states have purifications at distance at most δ. -/
def Close (ρ ρ' : Matrix A A ℂ) (δ : ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (Ψ Ψ' : A × P → ℂ), Purifies Ψ ρ ∧ Purifies Ψ' ρ' ∧ nm (Ψ - Ψ') ≤ δ
/-- The probability of the event E in the state ρ. -/
def pr (ρ : Matrix A A ℂ) (E : A → Prop) : ℝ := ∑ a, if E a then (ρ a a).re else 0
end general

/-- Nonempty strings of at most ℓ blocks, last block first. -/
def Str (R : Type) (ℓ : ℕ) : Type := {w : List R // w ≠ [] ∧ w.length ≤ ℓ}
instance {R : Type} {ℓ : ℕ} : DecidableEq (Str R ℓ) := Classical.decEq _
instance {R : Type} [Fintype R] {ℓ : ℕ} : Fintype (Str R ℓ) :=
  ((List.finite_length_le R ℓ).subset fun _ h => h.2 : Set.Finite {w : List R | w ≠ [] ∧ w.length ≤ ℓ}).fintype

/- R is the group of outer parts and C the group of inner parts; both are bit strings in the theorems. -/
variable {R C W : Type} [AddCommGroup R] [Fintype R] [DecidableEq R] [AddCommGroup C] [Fintype C] [DecidableEq C]
  [Fintype W] {ℓ : ℕ} [NeZero ℓ]
namespace Str
def one (m : R) : Str R ℓ := ⟨[m], by simp, NeZero.one_le⟩
/-- The string wm; used only when w is shorter than ℓ. -/
def push (w : Str R ℓ) (m : R) : Str R ℓ := if h : w.1.length < ℓ then ⟨m :: w.1, by simp, h⟩ else w
def last (w : Str R ℓ) : R := w.1.head w.2.1
/-- w without its last block, if that is not empty. -/
def up (w : Str R ℓ) : Option (Str R ℓ) :=
  if h : w.1.tail = [] then none else some ⟨w.1.tail, h, by rw [List.length_tail]; exact (Nat.sub_le _ _).trans w.2.2⟩
/-- The prefix of i + 1 blocks. -/
def pre (w : Str R ℓ) (i : ℕ) : Str R ℓ := ⟨w.1.drop (w.1.length - (i + 1)), by
  have := List.length_pos_iff.2 w.2.1
  rw [Ne, List.drop_eq_nil_iff]; omega, by rw [List.length_drop]; exact (Nat.sub_le _ _).trans w.2.2⟩
end Str
/-- The state after absorbing a string, and the output. -/
def absorb (π : Equiv.Perm (R × C)) : List R → R × C
  | [] => 0
  | m :: w => π (absorb π w + (m, 0))
def sponge (π : Equiv.Perm (R × C)) (w : Str R ℓ) : R := (absorb π w.1).1

/-- The registers of a distinguisher: work space, the output z of primitive queries, the outputs z_i of construction queries. -/
abbrev Regs (W R C : Type) (ℓ : ℕ) := W × (R × C) × (Fin ℓ → R)
/-- The address of a primitive query: none if the control is off, else the direction (true for inverse) and the point. -/
abbrev Addr (R C : Type) := Option (Bool × (R × C))
/-- A query reads its address from the work space. -/
inductive Query (W R C : Type) (ℓ : ℕ)
  | prim (ad : W → Addr R C)
  | cons (k : ℕ) (str : W → Str R ℓ) (short : ∀ a, (str a).1.length ≤ k) (sel : W → Fin ℓ → Bool)
def Query.cost : Query W R C ℓ → ℕ
  | .prim _ => 1
  | .cons k _ _ _ => 2 * k - 1
/-- A start state, then queries, each followed by a unitary. -/
structure Dist (W R C : Type) [Fintype W] [Fintype R] [Fintype C] (ℓ : ℕ) where
  init : Regs W R C ℓ → ℂ
  unit : nm init = 1
  prog : List (Query W R C ℓ × Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ)
  uni : ∀ s ∈ prog, UniM s.2
def Dist.cost (A : Dist W R C ℓ) : ℕ := (A.prog.map (·.1.cost)).sum
/-- Add y to z. -/
def addZ (a : Regs W R C ℓ) (y : R × C) : Regs W R C ℓ := (a.1, a.2.1 + y, a.2.2)
/-- Add f of the selected prefixes of the string to the z_i. -/
def addF (f : Str R ℓ → R) (str : W → Str R ℓ) (sel : W → Fin ℓ → Bool) (a : Regs W R C ℓ) : Regs W R C ℓ :=
  (a.1, a.2.1, fun i => a.2.2 i + if sel a.1 i ∧ i < (str a.1).1.length then f ((str a.1).pre i) else 0)
section run
variable {M : Type} [Fintype M] (f : Str R ℓ → R) (P : (W → Addr R C) → Matrix (Regs W R C ℓ × M) (Regs W R C ℓ × M) ℂ)
/-- Construction queries go to f; primitive queries go to P, which has a memory M. -/
def Query.mat : Query W R C ℓ → Matrix (Regs W R C ℓ × M) (Regs W R C ℓ × M) ℂ
  | .prim ad => P ad
  | .cons _ str _ sel => pm fun x => (addF f str sel x.1, x.2)
def run : List (Query W R C ℓ × Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ) → (Regs W R C ℓ × M → ℂ) → Regs W R C ℓ × M → ℂ
  | [], ψ => ψ
  | s :: l, ψ => run l (lft s.2 *ᵥ (s.1.mat f P *ᵥ ψ))
def Dist.out (A : Dist W R C ℓ) (m : M) : Regs W R C ℓ × M → ℂ := run f P A.prog fun x => if x.2 = m then A.init x.1 else 0
end run
/-- The answer of π. -/
def ans (π : Equiv.Perm (R × C)) : Addr R C → R × C
  | none => 0
  | some (false, x) => π x
  | some (true, y) => π.symm y
/-- The final state in the real world. -/
def Dist.real (A : Dist W R C ℓ) : Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ := dens fun π : Equiv.Perm (R × C) =>
  A.out (sponge π) (fun ad => pm fun x => (addZ x.1 (ans π (ad x.1.1)), x.2)) ()

/-! The simulator. -/
abbrev KTab (R C : Type) (ℓ : ℕ) := Str R ℓ × R → Option C
abbrev OTab (R C : Type) := R × C → Option (R × C)
/-- The tables K and O, and the register for ρ. -/
abbrev Mem (R C : Type) (ℓ : ℕ) := KTab R C ℓ × OTab R C × R
/-- What a query does: R_w^κ[(ρ, κ') ↦ (m + ρ, κ')]; add y; CPC on O_x; VP'V on O. -/
inductive Case (R C : Type) (ℓ : ℕ)
  | node (w : Str R ℓ) (κ : C) (m : R)
  | const (y : R × C)
  | fwd (x : R × C)
  | bwd (y : R × C)
/-- The least entry of K that matches the query. -/
def hit (K : KTab R C ℓ) : Addr R C → Option (Str R ℓ × R)
  | none => none
  | some (false, x) => if x.2 = 0 then none else least fun e => e.1.1.length < ℓ ∧ K e = some x.2
  | some (true, y) => (least fun w => K (w, y.1) = some y.2).map (·, y.1)
def case (K : KTab R C ℓ) (O : OTab R C) (q : Addr R C) : Case R C ℓ :=
  match q, hit K q with
  | none, _ => .const 0
  | some (false, x), some (w, ρ) => .node (w.push (x.1 + ρ)) x.2 0
  | some (false, x), none => if x.2 = 0 then .node (.one x.1) 0 0 else .fwd x
  | some (true, y), some (w, _) => w.up.elim (.const (w.last, 0)) fun v => .node v y.2 w.last
  | some (true, y), none =>
    if ∃ x x', x ≠ x' ∧ O x = some y ∧ O x' = some y then .const ((least (O · = some y)).getD 0) else .bwd y
/-- The compression: the memory without the entry that the query reads. -/
def Case.par (s : Mem R C ℓ) : Case R C ℓ → Option (Mem R C ℓ)
  | .node w κ _ => (s.1 (w, s.2.2)).bind fun κ' => if κ' = κ then none else some (Function.update s.1 (w, s.2.2) none, s.2)
  | .const _ => none
  | .fwd x => (s.2.1 x).map fun _ => (s.1, Function.update s.2.1 x none, s.2.2)
  | .bwd y => (least (s.2.1 · = some y)).map fun x => (s.1, Function.update s.2.1 x none, s.2.2)
/-- The value added to z. -/
def Case.val (s : Mem R C ℓ) : Case R C ℓ → R × C
  | .node w _ m => (m + s.2.2, (s.1 (w, s.2.2)).getD 0)
  | .const y => y
  | .fwd x => (s.2.1 x).getD 0
  | .bwd y => (least (s.2.1 · = some y)).getD 0
/-- The string at which F is asked. -/
def Case.name : Case R C ℓ → Option (Str R ℓ)
  | .node w _ _ => some w
  | _ => none
variable (F : Str R ℓ → R) (ad : W → Addr R C)
/-- One query to F: add F(name) to ρ. -/
def ask : Matrix (Regs W R C ℓ × Mem R C ℓ) (Regs W R C ℓ × Mem R C ℓ) ℂ := pm fun x =>
  (x.1, x.2.1, x.2.2.1, x.2.2.2 + ((case x.2.1 x.2.2.1 (ad x.1.1)).name.map F).getD 0)
def cmp : Matrix (Regs W R C ℓ × Mem R C ℓ) (Regs W R C ℓ × Mem R C ℓ) ℂ :=
  bk fun a => swp fun s => (case s.1 s.2.1 (ad a.1)).par s
def read : Matrix (Regs W R C ℓ × Mem R C ℓ) (Regs W R C ℓ × Mem R C ℓ) ℂ :=
  pm fun x => (addZ x.1 ((case x.2.1 x.2.2.1 (ad x.1.1)).val x.2), x.2)
/-- The simulator: F enters through the two factors ask. -/
def sim : Matrix (Regs W R C ℓ × Mem R C ℓ) (Regs W R C ℓ × Mem R C ℓ) ℂ := ask F ad * (cmp ad * read ad * cmp ad) * ask F ad
def mem0 : Mem R C ℓ := (fun _ => none, fun _ => none, 0)
/-- The final state in the ideal world, with a simulator S that starts in m. -/
def Dist.idealWith {M : Type} [Fintype M] (A : Dist W R C ℓ)
    (S : (Str R ℓ → R) → (W → Addr R C) → Matrix (Regs W R C ℓ × M) (Regs W R C ℓ × M) ℂ) (m : M) :
    Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ := dens fun F : Str R ℓ → R => A.out F (S F) m
def Dist.ideal (A : Dist W R C ℓ) : Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ := A.idealWith sim mem0

end SpongeIndiff
