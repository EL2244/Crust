import OneRun.Model
/-! Attackers that query an oracle in superposition, games and reductions that read it, and query budgets. -/
open Finset QuantumRewinding
noncomputable section
namespace OneRun
open Classical

variable {X Y F Q A O Q' A' α β : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The query |x, y⟩ ↦ |x, y + h x⟩, beside a work register F. -/
def oracle (h : X → Y) : Reg (X × Y) F →ₗ[ℂ] Reg (X × Y) F where
  toFun ξ := WithLp.toLp 2 fun p => ξ (p.1, p.2 - h p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem oracle_norm (h : X → Y) (ξ : Reg (X × Y) F) : ‖oracle h ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => (Equiv.subRight (h x)).sum_comp fun y => ‖ξ (x, y)‖ ^ 2

/-- A program with an oracle: instruments that do not depend on the table, queries in superposition and classical
reads of one point. -/
inductive OProg (X Y F : Type) [Fintype X] [Fintype Y] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (α : Type) : Type 1
  | ret (a : α)
  | act {β : Type} (p : Prog (Reg (X × Y) F) (Reg (X × Y) F) β) (whole : ∀ ψ, p.wt ψ = ‖ψ‖ ^ 2) (k : β → OProg X Y F α)
  | query (k : OProg X Y F α)
  | look (x : X) (k : Y → OProg X Y F α)

namespace OProg
/-- The program with the table h. -/
def fix (h : X → Y) : OProg X Y F α → Prog (Reg (X × Y) F) (Reg (X × Y) F) α
  | ret a => .one a 1
  | act p _ k => p.bind fun b => (k b).fix h
  | query k => (Prog.one () (oracle h)).bind fun _ => k.fix h
  | look x k => (k (h x)).fix h

theorem fix_whole (h : X → Y) (p : OProg X Y F α) : ∀ ψ, (p.fix h).wt ψ = ‖ψ‖ ^ 2 := by
  simp only [wt_eq]
  induction p with
  | ret a => intro ψ; simp [fix, mean_one]
  | act p w k ih => intro ψ; simp only [fix, mean_bind, ih]; exact w ψ
  | query k ih =>
    intro ψ; simp only [fix, mean_bind, ih]
    exact (Fintype.sum_unique (ι := Unit) fun _ => ‖oracle h ψ‖ ^ 2).trans (oracle_norm h ψ)
  | look x k ih => exact ih _

def bind : OProg X Y F α → (α → OProg X Y F β) → OProg X Y F β
  | ret a, g => g a
  | act p w k, g => act p w fun b => (k b).bind g
  | query k, g => query (k.bind g)
  | look x k, g => look x fun y => (k y).bind g

/-- From a budget of t queries, every history stays within the budget and ends with an output and a remainder in P. -/
def Spend : OProg X Y F α → ℕ → (α → ℕ → Prop) → Prop
  | ret a, t, P => P a t
  | act p _ k, t, P => ∀ i, (k (p.out i)).Spend t P
  | query k, t, P => 0 < t ∧ k.Spend (t - 1) P
  | look _ k, t, P => 0 < t ∧ ∀ y, (k y).Spend (t - 1) P
end OProg

/-- A quantum attacker with an oracle. Its start does not depend on the table. -/
structure OAttacker (X Y Q A : Type) [Fintype X] [Fintype Y] : Type 1 where
  F : Type
  [norm : NormedAddCommGroup F]
  [inner : InnerProductSpace ℂ F]
  [fin : FiniteDimensional ℂ F]
  M : Type
  start : Prog ℂ (Reg (X × Y) F) M
  unit : start.wt 1 = 1
  step : M → Q → OProg X Y F (M × A)
attribute [instance] OAttacker.norm OAttacker.inner OAttacker.fin

namespace OAttacker
variable (𝒜 : OAttacker X Y Q A)

/-- The attacker with the table h. -/
def fix (h : X → Y) : Attacker Q A where
  E := Reg (X × Y) 𝒜.F
  M := 𝒜.M
  start := 𝒜.start
  unit := 𝒜.unit
  step m q := (𝒜.step m q).fix h
  whole m q := (𝒜.step m q).fix_whole h

/-- The attacker against a partner that supplies the table: each message names the table that answers the queries
of that turn. The partner learns nothing of the queries. -/
def shown : Attacker ((X → Y) × Q) A where
  E := Reg (X × Y) 𝒜.F
  M := 𝒜.M
  start := 𝒜.start
  unit := 𝒜.unit
  step m q := (𝒜.step m q.2).fix q.1
  whole m q := (𝒜.step m q.2).fix_whole q.1

/-- From the memory m, the next n turns make at most t queries. -/
def Within : 𝒜.M → ℕ → ℕ → Prop
  | _, 0, _ => True
  | m, n + 1, t => ∀ q, (𝒜.step m q).Spend t fun r t' => Within r.1 n t'

/-- At most t queries in n turns. -/
def Budget (n t : ℕ) : Prop := ∀ i, 𝒜.Within (𝒜.start.out i) n t
end OAttacker

/-- The game G with the table h beside each message. -/
def Game.under (h : X → Y) : Game Q A O → Game ((X → Y) × Q) A O
  | .done o => .done o
  | .coin μ k => .coin μ fun x => (k x).under h
  | .ask q k => .ask (h, q) fun a => (k a).under h

/-- Draw j from ρ, then play G j with the table h j beside each message. -/
def Game.drawn {J : Type} (ρ : Law J) (h : J → X → Y) (G : J → Game Q A O) : Game ((X → Y) × Q) A O :=
  .coin ρ fun j => (G j).under (h j)

/-- A game that depends on the table only through classical reads. -/
inductive OGame (X Y Q A O : Type) : Type 1
  | done (o : O)
  | coin {Z : Type} (μ : Law Z) (k : Z → OGame X Y Q A O)
  | ask (q : Q) (k : A → OGame X Y Q A O)
  | look (x : X) (k : Y → OGame X Y Q A O)

namespace OGame
/-- The game with the table h. -/
def fix (h : X → Y) : OGame X Y Q A O → Game Q A O
  | done o => .done o
  | coin μ k => .coin μ fun x => (k x).fix h
  | ask q k => .ask q fun a => (k a).fix h
  | look x k => (k (h x)).fix h

/-- From a budget of n turns and r reads, every run stays within the budget and ends in P. -/
def Spend : OGame X Y Q A O → ℕ → ℕ → (O → ℕ → ℕ → Prop) → Prop
  | done o, n, r, P => P o n r
  | coin μ k, n, r, P => ∀ i, (k (μ.val i)).Spend n r P
  | ask _ k, n, r, P => 0 < n ∧ ∀ a, (k a).Spend (n - 1) r P
  | look _ k, n, r, P => 0 < r ∧ ∀ y, (k y).Spend n (r - 1) P
end OGame

/-- The run of G against 𝒜, as one program with the oracle. -/
def OAttacker.play (𝒜 : OAttacker X Y Q A) : OGame X Y Q A O → 𝒜.M → OProg X Y 𝒜.F (O × 𝒜.M)
  | .done o, m => .ret (o, m)
  | .coin μ k, m => .act μ.toss μ.toss_whole fun x => 𝒜.play (k x) m
  | .ask q k, m => (𝒜.step m q).bind fun r => 𝒜.play (k r.2) r.1
  | .look x k, m => .look x fun y => 𝒜.play (k y) m

/-- A reduction that passes the attacker's queries on, unread, and may read the oracle itself. -/
structure OReduction (X Y Q A Q' A' : Type) : Type 1 where
  S : Type
  s₀ : S
  step : S → Q' → OGame X Y Q A (S × A')

namespace OReduction
variable (R : OReduction X Y Q A Q' A')

/-- The reduction with the table h. -/
def fix (h : X → Y) : Reduction Q A Q' A' where
  S := R.S
  s₀ := R.s₀
  step s q := (R.step s q).fix h

/-- The reduction as a classical one, between partners that name the table. -/
def shown : Reduction ((X → Y) × Q) A ((X → Y) × Q') A' where
  S := R.S
  s₀ := R.s₀
  step s q := ((R.step s q.2).fix q.1).under q.1

/-- The reduction and the attacker together: an attacker with the challenger's oracle. -/
def around (𝒜 : OAttacker X Y Q A) : OAttacker X Y Q' A' where
  F := 𝒜.F
  M := R.S × 𝒜.M
  start := relabel 𝒜.start fun m => (R.s₀, m)
  unit := 𝒜.unit
  step m q := (𝒜.play (R.step m.1 q) m.2).bind fun r => .ret ((r.1.1, r.2), r.1.2)

/-- From the memory s, the next k turns with the challenger take at most n turns of the attacker and r reads. -/
def Within : R.S → ℕ → ℕ → ℕ → Prop
  | _, 0, _, _ => True
  | s, k + 1, n, r => ∀ q, (R.step s q).Spend n r fun o n' r' => Within o.1 k n' r'
end OReduction

/-- The values at any t points have the same joint distribution under μ and ν. -/
def Law.Agree (μ ν : Law (X → Y)) (t : ℕ) : Prop :=
  ∀ s : Finset X, s.card ≤ t → ∀ f : (s → Y) → ℝ, μ.ex (fun h => f fun x => h x) = ν.ex fun h => f fun x => h x

end OneRun
