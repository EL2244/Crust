import Common.OracleGames.Statement.HideStems
import Common.Prog
import Common.Dist
import Common.Tools.Mean
/-! # The rule Hide for hosts that are plain functions of a state drawn at the start

A proof that draws all tables ahead has hosts with no chance and no oracle below. Rule is Hide.Resists for such hosts,
with the condition on naming a point asked of programs with no draw alone. Bridged says that Resists gives Rule, and
BridgedOn says that ResistsOn gives RuleOn. -/
noncomputable section
open Classical
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}
namespace Common
/-- The program draws nothing. -/
def Prog.Plain : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ r, (k r).Plain
namespace Join
/-- The value of a program against the handler h from the state s, with the pay g on its result and last state. -/
def value (h : (x : Q) → σ → PMF (R x × σ)) (g : α → σ → ℝ≥0∞) : Prog Q R α → σ → ℝ≥0∞
  | .ret a, s => g a s
  | .draw p k, s => mean p fun b => value h g (k b) s
  | .ask x k, s => mean (h x s) fun r => value h g (k r.1) r.2
end Join
end Common
namespace Common.Ahead

/-- The value of a program against the handler h, with the pay g on its result and last state. -/
abbrev val (h : (x : Q) → σ → R x × σ) (g : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) : ℝ≥0∞ :=
  Join.value (fun x s => PMF.pure (h x s)) g p s
/-- Two handlers that keep their state at each call of an oracle, and differ only at such calls in the set hit. -/
structure Pair (o : Q → Bool) (h : Bool → (x : Q) → σ → R x × σ) (hit : σ → Q → Prop) : Prop where
  keep : ∀ b x s, o x → (h b x s).2 = s
  same : ∀ x s, ¬ (o x ∧ hit s x) → h true x s = h false x s
def Rule (o : Q → Bool) (a : Prog Q R α) (μ x e : ℝ) : Prop :=
  ∀ (σ : Type) (ν : PMF σ) (h : Bool → (x : Q) → σ → R x × σ) hit (out : α → σ → Prop), Pair o h hit →
    (∀ P : Prog Q R (Option Q), P.Plain →
      mean ν (val (h false) (fun r s => ind (∃ y ∈ r, o y ∧ hit s y)) P) ≤ .ofReal μ) →
    Near (mean ν (val (h true) (fun r s => ind (out r s)) a)).toReal
      (mean ν (val (h false) (fun r s => ind (out r s)) a)).toReal x e
/-- Rule for the hosts whose set hit holds whole stems. The set in use holds the points of hit that o marks. -/
def RuleOn (β : Q → Q) (o : Q → Bool) (a : Prog Q R α) (μ x e : ℝ) : Prop :=
  ∀ (σ : Type) (ν : PMF σ) (h : Bool → (x : Q) → σ → R x × σ) hit (out : α → σ → Prop), Pair o h hit →
    (∀ s y, hit s (β y) ↔ hit s y) → (∀ P : Prog Q R (Option Q), P.Plain →
      mean ν (val (h false) (fun r s => ind (∃ y ∈ r, o y ∧ hit s y)) P) ≤ .ofReal μ) →
    Near (mean ν (val (h true) (fun r s => ind (out r s)) a)).toReal
      (mean ν (val (h false) (fun r s => ind (out r s)) a)).toReal x e
def Bridged : Prop := ∀ (Q α : Type) (R : Q → Type) o (a : Prog Q R α) (μ x e : ℝ), 0 ≤ μ →
  Hide.Resists (Hide.playerLaw o a) μ x e → Rule o a μ x e
/-- The same for whole stems, when a call and its stem have one mark. -/
def BridgedOn : Prop := ∀ (Q α : Type) (R : Q → Type) (β : Q → Q) (o : Q → Bool) (a : Prog Q R α) (μ x e : ℝ),
  (∀ y, o (β y) = o y) → 0 ≤ μ → Hide.ResistsOn β (Hide.playerLaw o a) μ x e → RuleOn β o a μ x e
end Common.Ahead
