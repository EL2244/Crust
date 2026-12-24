import Gyre.Engine.Statement.AnyCircuit
import Gyre.Engine.Statement.Sharing
/-! # Shared definitions of the proof: sharings as polynomials, true transcripts, luck -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {S S' α : Type}

/-- The program with `φ` applied to each held value. -/
def Plan.map (φ : S → S') : Plan S → Plan S'
  | .sum v k => .sum (v.map φ) fun o => (k o).map φ
  | .coin k => .coin fun r => (k r).map φ
  | .echo k => .echo (k.map φ)
  | .show v n k => .show (v.map φ) n fun o => (k o).map φ
  | .tell v k => .tell (v.map φ) (k.map φ)
  | .lock k => .lock (k.map φ)
  | .ask k => .ask fun m => (k m).map φ
  | .store rho t s1 => .store rho t (φ ∘ s1)
  | .stop => .stop
/-- On every branch, sums have degree at most `2f` and all other values at most `f`. -/
def Plan.Low (f : ℕ) : Plan Fq[X] → Prop
  | .sum v k => (∀ x ∈ v, x.natDegree ≤ 2 * f) ∧ ∀ o, (k o).Low f
  | .coin k => ∀ r, (k r).Low f
  | .echo k => k.Low f
  | .show v _ k => (∀ x ∈ v, x.natDegree ≤ f) ∧ ∀ o, (k o).Low f
  | .tell v k => (∀ x ∈ v, x.natDegree ≤ f) ∧ k.Low f
  | .lock k => k.Low f
  | .ask k => ∀ m, (k m).Low f
  | .store _ _ s1 => ∀ i, (s1 i).natDegree ≤ f
  | .stop => True
/-- Each opened vector of `V` is the vector that the program, run in the clear, holds at that place. -/
def Plan.True (c : Plan Fq) : View p → Prop
  | [] => _root_.True
  | e :: V => (match c, e with | .sum v _, .sums o => o = v | .show v .., .shown o => o = v | _, _ => _root_.True) ∧
      (c.after e).1.True V

/-! ## True sharings -/
/-- The extracted values themselves. -/
def tapeClear (ω : Coins p) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (x : ℕ) : Fq :=
  (tapePoly ω M D h x).eval 0

/-! ## Luck -/
/-- The values of `γ` at which `f + 2` listed honest members, whose points fit no polynomials of degree `f`, have totals that do. -/
def badDeal (M : Members p) (v : Party p → Rows p Fq) : Set (Ext Fq) :=
  {γ | #{i | (M i).isSome} ≤ p.T + p.f ∧ ∃ J : Finset (Party p), #J = p.f + 2 ∧ (∀ j ∈ J, (M j).isSome ∧ j ∉ p.C) ∧
    (¬ ∀ t, ∃ P : Fq[X], P.natDegree ≤ p.f ∧ ∀ j ∈ J, P.eval (point j) = v j t) ∧
    ∃ σ : Fin (p.f + 1) → Ext Fq, ∀ j ∈ J, ∑ e, point j ^ e.val • σ e = total γ (v j)}
/-- The points of the members of `A` lie on polynomials of degree `f`. -/
def Fit (A : Finset (Party p)) (v : Party p → Rows p Fq) : Prop :=
  ∀ t, ∃ P : Fq[X], P.natDegree ≤ p.f ∧ ∀ j ∈ A, P.eval (point j) = v j t
end Gyre.Engine
