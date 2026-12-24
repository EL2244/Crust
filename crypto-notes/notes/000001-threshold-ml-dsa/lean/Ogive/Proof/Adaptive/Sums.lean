import Ogive.Proof.Adaptive.Recast
/-! # The sum over guesses, and the adaptive games on the oracles of a static game -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
variable {f : Form} {slots : Bool} {Γ : Setting}

namespace Adaptive
section
variable {I Q σ κ ι : Type} {R : Q → Type} (first : Code f Γ (I × σ)) (host : (x : Q) → σ → Code f Γ (R x × σ))
  (key : σ → Option κ) (pk : σ → κ → PK) (bad : σ → Option Γ.Party) (log : σ → List (Entry f Γ))
/-- The verdict of an adaptive game, from the parts of its state. -/
def judge (new : Aim f Γ) (o : Forgery) (w : σ) : Code f Γ Bool := (key w).elim (pure false) fun s => wins (new (bad w)) (pk w s) (log w) o
theorem judge_eq (new : Aim f Γ) (o : Forgery) (w : σ) : judge key pk bad log new o w =
    (fun b : Prop × Forgery × σ => decide (b.1 ∧ new (bad b.2.2) (log b.2.2) b.2.1.1)) <$>
      (·, o, w) <$> (key w).elim (pure False) fun s => accepts fips 55 (pk w s) o.1 o.2 := by
  unfold judge
  cases key w with
  | none => simp only [Option.elim_none, map_pure, false_and, decide_false]
  | some s => simp only [Option.elim_some, wins, Functor.map_map]
theorem judge_le_sum [Fintype ι] (new : Aim f Γ) (news : ι → Aim f Γ) (e : ∀ b l m, new b l m → ∃ u, news u b l m) (A : I → Prog Q R Forgery) :
    (Game.on Ora.law first host (judge key pk bad log new)).chance A ≤ ∑ u, (Game.on Ora.law first host (judge key pk bad log (news u))).chance A := by
  have eq (new : Aim f Γ) := funext₂ (judge_eq key pk bad log new)
  simp only [eq]
  refine on_le_sum _ _ _ _ _ _ (fun b h => ?_) A
  obtain ⟨u, hu⟩ := e _ _ _ (of_decide_eq_true h).2
  exact ⟨u, decide_eq_true ⟨(of_decide_eq_true h).1, hu⟩⟩
theorem judge_le (new new' : Aim f Γ) (e : ∀ b l m, new b l m → new' b l m) (A : I → Prog Q R Forgery) :
    (Game.on Ora.law first host (judge key pk bad log new)).chance A ≤ (Game.on Ora.law first host (judge key pk bad log new')).chance A :=
  (judge_le_sum first host key pk bad log new (fun _ : Unit => new') (fun b l m h => ⟨(), e b l m h⟩) A).trans_eq (Fintype.sum_unique _)
theorem on_recast {α : Type} (u : Γ.Party) (last : α → σ → Code f Γ Bool) (A : I → Prog Q R α) : (Game.on Ora.law first host last).chance A =
    (Game.on Ora.law (recast u first) (fun c w => recast u (host c w)) fun o w => recast u (last o w)).chance A :=
  (on_via _ (lazy_recast u) first host last A).symm
end
end Adaptive
open Adaptive

namespace Three.Adaptive
theorem game_eq (new : Aim .three Γ) : game new = .on Ora.law first host (verdict new) := by
  unfold game; congr 1; funext c w; cases c <;> rfl
theorem sums : Sums := fun Γ 𝒜 new => by
  simp only [game_eq]
  exact ⟨fun news e => judge_le_sum first host (·.2.2.key) (fun w s => .of w.1 (vector w.1.2 s)) (·.2.2.bad) (·.2.2.log) new news e 𝒜,
    fun new' e => judge_le first host (·.2.2.key) (fun w s => .of w.1 (vector w.1.2 s)) (·.2.2.bad) (·.2.2.log) new new' e 𝒜⟩
theorem moves : Moves := fun Γ u 𝒜 new => by rw [game_eq]; exact on_recast first host u _ 𝒜
end Three.Adaptive

namespace Pairs.Adaptive
theorem game_eq (new : Aim (.pairs slots) Γ) : game new = .on Ora.law first host (verdict new) := by
  unfold game; congr 1; funext c w; cases c <;> rfl
theorem sums : Sums := fun slots Γ 𝒜 new => by
  simp only [game_eq]
  exact ⟨fun news e => judge_le_sum first host (·.2.2.key) (fun w s => .of w.1 (vector w.1.2 s)) (·.2.2.bad) (·.2.2.log) new news e 𝒜,
    fun new' e => judge_le first host (·.2.2.key) (fun w s => .of w.1 (vector w.1.2 s)) (·.2.2.bad) (·.2.2.log) new new' e 𝒜⟩
theorem moves : Moves := fun slots Γ u 𝒜 new => by rw [game_eq]; exact on_recast first host u _ 𝒜
end Pairs.Adaptive
end Ogive
