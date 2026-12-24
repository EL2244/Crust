import Moulin.LosesHidden
import Moulin.LosesHeard
import Adaptive.Side
import Adaptive.ControlsD
/-! Controls: the statements on shares and disputes under adaptive corruption bound the static games, with the same budgets. No theorem uses them. -/
namespace Threshold.Moulin.Toy
open Skel Lang Control Classical

variable {α τ : Type} {W : Num → Com} {code : Entry → Lang.Proc} {z : Size} {ν : Nat} {γ : Rat}
theorem budget_raised {f : Cmd XQ → Nat} {a : Nat} : ∀ {A : Prog (Cmd XQ) Ans α} {n}, A.Budget f n →
    (raised A : AdvA (Cmd XQ) α).Budget (·.cost (fun c => ((some c).map f).getD 0) a) n
  | .ret _, _, _ => trivial
  | .ask .., _, h => by rw [raised]; exact ⟨h.1, fun | .inl b => budget_raised (h.2 b) | .inr _ => fun b _ => nomatch b⟩
  | .coin .., _, h => fun b s => budget_raised (h b s)
/-- The premises of the static statements, a count of replies to round 1, and the count of sets. -/
def Static (W : Num → Com) (A : Prog (Cmd XQ) Ans α) (z : Size) (ν : Nat) (γ : Rat) : Prop :=
  (∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) ∧ Spread γ ∧ z.q ≤ 2 ^ 252 ∧ z.n ≤ 2 ^ 59 ∧ A.Budget Cmd.isXof z.q ∧ A.Budget Cmd.isCall z.n ∧
    A.Budget Cmd.isMake z.k ∧ A.Budget Cmd.isKeyRun z.r ∧ A.Budget Cmd.isKeygen z.g ∧ A.Budget Cmd.isFirst z.u
theorem Static.within {A : Prog (Cmd XQ) Ans α} (h : Static W A z ν γ) : Within some W (raised A) z ν γ :=
  let ⟨a, b, c, d, e1, e2, e3, e4, e5, e6⟩ := h
  ⟨a, b, c, d, budget_raised e1, budget_raised e2, budget_raised e3, budget_raised e4, budget_raised e5, budget_raised e6⟩
theorem left_owned {w : World Store} {t : τ} (h : Owned W w) : State.left (W, w, t) = w := by
  unfold State.left; rw [List.filter_eq_self.2 fun x m => decide_eq_true (h.1 x m)]
theorem via_unit {σ : Type} (m : Machine XQ σ) : ∀ (A : Prog (Cmd XQ) Ans α) (w : World σ),
    A.via (step0 m W) (w, ()) = (A.via (step m W) w).map fun r => (r.1, r.2, ())
  | .ret _, _ => rfl
  | .ask c k, w => by simp only [Prog.via, step0, Orc.map_bind', Orc.bind_map', via_unit m]
  | .coin d k, w => congrArg (Prog.coin d) (funext fun b => via_unit m (k b) w)
/-- **The game on shares with adaptive corruption holds the static one.** -/
theorem hiddenA_static {red} (h : HiddenA code red) {A} (s : Static W A z ν γ) :
    Bounds (foundWith (fun _ => True) code W A) (z.g * tieLoss (z.all 0) + checks z ν) (red W (raised A) z) z ν γ := by
  have k := h W _ z ν γ s.within
  rw [chance, stepLA, raised_case (evenL _) _ (fin' := fun r => .ret (decide (found (codeMachine code) W r.2 r.1)))
    (fun a s o => by dsimp only; rw [left_owned o]) A _ _ owned_start] at k
  simp only [foundWith, true_and]
  exact k
/-- **The game on disputes with adaptive corruption holds the static one.** -/
theorem heardA_static {red} (h : HeardA code red) {A} (s : Static W A z ν γ) :
    Below (heardWith (fun _ => True) code W A) 0 (red W (raised A) z) z 2 γ := by
  have k := h W _ z ν γ s.within
  rw [chance, stepA, raised_case (even0 _) _ (fin' := fun r => (step (codeMachine code) W r.2.1 (.hear r.1.1 r.1.2.1)).map fun t => decide (exposed W t.2 r.1 t.1))
    (fun a s o => by dsimp only; rw [left_owned o]) A _ _ owned_start, via_unit, Orc.map_bind'] at k
  simp only [heardWith, true_and]
  exact k
/-- The plays of the controls meet these premises. -/
theorem plays_static (hW : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (hγ : Spread γ) (modq : Bool) (p : Id) (j : Nat) (y pk inp c c' : Octets) :
    let N := (W p.1).N
    Static W (spy W modq p j y pk) ⟨0, 2 * N + 6, N, 3, 4, 1⟩ ν γ ∧ Static W (plead W p j inp c c') ⟨0, 2 * N + 3, N, 2, 3, 0⟩ ν γ := by
  have l : (W p.1).N ≤ 128 := (hW _).1.2.2.2.1
  obtain ⟨b1, b2, b3, b4, b5⟩ := spy_budget (W := W) (modq := modq) (p := p) (j := j) (y := y) (pk := pk)
  obtain ⟨d1, d2, d3, d4, d5⟩ := plead_budget (W := W) (p := p) (j := j) (inp := inp) (c := c) (c' := c')
  refine ⟨⟨hW, hγ, Nat.zero_le _, by dsimp only; omega, b1, b2, b3, b4, b5,
    (keys_budget (a := 0) (b := 0) (n := 1) (fun _ => rfl) (fun _ _ => rfl) ?_ _).mono (by dsimp only; omega)⟩, hW, hγ, Nat.zero_le _, by dsimp only; omega,
    d1, d2, d3, d4, d5, (keys_budget (a := 0) (b := 0) (n := 0) (fun _ => rfl) (fun _ _ => rfl) ?_ _).mono (by dsimp only; omega)⟩ <;>
    simp [spyRest, Prog.Budget, Cmd.isFirst]
end Threshold.Moulin.Toy

/-- info: 'Threshold.Moulin.Toy.hiddenA_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.hiddenA_static
/-- info: 'Threshold.Moulin.Toy.heardA_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.heardA_static
/-- info: 'Threshold.Moulin.Toy.plays_static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Toy.plays_static
