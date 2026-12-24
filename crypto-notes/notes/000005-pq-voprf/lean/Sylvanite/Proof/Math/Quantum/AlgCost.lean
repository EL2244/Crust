import Sylvanite.Spec.Math.Quantum.AlgCost
import Sylvanite.Proof.Math.Quantum.Alg
/-!
Resources of the compiled algorithm. Each call of the game becomes at most three operations, and
the game itself, the adversary in it included, is run once.
-/
open ENNReal
namespace Sylvanite
open Comp hiding pure
set_option linter.unusedSectionVars false

theorem Comp.Cost.simE {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type} {w : Q → ℕ}
    {w' : Q' → ℕ} {h : ∀ q, σ → Comp Q' R' (Option (R q × σ))} (hh : ∀ q s, Cost w' (h q s) (w q))
    {c : Comp Q R α} {n : ℕ} (hc : Cost w c n) (s : σ) : Cost w' (c.simE h s) n := by
  induction hc generalizing s with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b s
  | query q k n _ ih =>
    refine (hh q s).bind (f := fun o => o.elim (.pure none) fun o => (k o.1).simE h o.2) ?_
    rintro (_ | o)
    · exact .pure _ _
    · exact ih _ _

namespace Quantum
variable {Q Q₂ Y β α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)]
  {M : Reg Q} {D₂ : Finset Q₂}

def Price.ap (p : Price) : AP R → ℕ
  | .ask _ => p.read
  | .prog .. => 0

/-- What the calls of a game cost at these prices when a query costs `a`. -/
def Price.call {Q' : Type} {R' : Q' → Type} {M' : Reg Q'} (p : Price) (a : Query R' M' → ℕ)
    (w : Y → ℕ) : ((Op R' M' ⊕ AP R) ⊕ (Part R → β)) ⊕ Y → ℕ
  | .inl (.inl (.inl (.act _))) => p.act
  | .inl (.inl (.inl (.query q))) => a q
  | .inl (.inl (.inr x)) => p.ap x
  | .inl (.inr _) => p.meas
  | .inr y => w y

open Classical in
noncomputable def Price.mixed (p : Price) (m : Mixed R M R₂ D₂) : ℕ :=
  2 * p.swap + if ∀ w, m.rgt w = none then p.ctrl else p.oracle

variable (p : Price) (w : Y → ℕ)

theorem cost_cop (o : COp β R R₂ M D₂) :
    (cop (RY := RY) o).Cost (Sum.elim p.op w) (p.op o) := Cost.ask _

theorem cost_mixed (m : Mixed R M R₂ D₂) (L) :
    (m.compile (β := β) (RY := RY) L).Cost (Sum.elim p.op w) (p.mixed m) := by
  unfold Mixed.compile Price.mixed
  split_ifs
  · exact (cost_cop p w (.swap L m)).bind' (fun _ => (cost_cop p w (.ctrl L m)).bind
      fun _ => cost_cop p w (.swap L m)) (by simp only [Price.op]; omega)
  · exact (cost_cop p w (.swap L m)).bind' (fun _ => (cost_cop p w (.oracle L m)).bind
      fun _ => cost_cop p w (.swap L m)) (by simp only [Price.op]; omega)

theorem cost_ap (x : AP R) (L) :
    (x.compile (β := β) (R₂ := R₂) (M := M) (D₂ := D₂) (RY := RY) L).Cost (Sum.elim p.op w)
      (p.ap x) := by
  cases x with
  | prog q r => exact .pure _ _
  | ask q =>
    simp only [AP.compile]
    split
    · exact .pure _ _
    · split_ifs with h
      · exact (cost_cop p w (.read ⟨q, h⟩)).map _
      · exact ((Cost.coin _ _).map _).map _

theorem cost_compile (x : ((Op R M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y) (L) :
    (compile (R₂ := R₂) (D₂ := D₂) (RY := RY) x L).Cost (Sum.elim p.op w)
      (p.call (fun _ => 2 * p.swap + p.ctrl) w x) := by
  rcases x with (((I | q) | x) | e) | y
  · exact (cost_cop p w (.act I)).map _
  · refine ((cost_mixed p w (.ofQuery q) L).map _).mono (le_of_eq ?_)
    rw [Price.mixed, if_pos (show ∀ w, (Mixed.ofQuery q).rgt w = none from fun _ => rfl)]; rfl
  · exact cost_ap p w x L
  · exact (cost_cop p w (.meas e L)).map _
  · exact (Cost.ask _).map _

/-- An instrument costs one `act`, a query two reflections and one circuit, a classical read at
most one `read`, a measurement one `meas`; other calls are passed on. -/
theorem cost_alg {c : Comp (((Op R M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y)
    (SumR (SumR (SumR OpR APR) fun _ => β) RY) α} {n}
    (hc : c.Cost (p.call (fun _ => 2 * p.swap + p.ctrl) w) n) (L) :
    (alg (R₂ := R₂) (D₂ := D₂) c L).Cost (Sum.elim p.op w) n :=
  Cost.simE (cost_compile p w) hc L

theorem cost_compile₁ {M : Reg (Q ⊕ Q₂)}
    (x : ((Op (SumR R R₂) M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y) (L) :
    (compile₁ (RY := RY) x L).Cost (Sum.elim p.op w)
      (p.call (fun q => p.mixed (.ofSum q)) w x) := by
  rcases x with (((I | q) | x) | e) | y
  · exact (cost_cop p w (.act (M := M.left) I)).map _
  · exact (cost_mixed p w (.ofSum q) L).map _
  · exact cost_ap p w x L
  · exact (cost_cop p w (.meas e L)).map _
  · exact (Cost.ask _).map _

theorem cost_alg₁ {M : Reg (Q ⊕ Q₂)} {c : Comp (((Op (SumR R R₂) M ⊕ AP R) ⊕ (Part R → β)) ⊕ Y)
    (SumR (SumR (SumR OpR APR) fun _ => β) RY) α} {n}
    (hc : c.Cost (p.call (fun q => p.mixed (.ofSum q)) w) n) (L) :
    (alg₁ c L).Cost (Sum.elim p.op w) n :=
  Cost.simE (cost_compile₁ p w) hc L

/-- Only `oracle` queries the second oracle. -/
def Price.queries (a : ℕ) : Price := ⟨0, 0, 0, a, 0, 0⟩

theorem cost_perform {M : Reg Q₂} {γ : Type} [Fintype γ] (K : γ → Lin M.W) (h) (a) :
    (perform (R₂ := R₂) (RY := RY) K h).Cost (weight a w) 0 :=
  Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl

theorem cost_run {c : CProg β R R₂ M D₂ Y RY α} {a n}
    (hc : c.Cost (Sum.elim (Price.queries a).op w) n) : c.run.Cost (weight a w) n := by
  refine Cost.subst (fun x => ?_) hc
  rcases x with (I | ⟨L, m⟩ | ⟨L, m⟩ | ⟨L, m⟩ | x | ⟨e, L⟩) | y
  · exact cost_perform w _ _ a
  · exact cost_perform w _ _ a
  · exact cost_perform w _ _ a
  · exact Cost.ask _
  · exact cost_perform w _ _ a
  · exact (cost_perform w _ _ a).map _
  · exact Cost.ask _

end Quantum
end Sylvanite
