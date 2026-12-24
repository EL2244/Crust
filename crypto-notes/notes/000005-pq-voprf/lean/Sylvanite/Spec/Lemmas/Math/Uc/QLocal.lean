import Sylvanite.Spec.Math.Quantum.Phys
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Uc.QPhys
import Sylvanite.Spec.Lemmas.Eqns.Spec.Quantum
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QPhys
/-!
Lemmas for the quantum engine: a property `Closed` of programs that sequencing, coins and classical calls preserve,
cost lemmas for the effects, and its preservation through `sim` and `callOn`.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Wrap
open Quantum Model
open Sylvanite.Comp hiding pure

/-- A property of programs that sequencing, coins and classical calls preserve. -/
structure Closed {Q O : Type} {R : Q → Type} (W : World Q R O)
    (P : ∀ {α : Type}, SimProg W α → Prop) : Prop where
  pure : ∀ {α} (a : α), P (.pure a)
  bind : ∀ {α β} {c : SimProg W α} {k : α → SimProg W β}, P c → (∀ a, P (k a)) → P (c >>= k)
  sample : ∀ {α β} (p : PMF β) {k : β → SimProg W α}, (∀ b, P (k b)) → P (.sample p k)
  read : ∀ p, P (alone (Uc.read p))

/-- The calls that the program makes to the POPRF simulator. -/
def Asked : Final.SimQ → Prop
  | .session .. | .start .. | .finish .. => False
  | _ => True

/-- Counts the effects. -/
def wEff {E Q G : Type} : (E ⊕ Q) ⊕ G → ℕ | .inl (.inl _) => 1 | _ => 0

section
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] (K : Kit S O)
  {M : Model Q R} {W : World Q R O} {ι : Type}

theorem eff_hon {G : Type} {RG : G → Type} {α} (c : Comp Q R α) :
    (alone (hon c) : M.Adv G RG α).Cost wEff 0 := by
  induction c with
  | pure a => exact .pure _ _
  | query q k ih => exact .query _ _ 0 ih
  | sample p k ih => exact .sample _ _ _ ih

theorem cost_mapM {X β γ : Type} {RX : X → Type} {w} {f : β → Comp X RX γ} (h : ∀ b, (f b).Cost w 0)
    (l : List β) : (l.mapM f).Cost w 0 := by
  induction l with
  | nil => exact .pure _ _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _ 0

theorem eff_core (q : SimQ) (s : Core S) : (core (M := M) K q s).Cost wEff 0 := by
  have lo : ∀ q, (low (M := M) (Leak := Leak) q).Cost wEff 0 := fun q => Cost.ask _
  have te : ∀ (e : Own S.St) ys, (tests (M := M) (Leak := Leak) e ys).Cost wEff 0 := fun e ys =>
    (cost_mapM (fun xy : Bytes × Bytes => lo (.test (e.i, e.tag, xy.1) xy.2)) _).map _
  have el : ∀ (e : Own S.St) (o : Option (List Bytes)),
      (o.elim (Pure.pure false) (tests (M := M) (Leak := Leak) e)).Cost wEff 0 := by
    rintro e (_ | ys); exacts [.pure _ _, te _ _]
  cases q <;> dsimp only [core]
  all_goals repeat' first
    | exact .pure _ _
    | exact lo _
    | exact te _ _
    | exact eff_hon _
    | exact Cost.coin _ _
    | exact cost_mapM (fun x => by exact lo (.hide (_, _, x))) _
    | exact el _ _
    | refine Cost.map ?_ _
    | refine Cost.bind (n := 0) (m := 0) ?_ fun _ => ?_
    | split

variable {P : ∀ {α : Type}, SimProg W α → Prop} (hP : Closed W P)
include hP

theorem Closed.map {α β} {c : SimProg W α} (h : P c) (f : α → β) : P (f <$> c) :=
  hP.bind h fun _ => hP.pure _

theorem Closed.sim {Y σ α : Type} {RY : Y → Type} {w : Y → ℕ} {h : ∀ y, σ → SimProg W (RY y × σ)}
    (hh : ∀ y s, w y = 0 → P (h y s)) {c : Comp Y RY α} (hc : c.Cost w 0) (s) : P (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact hP.pure _
  | query y k ih =>
    obtain ⟨h0, hk⟩ := hc.of_query
    exact hP.bind (hh y s (by omega)) fun o => ih _ ((hk _).mono (by omega)) _
  | sample p k ih => exact hP.sample p fun b => ih b (hc.of_sample b) s

variable {eng : ∀ q : (M.E ⊕ Q) ⊕ Final.SimQ, ι × Purse O →
    SimProg W (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × (ι × Purse O))}
  (h₁ : ∀ q s, P (eng (.inl (.inr q)) s)) (h₂ : ∀ q, Asked q → ∀ s, P (eng (.inr q) s))
include h₁ h₂

theorem Closed.callOn (q : SimQ) (s) : P (callOn K eng q s) := by
  have lo : ∀ q s, P (lowOn (S := S) eng q s) := fun q s => by
    cases q <;> dsimp only [lowOn]
    any_goals first | exact h₂ _ (by trivial) _ | exact hP.map (h₂ _ (by trivial) _) _ | exact hP.pure _
    exact hP.bind (h₂ _ (by trivial) _) fun _ => hP.bind (hP.read _) fun _ => hP.map (h₂ _ (by trivial) _) _
  have co : ∀ q s, P (coreOn K eng q s) := fun q s => hP.map (hP.sim (by
    rintro ((e | q) | q) s h
    exacts [absurd h one_ne_zero, h₁ _ _, lo _ _]) (eff_core K q _) _) _
  have pe : ∀ i t l s, P (permitsOn eng i t l s) := fun i t l => by
    induction l with
    | nil => exact fun _ => hP.pure _
    | cons n l ih => exact fun _ => hP.bind (h₂ _ (by trivial) _) fun _ => ih _
  cases q <;> dsimp only [Wrap.callOn]
  any_goals first | exact co _ _ | exact hP.map (h₂ _ (by trivial) _) _
  refine hP.bind (co _ _) fun _ => ?_
  split
  exacts [hP.map (pe _ _ _ _) _, hP.pure _]
end

end Sylvanite.Final.Uc.Wrap
