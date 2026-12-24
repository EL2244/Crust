import Sylvanite.Spec.Uc.QFree
import Sylvanite.Spec.Lemmas.Math.Uc.QLocal
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Quantum.OpenDefs
import Sylvanite.Spec.Uc.QCosts
import Sylvanite.Proof.Math.Final.Core
/-! The queries of the physical simulator. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Wrap
open Quantum Model
open Sylvanite.Comp hiding pure

theorem cost_mapM' {X β γ : Type} {RX : X → Type} {w n} {f : β → Comp X RX γ} (h : ∀ b, (f b).Cost w n)
    (l : List β) : (l.mapM f).Cost w (l.length * n) := by
  induction l with
  | nil => exact .pure _ _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((h a).bind fun _ => ih.bind fun _ => .pure _ 0).mono (by simp [add_mul]; omega)

/-- A hash query costs `a` and a call of the servers `c`; a test is two calls and a read, and hiding is free. -/
def wSpend {E Q : Type} (a c : ℕ) : (E ⊕ Q) ⊕ Low → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => a
  | .inr (.test ..) => 2 * c + 1
  | .inr (.hide _) => 0
  | .inr _ => c

section
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] {K : Kit S O}
  {M : Model Q R} {C : S.ClientSim} {a c cKey cLoad cBlind cEval cFin cVal : ℕ}

theorem core_hon {α} {p : Comp Q R α} {n} (h : p.QBound n) :
    (alone (hon p) : M.Adv Low (Low.Ans Leak) α).Cost (wSpend a c) (n * a) := by
  induction h with
  | pure x n => exact .pure _ _
  | query q k n _ ih => exact (Cost.query (w := wSpend a c) (.inl (.inr q)) _ _ ih).mono (by simp [wSpend, add_mul])
  | sample p k n _ ih => exact .sample _ _ _ ih

theorem cost_core (hc : S.Costs C cKey cLoad cBlind cEval cFin cVal)
    (ha : ∀ pk t r x, (K.again pk t r x).QBound cEval) (q : SimQ) (s : Core S) :
    (core (M := M) K q s).Cost (wSpend a c) (match q with
      | .finish .. => cFin * a + S.nOut * (2 * c + 1)
      | q => callCost a c S.nOut cLoad cBlind cEval cFin q) := by
  have lo : ∀ q, (low (M := M) (Leak := Leak) q).Cost (wSpend a c) (wSpend (E := M.E) (Q := Q) a c (.inr q)) :=
    fun q => Cost.ask _
  have te : ∀ (e : Own S.St) ys, (tests (M := M) (Leak := Leak) e ys).Cost (wSpend a c)
      (S.nOut * (2 * c + 1)) := fun e ys =>
    ((cost_mapM' (fun xy : Bytes × Bytes => lo (.test (e.i, e.tag, xy.1) xy.2)) _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le ..))).map _
  cases q with
  | key | corrupt | upkeep => exact (lo _).map _
  | permit | verdict => exact .pure _ _
  | accept i t req =>
    dsimp only [core, callCost]; split
    · exact ((core_hon (ha ..)).map _).mono (by omega)
    · exact ((lo _).map _).mono (by simp [wSpend])
  | respond i t req =>
    dsimp only [core, callCost]; split
    · exact .pure _ _
    rw [add_assoc]
    refine (lo _).bind fun _ => ?_
    split
    swap; · exact .pure _ _
    refine (core_hon (hc.finalize ..)).bind fun o => Cost.bind (m := 0) ?_ fun _ => .pure _ _
    cases o.1.2
    exacts [.pure _ _, te _ _]
  | load l =>
    refine (core_hon ?_).map _
    cases l <;> dsimp only [Scheme.clients]
    · exact (hc.validate ..).bind fun _ => .pure _ 0
    · split
      exacts [.pure _ _, (hc.stored ..).bind fun _ => .pure _ 0]
  | start j k t lens =>
    dsimp only [core, callCost]
    split; · exact .pure _ _
    split; · exact .pure _ _
    split; · exact (core_hon (hc.blind ..)).map _
    exact ((Cost.coin _ 0).bind fun xs => ((cost_mapM' (n := 0) (fun x => lo (.hide (_, _, x))) xs).bind
      fun _ => (core_hon (hc.blind ..)).bind fun _ => .pure _ 0).mono (m := cBlind * a) (by simp)).mono (by simp)
  | finish j resp =>
    dsimp only [core]
    split; · exact .pure _ _
    refine (core_hon (hc.finalize ..)).bind fun o => ?_
    split
    swap; · exact .pure _ _
    split
    · exact .pure _ _
    · exact (te _ _).bind fun _ => .pure _ 0

variable {W : World Q R O} {ι : Type} {w : (W.M.E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ}
  {eng : ∀ q : (M.E ⊕ Q) ⊕ Final.SimQ, ι × Purse O →
    SimProg W (SumR (SumR M.RE R) (Final.SimQ.Ans Leak) q × (ι × Purse O))}

theorem cost_callOn (hc : S.Costs C cKey cLoad cBlind cEval cFin cVal)
    (ha : ∀ pk t r x, (K.again pk t r x).QBound cEval) (hw : ∀ p, w (.inl (.inr (.inr p))) ≤ 1)
    (h₁ : ∀ q s, (eng (.inl (.inr q)) s).Cost w a) (h₂ : ∀ q, Asked q → ∀ s, (eng (.inr q) s).Cost w c) (q s) :
    (callOn K eng q s).Cost w (callCost a c S.nOut cLoad cBlind cEval cFin q) := by
  have lo : ∀ q s, (lowOn (S := S) eng q s).Cost w (wSpend (E := M.E) (Q := Q) a c (.inr q)) := fun q s => by
    cases q <;> dsimp only [lowOn]
    any_goals first | exact h₂ _ (by trivial) _ | exact (h₂ _ (by trivial) _).map _ | exact .pure _ _
    exact ((h₂ _ (by trivial) _).bind fun _ => Cost.bind (n := 1) ((Cost.query (w := w) _ _ 0 fun _ => .pure _ _).mono
      (by simpa using hw _)) fun _ => (h₂ _ (by trivial) _).map _).mono (by simp [wSpend]; omega)
  have co : ∀ q s n, (core (M := M) K q s.1).Cost (wSpend a c) n → (coreOn K eng q s).Cost w n := fun q s n h => by
    refine Cost.map ?_ _
    have e := eff_core (M := M) K q s.1
    generalize core (M := M) K q s.1 = p at h e
    generalize s.2 = t
    induction h generalizing t with
    | pure x n => exact .pure _ _
    | sample p k n _ ih => exact .sample _ _ _ fun b => ih b (e.of_sample b) t
    | query x k n _ ih =>
      obtain ⟨e0, e1⟩ := e.of_query
      refine Cost.bind ?_ fun o => ih _ ((e1 _).mono (by omega)) _
      rcases x with (x | x) | x
      exacts [absurd e0 (by simp [wEff]), h₁ _ _, lo _ _]
  have pe : ∀ i t l s, (permitsOn eng i t l s).Cost w (l.length * c) := fun i t l => by
    induction l with
    | nil => exact fun _ => .pure _ _
    | cons n l ih => exact fun _ => ((h₂ _ (by trivial) _).bind fun _ => ih _).mono (by simp [add_mul]; omega)
  cases q
  any_goals exact co _ _ _ (cost_core hc ha _ _)
  any_goals exact (h₂ _ (by trivial) _).map _
  refine (co _ _ _ (cost_core hc ha _ _)).bind fun ⟨_, _⟩ => ?_
  dsimp only
  split
  exacts [((pe _ _ _ _).mono (Nat.mul_le_mul_right _ (List.length_take_le ..))).map _, .pure _ _]
end

variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] (K : Kit S O)
  {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} (X : Final.QSim R R' M Leak)
  (blank : O)

/-- Superposition queries and purchases of a POPRF simulator: `a` for a hash query, `c` for a call. -/
structure Spends (a c : ℕ) : Prop where
  wake : ∀ s, (X.wake s).Cost (weight 1 (Sum.elim (fun _ => 0) fun _ => 1)) 0
  query : ∀ q s, (X.query q s).Cost (weight 1 (Sum.elim (fun _ => 0) fun _ => 1)) a
  hash : ∀ q s, (X.call (.inl q) s).Cost (weight 1 (Sum.elim (fun _ => 0) fun _ => 1)) a
  call : ∀ q, Asked q → ∀ s, (X.call (.inr q) s).Cost (weight 1 (Sum.elim (fun _ => 0) fun _ => 1)) c

end Sylvanite.Final.Uc.Wrap
