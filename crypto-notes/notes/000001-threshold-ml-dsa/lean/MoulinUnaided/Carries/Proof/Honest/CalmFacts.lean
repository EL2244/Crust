import MoulinUnaided.Carries.Proof.Honest.OwnSent
import MoulinUnaided.Carries.Proof.Honest.Plan
import MoulinUnaided.Proof.EngineWitness.CalmFacts
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} (X : Crew G) (D : Scene G)

def earlyC : Scene G := { X.afterC (X.afterC D 0 1) 0 2 with c1 := (X.coins D).1 }
def lanedC : Scene G :=
  let lane (l : Fin 3) : Form × Fq :=
    ∑ x : Fin 192 × Cell with (X.afterC (earlyC X D) 0 3).L.Shown (X.afterC (earlyC X D) 0 3).t x.1 x.2,
      (X.coins D).2.1.2 l (.inl x) • (one (.inr x), X.shown D x.1 x.2) +
    ∑ i : Fin 2097152, (X.coins D).2.1.2 l (.inr i) • (X.ran D).2.2.getD i 0
  { X.afterC (earlyC X D) 0 3 with c2 := (X.coins D).2.1, lane := lane }
theorem late_eqC : X.lateC D = X.afterC (lanedC X D) 0 6 := rfl
def lastC : Scene G := X.afterC (X.lateC D) (chal X D) 8
def msgC (j : Party G) : Moulin.Engine.Field G → O := (X.τ j).sentC (lastC X D) j (chal X D)
theorem after_alikeC (γ : O) (n : ℕ) {m : ℕ} (h : m ≤ n) : Alike m D (X.afterC D γ n) :=
  ⟨rfl, rfl, rfl, fun f hf => (if_neg (by omega)).symm, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem alike_lateC : Alike 8 (X.lateC D) (lastC X D) := after_alikeC X _ _ _ le_rfl
theorem alike_lanedC : Alike 6 (lanedC X D) (lastC X D) :=
  alike_trans (after_alikeC X _ 0 6 le_rfl) ((alike_lateC X D).mono (by omega))
theorem alike_thirdC : Alike 4 (X.afterC (earlyC X D) 0 3) (lastC X D) :=
  alike_trans (B := lanedC X D) ⟨rfl, rfl, rfl, fun _ _ => rfl, fun h => by omega, fun h => by omega⟩
    ((alike_lanedC X D).mono (by omega))
theorem alike_earlyC : Alike 3 (earlyC X D) (lastC X D) :=
  alike_trans (after_alikeC X _ 0 3 le_rfl) ((alike_thirdC X D).mono (by omega))
theorem alike_secondC : Alike 3 (X.afterC (X.afterC D 0 1) 0 2) (lastC X D) :=
  alike_trans (B := earlyC X D) ⟨rfl, rfl, rfl, fun _ _ => rfl, fun h => by omega, fun h => by omega⟩ (alike_earlyC X D)
theorem alike_firstC : Alike 2 (X.afterC D 0 1) (lastC X D) :=
  alike_trans (after_alikeC X _ 0 2 le_rfl) ((alike_secondC X D).mono (by omega))
theorem alike_startC : Alike 1 D (lastC X D) :=
  alike_trans (after_alikeC X _ 0 1 le_rfl) ((alike_firstC X D).mono (by omega))
theorem after_sumC {A : Scene G} {n : ℕ} (hA : Alike n A (lastC X D)) {γ : O} (hγ : n = 8 → γ = chal X D) {f : Moulin.Engine.Field G}
    (hf : f.step = n) : (X.afterC A γ n).V f = ∑ j ∈ D.t.old, msgC X D j f := by
  show (if f.step = n then ∑ j ∈ A.t.old, _ else _) = _
  rw [if_pos hf, hA.t]
  refine sum_congr rfl fun j _ => ?_
  rw [sent_congrC _ _ hA _ hf.le]
  by_cases h8 : n = 8
  · rw [hγ h8]
    rfl
  · exact sent_gammaC _ _ _ _ _ (by omega)
theorem summedC (f : Moulin.Engine.Field G) : (lastC X D).V f = ∑ j ∈ D.t.old, msgC X D j f := by
  rcases step_cases f with h | h | h | h | h
  · rw [← (alike_firstC X D).V f (by omega), after_sumC X D (alike_startC X D) (by omega) h]
  · rw [← (alike_secondC X D).V f (by omega), after_sumC X D (alike_firstC X D) (by omega) h]
  · rw [← (alike_thirdC X D).V f (by omega), after_sumC X D (alike_earlyC X D) (by omega) h]
  · rw [← (alike_lateC X D).V f (by omega), late_eqC, after_sumC X D (alike_lanedC X D) (by omega) h]
  · exact after_sumC X D (alike_lateC X D) (fun _ => rfl) h

def carryOf (p : Fin 192) : O :=
  onCo (MirroredPick.carry #D.t.old) (∑ j ∈ D.t.old, (X.τ j).sentC (earlyC X D) j 0 (.x p))
def read3C (p : Fin 192) (c : Cell) : Fq := ∑ j ∈ D.t.old, (X.τ j).slots (earlyC X D) j p c - cell ((Q : ℤ) • carryOf X D p) c
def sharesC (j : Party G) : Var → Fq := Sum.elim (fun y => cell (D.phase (X.τ j).x y.1) y.2) fun y =>
  if D.L.Shown D.t y.1 y.2 then 0 else (X.τ j).slots (earlyC X D) j y.1 y.2 -
    if y.1.val % #D.t.old = #{i ∈ D.t.old | i < j} then cell ((Q : ℤ) • carryOf X D y.1) y.2 else 0
end MoulinUnaided.Engine.Witness.Calm
