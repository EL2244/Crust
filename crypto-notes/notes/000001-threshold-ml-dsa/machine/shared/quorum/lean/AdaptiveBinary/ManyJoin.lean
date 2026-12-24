import AdaptiveBinary.Join
import AdaptiveBinary.ManyStmt
/-! The strong form on machine code, from that on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hB hT
theorem stepsM (O : Oracle) : Steps O (off B code) (answer tr) (fun W s c => stepM (machine B code c.2) W s c.1) (stepM (prog code)) where
  nil _ := answer_nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [stepM, under_map]
    exact step_le hB hT hW hc hw ⟨fun _ => h1 _, fun a a' w z _ e => h2 a a' w _ z e, fun a w e f => h3 a w _ e f⟩
theorem winsOn_le {W} (ok) (A : AdvA (CmdOn ι) Many) (b : A.Budget (·.cost (off B code) 0) 0) (hW : ∀ d, (W d).Fit) :
    winsOn B code W ok A ≤ chance (stepMA (prog code)) (W, start _, [])
      (fun o s => wonM (prog code) Fips.verify (ok o s) o s) (wrapL (answer tr) (A.map id)) :=
  wins_leR (fun O => (stepsM hB hT O).rel) some (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [wonM, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b hW rfl
theorem strongA_on {red} (h : StrongA (fun e => opened (code e)) red) : StrongOnA B code (liftA (answer tr) id red) := fun W A z ν γ a b =>
  bounds_le (winsOn_le hB hT _ A b fun d => (a.1 d).1) (h W _ z ν γ (within_wrap id a))
theorem boundA_on {red} (h : BoundA (fun e => opened (code e)) red) : BoundOnA B code (liftA (answer tr) id red) := fun W A z ν γ a b =>
  bounds_le (winsOn_le hB hT _ A b fun d => (a.1 d).1) (h W _ z ν γ (within_wrap id a))
theorem singleA_on {red} (h : SingleA (fun e => opened (code e)) red) : SingleOnA B code (liftA (answer tr) id red) := fun W A z ν γ a b =>
  below_le (winsOn_le hB hT _ A b fun d => (a.1 d).1) (h W _ z ν γ (within_wrap id a))
end Threshold.Moulin.On
