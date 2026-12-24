import MoulinMajority.Counted.Proof.Programs.BoxBase
open Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
open MoulinMajority.Counted.Programs.Box
variable {E : Library} {v : Val} {c : Code} {m : ℕ}
theorem admitted_made : Made (2 ^ 12) fun g => ∀ E (x : (Row × Fp) × ℕ) w, _root_.Cost.both (_root_.Cost.both row fp) (upto 120) x w →
    Ev E w (Admitted x.1.1 x.1.2 x.2) (sized 2) g (2 ^ 16) := by
  apply Exists.intro; refine ⟨fun E x w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    exact Ev.le (Ev.once (x := (x.1.1, x.1.2, 2 ^ 37 * x.2))
      (f := fun y => y.1.wlo ≤ (y.2.1 - (min (y.2.2 + 2 ^ 37) Moulin.P - 1 : ℕ)).val ∧
        (y.2.1 - (min (y.2.2 + 2 ^ 37) Moulin.P - 1 : ℕ)).val ≤ (y.2.1 - (y.2.2 : ℕ)).val ∧ (y.2.1 - (y.2.2 : ℕ)).val < y.1.whi)
      inferInstance fun _ => inferInstance) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance {r : Row} {x : Fp} {j : ℕ} {ρ} [h : Ev E v ((r, x), j) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both (_root_.Cost.both row fp) (upto 120))] :
    Ev E v (Admitted r x j) (sized 2) (.comp admitted_made.code c) (m + 2 ^ 16 + 1) := h.useAs' s (admitted_made.spec E ((r, x), j))
theorem cellOf_made : Made (2 ^ 14) fun g => ∀ E (z : Held (_root_.Cost.both row fp)),
    Ev E z.w ((List.range 120).findIdx (Admitted z.a.1 z.a.2 ·)) (upto 120) g (2 ^ 25) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have L : Ev E z.w (List.range 120) (many (upto 120) 120) (quote (code (List.range 120))) 1000 :=
      ⟨_, _, run_quote .., (many_code fun x hx => ⟨rfl, (List.mem_range.1 hx).le⟩).le (by simp), by decide +kernel⟩
    exact Ev.le inferInstance (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Simulator
