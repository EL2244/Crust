import Rime.Counted.Proof.KeyBox.Read
open Cost
noncomputable section
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

theorem matrix_made (x : Caps) (lv : ℕ) [h : Level lv] : Made 500 (Reading x (α := Mat) (β := Key) (fun s y => Keygen.ask (T := x.T) x.U x.dl lv s (.a y)) (fun _ => True) matrix
    { a := 1000, big := 1, bit := 261 }) := by
  rcases h.out with rfl | rfl | rfl
  all_goals
    apply Exists.intro; refine ⟨fun E φ _ θ δ j s z t l g => ?_, ?_⟩
    · have : Has _ s.data t := ⟨g⟩; have : Has key z (code z) := ⟨tight rfl⟩
      simp only [Keygen.ask, Nat.reduceLeDiff, false_and, true_and, ↓reduceIte, base_typed, cell_typed, Ora.Ans, Point.Ans, Cell.Ans]
      exact Ex.mono inferInstance Sub.out (by simp only [Price.at]; omega)
    · exact Sized.out.trans (by decide +kernel)
instance [Lends E x φ] [Level lv] {y : Key} [h : Ev E v y (sized b) c n] [h' : Ev E v s.data (dataAt j) c' n'] :
    _root_.Cost.Ex (α := Mat) E δ (lowPort θ φ) v (Keygen.ask (T := x.T) x.U x.dl lv s (.a y)) matrix (.comp (Level.code (@matrix_made x lv)) (.pair c c'))
                  (n + n' + 1 + (1000 + φ.big + 261 * φ.bit) + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ g.1 ▸ (Level.spec (@matrix_made x lv) E φ θ δ j s y _ trivial g').mono (fun _ _ => id) (by
    simp only [Price.at]; omega)
end Rime.Counted.KeyBox
