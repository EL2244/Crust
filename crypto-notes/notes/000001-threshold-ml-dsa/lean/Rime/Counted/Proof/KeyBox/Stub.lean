import Rime.Counted.Proof.KeyBox.Answer
import Rime.Counted.Proof.KeyBox.Ask
import Rime.Counted.Proof.KeyBox.Ends
open Cost
noncomputable section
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
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

theorem ask_made (x : Caps) (lv : ℕ) [Level lv] : Made 20000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ j (s : Box' x.T) z w t,
    oraCall θ φ z w → dataAt j s.data t.fst → _root_.Cost.Ex E δ (lowPort θ φ) (pair w t) (Keygen.ask (T := x.T) x.U x.dl lv s z) exact c (oraFee θ ((rates x lv).at φ) z) := asking_made x lv
theorem answer_made (x : Caps) (lv : ℕ) [Level lv] : Made (pick3 lv 750000 640000 145000) fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) z w t,
    j < 2 ^ 290 → ¬ z.isOra → Served lv z → (opPort θ φ).call z (.inl w) → boxAt a j s t → _root_.Cost.Ex E δ (lowPort θ φ) (pair w t)
      (Keygen.answer (T := x.T) x.U x.dl lv z s) (both ((opPort θ φ).reply z) (boxAt a (j + 1))) c ((opPort θ ((rates x lv).at φ)).fee z) := answering_made x lv
theorem first_made (x : Caps) : Made 2000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ v,
    _root_.Cost.Ex E δ (lowPort θ φ) v (boxFirst x.T) (both any (boxAt (num 0) 0)) c (firstPrice.at φ) := begin_made x
theorem last_made (x : Caps) : Made 430000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j (s : Box' x.T) o w t, j < 2 ^ 290 →
    maybe (strings φ) o w → boxAt a j s t → _root_.Cost.Ex E δ (lowPort θ φ) (pair w t) (boxLast (Model.claim x.weak) o s) (sized 2) c
      (lastPrice.at φ + 354000 * j) := end_made x
end Rime.Counted.KeyBox
