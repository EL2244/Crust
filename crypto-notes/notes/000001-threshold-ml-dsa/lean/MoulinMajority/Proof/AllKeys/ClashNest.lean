import Moulin.Model.Window.Defs
import Moulin.Proof.Gauss.Core.GuardMix
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Model.Task
open Common.Hop
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Function Shared.Games Common
open scoped ENNReal
variable {W Y : Type} (q : PMF Y) (put : ℕ → Y → W → W)

def nest : ℕ → (W → ℝ≥0∞) → W → ℝ≥0∞
  | 0, F, w => F w
  | n + 1, F, w => avg q fun v => nest n F (put n v w)

theorem avg_mono' {α : Type} (p : PMF α) {F G : α → ℝ≥0∞} (h : ∀ a, F a ≤ G a) : avg p F ≤ avg p G :=
  avg_le_avg fun a _ => h a
theorem avg_add' {α : Type} (p : PMF α) (F G : α → ℝ≥0∞) : avg p (fun a => F a + G a) = avg p F + avg p G :=
  Shared.Gauss.Core.Mix.avg_add p F G
theorem avg_mul' {α : Type} (p : PMF α) (c : ℝ≥0∞) (F : α → ℝ≥0∞) : avg p (fun a => c * F a) = c * avg p F := by
  simp only [avg, ← ENNReal.tsum_mul_left]; exact tsum_congr fun a => by ring

theorem nest_add (n : ℕ) (F G : W → ℝ≥0∞) (w : W) :
    nest q put n (fun w => F w + G w) w = nest q put n F w + nest q put n G w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [nest, ih, avg_add']
theorem nest_mul (n : ℕ) (c : ℝ≥0∞) (F : W → ℝ≥0∞) (w : W) : nest q put n (fun w => c * F w) w = c * nest q put n F w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [nest, ih, avg_mul']
theorem nest_sum {ι : Type} (s : Finset ι) (n : ℕ) (F : ι → W → ℝ≥0∞) (w : W) :
    nest q put n (fun w => ∑ i ∈ s, F i w) w = ∑ i ∈ s, nest q put n (F i) w := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := nest_mul q put n 0 (fun _ => 0) w
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [nest_add, ih]

theorem val_nest {Q α σ : Type} {R : Q → Type} (H : W → (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞)
    (p : Prog Q R α) (s : σ) (Free : ℕ → W → Prop) (hfree : ∀ n m v w, m < n → Free m w → Free m (put n v w))
    (late : ∀ n w, Free n w → val (H w) fin p s = avg q fun v => val (H (put n v w)) fin p s) :
    ∀ n w, (∀ m < n, Free m w) → val (H w) fin p s = nest q put n (fun w => val (H w) fin p s) w := by
  intro n
  induction n with
  | zero => intro w _; rfl
  | succ n ih =>
    intro w hw
    rw [late n w (hw n (Nat.lt_succ_self n))]
    exact congrArg _ (funext fun v => ih _ fun m hm => hfree _ _ _ _ hm (hw m (Nat.lt_succ_of_lt hm)))

theorem avg_swap' {α β : Type} (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => F a b) = avg p' fun b => avg p fun a => F a b := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring
theorem avg_const' {α : Type} (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := avg_const p c

variable {q put} (comm : ∀ m m' v v' w, m ≠ m' → put m v (put m' v' w) = put m' v' (put m v w))
include comm
theorem nest_zero (n : ℕ) {F : W → ℝ≥0∞} (hF : ∀ m < n, ∀ v w, F (put m v w) = F w) : ∀ w, nest q put n F w = F w := by
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    simp only [nest, ih (fun m hm => hF m (Nat.lt_succ_of_lt hm)), hF n (Nat.lt_succ_self n), avg_const']
theorem nest_one (n j : ℕ) (hj : j < n) {F : W → ℝ≥0∞} (hF : ∀ m < n, m ≠ j → ∀ v w, F (put m v w) = F w) :
    ∀ w, nest q put n F w = avg q fun b => F (put j b w) := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    intro w
    by_cases e : j = n
    · subst e
      simp only [nest, nest_zero comm j fun m hm v w => hF m (Nat.lt_succ_of_lt hm) (Nat.ne_of_lt hm) v w]
    · have hj' : j < n := by omega
      simp only [nest, ih hj' fun m hm hmj => hF m (Nat.lt_succ_of_lt hm) hmj]
      simp only [fun v b => comm j n b v w e, hF n (Nat.lt_succ_self n) (Ne.symm e), avg_const']
theorem nest_pair (n i j : ℕ) (hij : i ≠ j) (hi : i < n) (hj : j < n) {F : W → ℝ≥0∞}
    (hF : ∀ m < n, m ≠ i → m ≠ j → ∀ v w, F (put m v w) = F w) :
    ∀ w, nest q put n F w = avg q fun a => avg q fun b => F (put i a (put j b w)) := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro w
    by_cases ei : i = n
    · subst ei
      have hj' : j < i := by omega
      simp only [nest, nest_one comm i j hj' fun m hm hmj => hF m (Nat.lt_succ_of_lt hm) (Nat.ne_of_lt hm) hmj]
      exact congrArg _ (funext fun a => congrArg _ (funext fun b => by rw [comm j i b a w (Ne.symm hij)]))
    by_cases ej : j = n
    · subst ej
      have hi' : i < j := by omega
      simp only [nest, nest_one comm j i hi' fun m hm hmi => hF m (Nat.lt_succ_of_lt hm) hmi (Nat.ne_of_lt hm)]
      exact avg_swap' q q _
    · have hi' : i < n := by omega
      have hj' : j < n := by omega
      simp only [nest, ih hi' hj' fun m hm hmi hmj => hF m (Nat.lt_succ_of_lt hm) hmi hmj]
      have e (v a b) : put i a (put j b (put n v w)) = put n v (put i a (put j b w)) := by
        rw [comm j n b v w ej, comm i n a v _ ei]
      simp only [e, hF n (Nat.lt_succ_self n) (Ne.symm ei) (Ne.symm ej), avg_const']
end MoulinMajority.AllKeys
