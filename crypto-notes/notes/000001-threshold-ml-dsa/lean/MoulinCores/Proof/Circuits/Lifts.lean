import MoulinCores.Proof.Circuits.Bits
import SeedEngine.Proof.Sharing
import Common.Tools.Prog

/-! # Lifted bits: true replies, and parities beside squares -/
noncomputable section
namespace MoulinCores.Circuits
open Common SeedEngine SeedEngine.Proof Finset Function Classical
open scoped ENNReal
variable {n m : ℕ}

theorem root_square (x : ZMod (2 ^ (n + 1))) : parity (root (square x)) = 0 ∧ square (root (square x)) = square x := by
  have h : ∃ r, parity r = 0 ∧ square r = square x := let ⟨r, a, b⟩ := exists_root _ (parity_square x) 0; ⟨r, b, a⟩
  rw [root, dif_pos h]; exact h.choose_spec
theorem lifted_true (x : ZMod (2 ^ (n + 1))) : lifted x (square x) = ((parity x).val : ℕ) := by
  rw [lifted, quotient_eq (root_square x).2, (root_square x).1, sub_zero]
theorem val_bit (b : Bit) : ((b.val : ℕ) : ZMod (2 ^ (n + 1))).val = b.val :=
  ZMod.val_cast_of_lt (lt_of_le_of_lt (val_le b) (Nat.one_lt_two_pow n.succ_ne_zero))
theorem weighed_bits (b : Fin m → Bit) : weighed (n := n) (fun i => ((b i).val : ℕ)) = (number b : ℕ) := by
  simp only [weighed, val_bit, number, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- The other root, if the bit is set. -/
def turn (b : Bit) (x : ZMod (2 ^ (n + 1))) : ZMod (2 ^ (n + 1)) := if b = 0 then x else -1 - x
theorem turn_turn (b : Bit) (x : ZMod (2 ^ (n + 1))) : turn b (turn b x) = x := by unfold turn; split_ifs <;> ring
theorem square_turn (b : Bit) (x : ZMod (2 ^ (n + 1))) : square (turn b x) = square x := by unfold turn square; split_ifs <;> ring
theorem parity_turn (b : Bit) (x : ZMod (2 ^ (n + 1))) : parity (turn b x) = parity x + b := by
  unfold turn; split_ifs with h
  · rw [h, add_zero]
  · rw [parity_eq, map_sub, map_neg, map_one, ← parity_eq, (bit_cases b).resolve_left h]
    generalize parity x = c; revert c; decide

/-- A map that keeps `sq` and moves `par` by each `b` makes `par` uniform beside `sq`. -/
theorem mean_split {X S B : Type} [Fintype X] [Nonempty X] [Fintype B] [AddCommGroup B] (sq : X → S) (par : X → B) (t : B → X → X)
    (tt : ∀ b x, t b (t b x) = x) (hs : ∀ b x, sq (t b x) = sq x) (hp : ∀ b x, par (t b x) = par x + b) (F : X → B → ℝ≥0∞)
    (G : S → B → ℝ≥0∞) (hF : ∀ x b, F x b = G (sq x) b) :
    mean (unif X) (fun x => F x (par x)) = mean (unif X) fun x => mean (unif B) (F x) := by
  simp only [hF]
  calc _ = mean (unif B) fun b => mean (unif X) fun x => G (sq x) (par x + b) := by
        rw [← mean_const (unif B) (mean (unif X) fun x => G (sq x) (par x))]
        refine mean_congr _ fun b _ => ?_
        refine (mean_unif_equiv (Function.Involutive.toPerm (t b) (tt b)) _).symm.trans (mean_congr _ fun x _ => ?_)
        show G (sq (t b x)) (par (t b x)) = _
        rw [hs, hp]
    _ = _ := by
        rw [mean_comm]
        exact mean_congr _ fun x _ => (mean_unif_equiv (Equiv.addLeft (par x)) (G (sq x))).trans (by congr; funext b; exact (hF x b).symm)
theorem mean_one (G : ZMod (2 ^ (n + 1)) → Bit → ℝ≥0∞) :
    mean (unif _) (fun x => G (square x) (parity x)) = mean (unif (ZMod (2 ^ (n + 1)))) fun x => mean (unif Bit) (G (square x)) :=
  mean_split square parity turn turn_turn square_turn parity_turn (fun x => G (square x)) G fun _ _ => rfl
theorem mean_roots (G : Roots n m → (Fin m → Bit) → ℝ≥0∞) :
    mean (unif (Roots n m)) (fun x => G (fun i => square (x i)) fun i => parity (x i)) =
      mean (unif (Roots n m)) fun x => mean (unif (Fin m → Bit)) (G fun i => square (x i)) :=
  mean_split (fun (x : Roots n m) i => square (x i)) (fun x i => parity (x i)) (fun b x i => turn (b i) (x i))
    (fun _ _ => funext fun _ => turn_turn ..) (fun _ _ => funext fun _ => square_turn ..) (fun _ _ => funext fun _ => parity_turn ..)
    (fun x => G fun i => square (x i)) G fun _ _ => rfl

/-- Pairs that are independent at each place are independent as vectors. -/
theorem mean_each_pair {α β γ : Type} {μ : PMF α} {a : PMF β} {b : PMF γ} {f : α → β} {g : α → γ}
    (h : ∀ G : β → γ → ℝ≥0∞, mean μ (fun ω => G (f ω) (g ω)) = mean a fun x => mean b (G x)) :
    ∀ (n : ℕ) (G : (Fin n → β) → (Fin n → γ) → ℝ≥0∞), mean (each n fun _ => μ) (fun ω => G (fun i => f (ω i)) fun i => g (ω i)) =
      mean (each n fun _ => a) fun x => mean (each n fun _ => b) (G x)
  | 0, G => by simp only [each_zero, mean_pure']; congr <;> exact Subsingleton.elim ..
  | n + 1, G => by
    have c {δ : Type} (φ : α → δ) (x : α) (v : Fin n → α) : (fun i => φ (Fin.cons (α := fun _ => α) x v i)) =
        Fin.cons (φ x) fun i => φ (v i) := funext fun i => by cases i using Fin.cases <;> rfl
    simp only [each_succ, mean_bind', mean_pure', c]
    calc _ = mean μ fun x => mean (each n fun _ => a) fun u => mean (each n fun _ => b) fun w =>
          G (Fin.cons (f x) u) (Fin.cons (g x) w) :=
          mean_congr _ fun x _ => mean_each_pair h n fun u w => G (Fin.cons (f x) u) (Fin.cons (g x) w)
      _ = _ := by
          rw [h fun x y => mean (each n fun _ => a) fun u => mean (each n fun _ => b) fun w => G (Fin.cons x u) (Fin.cons y w)]
          exact mean_congr _ fun x _ => mean_comm ..
/-- A map at each place, each with its own distribution. -/
theorem mean_each_map {α β : Type} : ∀ (n : ℕ) (μ : Fin n → PMF α) (a : Fin n → PMF β) (f : Fin n → α → β)
    (_ : ∀ i g, mean (μ i) (fun ω => g (f i ω)) = mean (a i) g) (G : (Fin n → β) → ℝ≥0∞),
    mean (each n μ) (fun ω => G fun i => f i (ω i)) = mean (each n a) G
  | 0, _, _, _, _, G => by simp only [each_zero, mean_pure']; congr; exact Subsingleton.elim ..
  | n + 1, μ, a, f, h, G => by
    have c (x : α) (v : Fin n → α) : (fun i => f i (Fin.cons (α := fun _ => α) x v i)) =
        Fin.cons (f 0 x) fun i => f i.succ (v i) := funext fun i => by cases i using Fin.cases <;> rfl
    simp only [each_succ, mean_bind', mean_pure', c]
    rw [← h 0]
    exact mean_congr _ fun x _ => mean_each_map n _ _ _ (fun i => h i.succ) fun u => G (Fin.cons (f 0 x) u)

end MoulinCores.Circuits
