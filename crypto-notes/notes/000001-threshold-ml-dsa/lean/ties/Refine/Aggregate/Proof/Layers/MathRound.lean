import Aggregate.Outer.Proof.Keccak.Steps

open Finset Aggregate.Iop Aggregate.Iop.Keccak

namespace Refine.Aggregate.Math.Layers

variable {E : Type} [Field E]

def eqLoop (claim e x : E) (h : ℕ → E) : ℕ → E × E
  | 0 => (claim, 1)
  | i + 1 =>
    ((eqLoop claim e x h i).1 + e * h i + (eqLoop claim e x h i).2 * x * h i,
      (eqLoop claim e x h i).2 * x)

theorem eqLoop_eq (claim e x : E) (h : ℕ → E) (i : ℕ) :
    eqLoop claim e x h i =
      (claim + e * ∑ k ∈ range i, h k + ∑ k ∈ range i, x ^ (k + 1) * h k, x ^ i) := by
  induction i with
  | zero => simp [eqLoop]
  | succ i ih =>
    simp only [eqLoop, ih, sum_range_succ]
    exact Prod.ext (by simp only; ring) (by simp only; ring)

theorem eqLoop_round (n : ℕ) (claim e x : E) (h : ℕ → E) (H : Fin n → E)
    (hH : ∀ i : Fin n, h i = H i) :
    (eqLoop claim e x h n).1 = claim + e * ∑ i, H i + ∑ i : Fin n, x ^ (i.1 + 1) * H i := by
  rw [eqLoop_eq, ← Fin.sum_univ_eq_sum_range (fun k => h k),
    ← Fin.sum_univ_eq_sum_range (fun k => x ^ (k + 1) * h k)]
  simp only [hH]

def closeLoop (claim η : E) (w b : ℕ → E) : ℕ → E × E
  | 0 => (claim, 1)
  | x + 1 =>
    ((closeLoop claim η w b x).1 + w x * (b x + b ((x + 2) % 5) + b ((x + 1) % 5) * b ((x + 2) % 5)) +
        (closeLoop claim η w b x).2 * η * b x,
      (closeLoop claim η w b x).2 * η)

theorem closeLoop_close (claim η : E) (w b : ℕ → E) (W B : Fin 5 → E)
    (hW : ∀ x : Fin 5, w x = W x) (hB : ∀ x : Fin 5, b x = B x) :
    (closeLoop claim η w b 5).1 =
      claim + ∑ x, W x * (B x + B (x + 2) + B (x + 1) * B (x + 2)) +
        ∑ x : Fin 5, η ^ (x.1 + 1) * B x := by
  have w0 : w 0 = W 0 := hW 0
  have w1 : w 1 = W 1 := hW 1
  have w2 : w 2 = W 2 := hW 2
  have w3 : w 3 = W 3 := hW 3
  have w4 : w 4 = W 4 := hW 4
  have b0 : b 0 = B 0 := hB 0
  have b1 : b 1 = B 1 := hB 1
  have b2 : b 2 = B 2 := hB 2
  have b3 : b 3 = B 3 := hB 3
  have b4 : b 4 = B 4 := hB 4
  have e : ∀ g : Fin 5 → Fin 5 → Fin 5 → E, ∑ x : Fin 5, g x (x + 1) (x + 2) =
      g 0 1 2 + g 1 2 3 + g 2 3 4 + g 3 4 0 + g 4 0 1 := fun g => Fin.sum_univ_five _
  rw [e fun x x1 x2 => W x * (B x + B x2 + B x1 * B x2), Fin.sum_univ_five]
  simp only [closeLoop, Nat.reduceAdd, Nat.reduceMod, w0, w1, w2, w3, w4, b0, b1, b2, b3, b4]
  have v : ((0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2) ∧
      (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := by decide
  rw [v.1.1, v.1.2.1, v.1.2.2, v.2.1, v.2.2]
  ring

def powLoop (a : E) : ℕ → E
  | 0 => 1
  | n + 1 => powLoop a n * a

theorem powLoop_eq (a : E) (n : ℕ) : powLoop a n = a ^ n := by
  induction n with
  | zero => simp [powLoop]
  | succ n ih => rw [powLoop, ih, pow_succ]

def gamTab (η : E) (e : ℕ → E) (l : ℕ) : E := powLoop η (l % 5 + 1) * e (l / 5)

def piR (l : ℕ) : ℕ := l / 5 + 5 * ((2 * (l % 5) + 3 * (l / 5)) % 5)

theorem piR_lt (l : ℕ) (hl : l < 25) : piR l < 25 := by unfold piR; omega

def rhoR (l : ℕ) : ℕ :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56,
    14].getD l 0

theorem rhoR_lane : ∀ x y : Fin 5, rhoR (lane x y) % 64 = (RHO x y).1 := by decide

theorem rhoR_lane_succ : ∀ x y : Fin 5, (rhoR (lane x y) + 1) % 64 = (RHO x y + 1 : Fin 64).1 := by
  decide

theorem piR_lane : ∀ x y : Fin 5,
    piR (lane x y) % 5 = y.1 ∧ piR (lane x y) / 5 = (2 * x + 3 * y : Fin 5).1 := by decide

theorem gamTab_pi (f : Form E) (e : ℕ → E) (he : ∀ y < 5, e y = pl f.r y) (x y : Fin 5) :
    gamTab f.η e (piR (lane x y)) = gamPi f x y := by
  rw [gamTab, (piR_lane x y).1, (piR_lane x y).2, powLoop_eq, he _ (Fin.isLt _), gamPi]

theorem sum_lanes (g : ℕ → E) : ∑ l ∈ range 25, g l = ∑ x : Fin 5, ∑ y : Fin 5, g (lane x y) := by
  simp only [sum_range_succ, range_zero, sum_empty, Fin.sum_univ_five, lane]
  have v : ((0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2) ∧
      (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := by decide
  simp only [v.1.1, v.1.2.1, v.1.2.2, v.2.1, v.2.2, Nat.reduceMul, Nat.reduceAdd]
  ring

end Refine.Aggregate.Math.Layers
