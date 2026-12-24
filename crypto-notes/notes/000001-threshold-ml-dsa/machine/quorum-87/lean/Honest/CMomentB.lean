import Honest.CMomentA
/-! The moments of a wide integer, and the tail of a sum. -/
namespace Threshold.Moulin.Hon.Mo
open E2E Skel Skel.Dist Sig

def wt (i : Nat) : Nat := [1, 6, 41, 281, 1926, 13201, 90481, 620166, 4250681, 9437184].getD i 0
theorem wide_eq (G : Nat → Int) : wideOf G = sumTo 10 fun i => (wt i : Int) * G i := by
  unfold wideOf chainVal
  rw [sumTo_succ (n := 9)]
  have : ∀ i, i < 9 → chainA (i + 1) = (wt i : Int) := by decide +kernel
  rw [sumTo_congr (g := fun i => (wt i : Int) * G i) fun i hi => by rw [this i hi]]
  rfl
theorem sum_neg (f : Nat → Int) : ∀ n, (sumTo n fun i => -f i) = -sumTo n f
  | 0 => rfl
  | n + 1 => by rw [sumTo_succ, sumTo_succ, sum_neg f n]; omega
def up (q : Rat) : Rat := ((q * 2 ^ 40).ceil : Rat) / 2 ^ 40
def uB (x : Rat) (i : Nat) : Rat := 1 / (1 - ((wt i / 64 + 1 : Nat) : Rat) * x)
def bB (x : Rat) (i : Nat) : Rat := up (uB x i ^ 64)
def bb (x : Rat) (i : Nat) : Rat := up (1 / (1 + ((wt i / 64 : Nat) : Rat) * x) ^ 64)
def mu (x : Rat) (i : Nat) : Rat := up (mom (bB x i) (bb x i))
def Fine (x : Rat) (N : Nat) (y : Rat) : Prop := 0 ≤ x ∧ (∀ i, i < 10 → 0 < 1 - ((wt i / 64 + 1 : Nat) : Rat) * x ∧
    1 ≤ uB x i * (1 - ((wt i / 64 + 1 : Nat) : Rat) * x) ∧ uB x i ^ 64 ≤ bB x i ∧ 0 ≤ bb x i ∧
    1 ≤ bb x i * (1 + ((wt i / 64 : Nat) : Rat) * x) ^ 64 ∧ mom (bB x i) (bb x i) ≤ mu x i ∧ mom (bb x i) (bB x i) ≤ mu x i) ∧
  1 ≤ prodN (mu x) 10 ∧ 0 < (1 + ((1988690 : Nat) : Rat) * x) ^ 4096 ∧
  3926 * (2 * prodN (mu x) 10 ^ N) ≤ y * (1 + ((1988690 : Nat) : Rat) * x) ^ 4096
instance (x N y) : Decidable (Fine x N y) := by unfold Fine; infer_instance

theorem wide_mom {x y : Rat} {N : Nat} (h : Fine x N y) : wideL.E (fun w => (1 + x) ^ w) ≤ prodN (mu x) 10 ∧
    wideL.E (fun w => (1 + x) ^ (-w)) ≤ prodN (mu x) 10 := by
  obtain ⟨hx, hi, -⟩ := h
  have hρ := (one_le hx).2
  have g := fun i (l : i < 10) => by
    obtain ⟨a, b, c, d, e, -⟩ := hi i l
    exact gauss_mom (a := wt i) (B := bB x i) (β := bb x i) hρ
      (Rat.le_trans (pow_hi hx (c := wt i / 64 + 1) (m := 64) (by omega) a b) c)
      (Rat.le_trans e (Rat.mul_le_mul_of_nonneg_left (pow_lo hx (c := wt i / 64) (m := 64) (by omega)) d))
  unfold wideL
  rw [E_map, E_map]
  simp only [wide_eq, ← sum_neg]
  exact ⟨draws_mom _ _ hρ (fun i g => (wt i : Int) * g) _ 10 fun i l => Rat.le_trans (g i l).1 (hi i l).2.2.2.2.2.1,
    draws_mom _ _ hρ (fun i g => -((wt i : Int) * g)) _ 10 fun i l => Rat.le_trans (g i l).2 (hi i l).2.2.2.2.2.2⟩
theorem tail_of {x y : Rat} {N N0 T : Nat} (h : Fine x N0 y) (hN : N ≤ N0) (hT : 1988690 * 4096 ≤ T) :
    3926 * (draws wideL 0 N).Pr (fun w => decide (T < (sumTo N w).natAbs)) ≤ y := by
  obtain ⟨m1, m2⟩ := wide_mom h
  obtain ⟨hx, -, h1, hL, hy⟩ := h
  have hρ := (one_le hx).2
  have a1 := draws_mom wideL 0 hρ (fun _ w => w) _ N fun _ _ => m1
  have a2 := draws_mom wideL 0 hρ (fun _ w => -w) _ N fun _ _ => m2
  rw [prodN_const] at a1 a2
  have mono := pow_le_pow_right h1 hN
  have mk := E_mono (draws wideL 0 N) fun w => markov (one_le hx).1 (pow_lo hx hT) (sumTo N w)
  rw [E_mul_left, E_add] at mk
  simp only [sum_neg] at a2
  unfold Dist.Pr
  refine Rat.le_of_mul_le_mul_right (Rat.le_trans ?_ hy) hL
  generalize (1 + ((1988690 : Nat) : Rat) * x) ^ 4096 = L at *
  generalize prodN (mu x) 10 ^ N = u at *
  generalize prodN (mu x) 10 ^ N0 = v at *
  have a1' : (draws wideL 0 N).E (fun w => (1 + x) ^ sumTo N w) ≤ u := a1
  generalize (draws wideL 0 N).E (fun w => (1 + x) ^ sumTo N w) = s at *
  generalize (draws wideL 0 N).E (fun w => (1 + x) ^ (-sumTo N w)) = s' at *
  generalize Dist.E _ (fun w => ind _) = p at *
  grind
theorem fine25 : Fine (19130 / 2 ^ 40) 25 (1 / 2 ^ 80) := by decide +kernel
theorem fine64 : Fine (7472 / 2 ^ 40) 64 (1 / 2 ^ 25) := by decide +kernel
theorem fine128 : Fine (3736 / 2 ^ 40) 128 (1 / 2 ^ 6) := by decide +kernel
end Threshold.Moulin.Hon.Mo
