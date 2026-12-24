-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.CheckStack`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.CheckBase
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Check
open Classical Finset
open MoulinMajority.Check (Sums)

theorem sum_blocks {M : Type} [AddCommMonoid M] (a b : ℕ) (g : ℕ → M) :
    ∑ i ∈ range (a * b), g i = ∑ s ∈ range b, ∑ n ∈ range a, g (s * a + n) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    exact congrArg _ (sum_congr rfl fun n _ => by rw [Nat.mul_comm])
theorem sum_Ico_blocks {M : Type} [AddCommMonoid M] (a f L : ℕ) (g : ℕ → M) :
    ∑ i ∈ Ico (f * a) (L * a), g i = ∑ j ∈ Ico f L, ∑ n ∈ range a, g (j * a + n) := by
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, ← Nat.sub_mul, Nat.mul_comm (L - f), sum_blocks]
  exact sum_congr rfl fun j _ => sum_congr rfl fun n _ => congrArg g (by ring)

def longer (R : Fold) (k : ℕ) : Fold := ⟨R.len, R.size * (k + 1), R.first, R.at⟩
def stackV (R : Fold) (k : ℕ) (w : ℕ → Kp) (v : ℕ → ℕ → Kp) (v' : ℕ → Kp) (i : ℕ) : Kp :=
  let j := i / (R.size * (k + 1)); let m := i % (R.size * (k + 1))
  if m / R.size < k then w (m / R.size) * v (m / R.size) (j * R.size + m % R.size) else v' (j * R.size + m % R.size)
def stack (R : Fold) (k : ℕ) (σ : Kp) (x : ℕ → InnerProduct) (x' : InnerProduct) :
    InnerProduct :=
  ⟨stackV R k (fun s => σ ^ (s + 1)) (fun s => (x s).x) x'.x, stackV R k 1 (fun s => (x s).y) x'.y, x'.z⟩
theorem longer_ok (R : Fold) (k : ℕ) : (longer R k).Ok ↔ R.Ok := Iff.rfl

variable (R : Fold) (k : ℕ)
theorem stackV_at (w : ℕ → Kp) (v : ℕ → ℕ → Kp) (v' : ℕ → Kp) {s n : ℕ} (hs : s ≤ k) (hn : n < R.size) (j : ℕ) :
    stackV R k w v v' (j * (R.size * (k + 1)) + (s * R.size + n)) =
      if s < k then w s * v s (j * R.size + n) else v' (j * R.size + n) := by
  have hA : 0 < R.size * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
  have hm : s * R.size + n < R.size * (k + 1) := by nlinarith
  have e1 : (j * (R.size * (k + 1)) + (s * R.size + n)) / (R.size * (k + 1)) = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hm, zero_add]
  have e2 : (j * (R.size * (k + 1)) + (s * R.size + n)) % (R.size * (k + 1)) = s * R.size + n := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  have e3 : (s * R.size + n) / R.size = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < R.size), Nat.div_eq_of_lt hn, zero_add]
  have e4 : (s * R.size + n) % R.size = n := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  simp only [stackV, e1, e2, e3, e4]
theorem through_mul {ι : Type} (S : Finset ι) (x : ι → Moulin.Fp) (c : Kp) (g : ι → Kp) (r : Kp) :
    Check.through S x (fun j => c * g j) r = c * Check.through S x g r := by
  simp only [Check.through, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem ext_stack (w : ℕ → Kp) (v : ℕ → ℕ → Kp) (v' : ℕ → Kp) (r : Kp) {s n : ℕ} (hs : s ≤ k) (hn : n < R.size) :
    (longer R k).ext (stackV R k w v v') r (s * R.size + n) = if s < k then w s * R.ext (v s) r n else R.ext v' r n := by
  have e (u : ℕ → Kp) (m : ℕ) : (longer R k).ext u r m =
      Check.through (range R.len) R.at (fun j => u (j * (R.size * (k + 1)) + m)) r := rfl
  rw [e, Fold.ext]
  simp only [stackV_at R k w v v' hs hn]
  by_cases h : s < k
  · simp only [h, if_true]; exact through_mul _ _ _ _ _
  · simp only [h, if_false]; rfl
variable (σ : Kp) (x : ℕ → InnerProduct) (x' : InnerProduct)
theorem H_stack (r : Kp) : (longer R k).H (stack R k σ x x') r = ∑ s ∈ range k, σ ^ (s + 1) * R.H (x s) r + R.H x' r := by
  rw [Fold.H, show (longer R k).size = R.size * (k + 1) from rfl, sum_blocks, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun s hs => ?_
    rw [Fold.H, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hs' := mem_range.1 hs
    simp only [stack, ext_stack R k _ _ _ r hs'.le (mem_range.1 hn), if_pos hs', Pi.one_apply, one_mul]
    ring
  · rw [Fold.H]
    refine sum_congr rfl fun n hn => ?_
    simp only [stack, ext_stack R k _ _ _ r le_rfl (mem_range.1 hn), lt_irrefl, if_false]
theorem masked_stack (ρ : ℕ → Kp) (m : ℕ) :
    (longer R k).masked (stack R k σ x x') ρ m = ∑ s ∈ range k, σ ^ (s + 1) * R.masked (x s) 0 m + R.masked x' ρ m := by
  simp only [Fold.masked, show (longer R k).at = R.at from rfl, show (longer R k).first = R.first from rfl, H_stack,
    Pi.zero_apply, sub_zero]
  ring
theorem prod_stack {s n : ℕ} (hs : s ≤ k) (hn : n < R.size) (j : ℕ) :
    (stack R k σ x x').x (j * (R.size * (k + 1)) + (s * R.size + n)) *
      (stack R k σ x x').y (j * (R.size * (k + 1)) + (s * R.size + n)) =
      if s < k then σ ^ (s + 1) * ((x s).x (j * R.size + n) * (x s).y (j * R.size + n))
      else x'.x (j * R.size + n) * x'.y (j * R.size + n) := by
  simp only [stack, stackV_at R k _ _ _ hs hn]
  split_ifs
  · simp only [Pi.one_apply, one_mul]; ring
  · rfl
theorem gap_stack : (longer R k).gap (stack R k σ x x') = R.gap x' -
    ∑ s ∈ range k, σ ^ (s + 1) * ∑ i ∈ Ico (R.first * R.size) (R.len * R.size), (x s).x i * (x s).y i := by
  have e : ∑ i ∈ Ico (R.first * (R.size * (k + 1))) (R.len * (R.size * (k + 1))),
      (stack R k σ x x').x i * (stack R k σ x x').y i =
      ∑ s ∈ range k, σ ^ (s + 1) * ∑ i ∈ Ico (R.first * R.size) (R.len * R.size), (x s).x i * (x s).y i +
        ∑ i ∈ Ico (R.first * R.size) (R.len * R.size), x'.x i * x'.y i := by
    simp only [sum_Ico_blocks]
    calc _ = ∑ j ∈ Ico R.first R.len, (∑ s ∈ range k, σ ^ (s + 1) * ∑ n ∈ range R.size,
            (x s).x (j * R.size + n) * (x s).y (j * R.size + n) + ∑ n ∈ range R.size, x'.x (j * R.size + n) * x'.y (j * R.size + n)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_blocks, sum_range_succ]
          congr 1
          · refine sum_congr rfl fun s hs => ?_
            rw [mul_sum]
            exact sum_congr rfl fun n hn => by
              rw [prod_stack R k σ x x' (mem_range.1 hs).le (mem_range.1 hn), if_pos (mem_range.1 hs)]
          · exact sum_congr rfl fun n hn => by
              rw [prod_stack R k σ x x' le_rfl (mem_range.1 hn), if_neg (lt_irrefl k)]
      _ = _ := by
          rw [sum_add_distrib, sum_comm]
          congr 1
          exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm
  simp only [Fold.gap, InnerProduct.gap, show (longer R k).size = R.size * (k + 1) from rfl,
    show (longer R k).first = R.first from rfl, show (longer R k).len = R.len from rfl, e]
  show x'.z - _ = _
  ring
theorem folded_stack (ρ : ℕ → Kp) (τ : Sums) (r : Kp) :
    ((longer R k).folded (stack R k σ x x') ρ τ r).gap 0 (R.size * (k + 1)) = (R.folded x' ρ τ r).gap 0 R.size -
      ∑ s ∈ range k, σ ^ (s + 1) * ∑ n ∈ Ico 0 R.size, (R.folded (x s) 0 0 r).x n * (R.folded (x s) 0 0 r).y n := by
  have ez : ((longer R k).folded (stack R k σ x x') ρ τ r).z = (R.folded x' ρ τ r).z := rfl
  have e : ∑ i ∈ Ico 0 (R.size * (k + 1)),
      ((longer R k).folded (stack R k σ x x') ρ τ r).x i * ((longer R k).folded (stack R k σ x x') ρ τ r).y i =
      ∑ s ∈ range k, σ ^ (s + 1) * ∑ n ∈ Ico 0 R.size, (R.folded (x s) 0 0 r).x n * (R.folded (x s) 0 0 r).y n +
        ∑ n ∈ Ico 0 R.size, (R.folded x' ρ τ r).x n * (R.folded x' ρ τ r).y n := by
    rw [← range_eq_Ico, ← range_eq_Ico, sum_blocks, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hs' := mem_range.1 hs
      have hn' := mem_range.1 hn
      have hlt : s * R.size + n < (longer R k).size := by show _ < R.size * (k + 1); nlinarith
      simp only [Fold.folded, if_pos hlt, if_pos hn', stack, ext_stack R k _ _ _ r hs'.le hn', if_pos hs',
        Pi.one_apply, one_mul]
      ring
    · refine sum_congr rfl fun n hn => ?_
      have hn' := mem_range.1 hn
      have hlt : k * R.size + n < (longer R k).size := by show _ < R.size * (k + 1); nlinarith
      simp only [Fold.folded, if_pos hlt, if_pos hn', stack, ext_stack R k _ _ _ r le_rfl hn', lt_irrefl, if_false]
  rw [InnerProduct.gap, InnerProduct.gap, ez, e]
  ring
end MoulinMajority.Adaptive.Packed.Check
