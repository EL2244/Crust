import Ml87.Glaze.JointTest.Proof.Share.Plan
-- A copy of `JointTest.Proof.Share.Powers`, cut to what is used here, with no constant changed. It reads a changed constant through its imports.
/-! # Powers of a mean over the roots, by the roots that agree -/
noncomputable section
namespace JointTest.Share
open Finset Classical Glaze
namespace Powers
variable (g : Fin 256 → ℝ)

/-- The set without a root and its conjugate. -/
def less (S : Finset (Fin 256)) (k : Fin 256) : Finset (Fin 256) := (S.erase k).erase k.rev
theorem mem_less {S : Finset (Fin 256)} {k x} : x ∈ less S k ↔ x ∈ S ∧ x ≠ k ∧ x ≠ k.rev := by simp only [less, mem_erase]; tauto
theorem ne_rev {x y : Fin 256} : x ≠ y.rev ↔ y ≠ x.rev := by rw [ne_eq, ne_eq, ← Fin.rev_eq_iff, eq_comm]
def Closed (S : Finset (Fin 256)) : Prop := ∀ k ∈ S, k.rev ∈ S
theorem Closed.less {S} (h : Closed S) (k) : Closed (less S k) := fun x hx => by
  obtain ⟨a, b, c⟩ := mem_less.1 hx
  exact mem_less.2 ⟨h x a, (ne_rev.1 c).symm, fun e => b (Fin.rev_injective e)⟩
def power (S : Finset (Fin 256)) (a : ℕ) : ℝ := ∑ k ∈ S, g k ^ a
/-- The sum of a product of powers over roots that differ up to conjugation. -/
def apart : List ℕ → Finset (Fin 256) → ℝ
  | [], _ => 1
  | a :: μ, S => ∑ k ∈ S, g k ^ a * apart μ (less S k)
/-- The lists in which one entry is larger by `a`. -/
def bumps (a : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | b :: μ => ((a + b) :: μ) :: (bumps a μ).map (b :: ·)
theorem swap (a b μ S) : apart g (a :: b :: μ) S = apart g (b :: a :: μ) S := by
  simp only [apart, mul_sum]
  rw [sum_comm' (t' := S) (s' := less S)]
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_left_comm, show less (less S y) x = less (less S x) y from Finset.ext fun z => by simp only [mem_less]; tauto]
  · intro x y
    simp only [mem_less, ne_rev (x := x), ne_comm (a := x)]
    tauto
variable {g} (hg : ∀ j, g j.rev = g j)
include hg
theorem power_less {S} (h : Closed S) {k} (hk : k ∈ S) (a) : power g (less S k) a = power g S a - 2 * g k ^ a := by
  have ne : k.rev ≠ k := fun e => by have := congrArg Fin.val e; rw [Fin.val_rev] at this; omega
  rw [power, power, less, ← add_sum_erase _ _ hk, ← add_sum_erase _ _ (mem_erase.2 ⟨ne, h k hk⟩), hg]
  ring
theorem apart_cons (μ) (a) {S} (h : Closed S) :
    apart g (a :: μ) S = power g S a * apart g μ S - 2 * ((bumps a μ).map (apart g · S)).sum := by
  induction μ generalizing S with
  | nil => simp [apart, power, bumps]
  | cons b μ ih =>
    have e (L : List (List ℕ)) : ((L.map (b :: ·)).map (apart g · S)).sum = ∑ k ∈ S, g k ^ b * (L.map (apart g · (less S k))).sum := by
      induction L with
      | nil => simp
      | cons ν L ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, sum_add_distrib, apart]
    rw [swap, apart, bumps, List.map_cons, List.sum_cons, e, apart, apart, mul_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [ih (h.less k), power_less hg h hk]
    ring
omit hg
theorem sum_tuples (n : ℕ) (μ : Fin n → ℕ) (S : Finset (Fin 256)) :
    ∑ l : Fin n → Fin 256 with (∀ i, l i ∈ S) ∧ ∀ i j, i ≠ j → l i ≠ l j ∧ l i ≠ (l j).rev, ∏ i, g (l i) ^ μ i = apart g (List.ofFn μ) S := by
  induction n generalizing S with
  | zero => simp [apart]
  | succ n ih =>
    rw [List.ofFn_succ, apart, sum_filter, ← (Fin.consEquiv fun _ => Fin 256).sum_comp, Fintype.sum_prod_type,
      ← sum_subset (subset_univ S) fun k _ hk => sum_eq_zero fun l _ => if_neg fun h => hk (h.1 0)]
    refine sum_congr rfl fun k hk => ?_
    rw [← ih, sum_filter, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_ite, mul_zero]
    refine if_congr ?_ (Fin.prod_univ_succ _) rfl
    simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_less, hk, true_and, ne_eq, not_true, false_imp_iff,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, not_false_iff, true_imp_iff, Fin.succ_inj, forall_and]
    exact ⟨fun h => ⟨⟨h.1, h.2.1.1, h.2.2.1⟩, h.2.1.2.2, h.2.2.2.2⟩,
      fun h => ⟨h.1.1, ⟨h.1.2.1, fun j => Ne.symm (h.1.2.1 j), h.2.1⟩, h.1.2.2, fun j => ne_rev.1 (h.1.2.2 j), h.2.2⟩⟩
theorem sum_five (μ : Fin 5 → ℕ) : ∑ l ∈ tuples, ∏ i, g (l i) ^ μ i = apart g [μ 0, μ 1, μ 2, μ 3, μ 4] univ := by
  rw [← show List.ofFn μ = [μ 0, μ 1, μ 2, μ 3, μ 4] by simp [List.ofFn_succ], ← sum_tuples, tuples]
  simp only [mem_univ, implies_true, true_and]
theorem zero : power g univ 0 = 256 := by simp [power]
theorem card_tuples : (#tuples : ℝ) = 256 * 254 * 252 * 250 * 248 := by
  have := sum_five (g := fun _ => 1) 0
  simp only [Pi.zero_apply, apart_cons (g := fun _ => 1) (fun _ => rfl) _ _ fun _ _ => mem_univ _, bumps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, zero, show ∀ S, apart (fun _ => 1) [] S = 1 from fun _ => rfl, pow_zero, prod_const_one, sum_const, nsmul_eq_mul, mul_one] at this
  rw [this]; norm_num
end Powers
open Powers

theorem powers : Powers := by
  intro g hg m lo hi
  have e : avg g = power g univ 1 / 256 := by simp [avg, power]
  rw [e, card_tuples]
  interval_cases m <;> simp only [kinds, List.filter_cons, List.filter_nil, decide_true, Nat.reduceEqDiff, decide_false, if_true, Bool.false_eq_true,
      if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum_five, Matrix.cons_val] <;>
    simp only [apart_cons hg _ _ fun _ _ => mem_univ _, bumps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, add_zero, zero,
      show ∀ S, apart g [] S = 1 from fun _ => rfl] <;> push_cast <;> ring

end JointTest.Share
