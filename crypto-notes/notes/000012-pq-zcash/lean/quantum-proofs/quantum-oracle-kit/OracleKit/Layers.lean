import OracleKit.Runs
import OracleKit.Swap
/-! The estimate of 1 − M for one run. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]

/-- Minkowski's inequality. -/
theorem mink {ι E : Type} [Fintype E] (I : Finset ι) {s : E → ℝ} {x : ι → E → ℝ} (x0 : ∀ i ∈ I, ∀ e, 0 ≤ x i e)
    (h : ∀ e, √(s e) ≤ ∑ i ∈ I, √(x i e)) : √(∑ e, s e) ≤ ∑ i ∈ I, √(∑ e, x i e) := by
  have nv : ∀ y : E → ℝ, nm (fun e => ((y e : ℝ) : ℂ)) = √(∑ e, y e ^ 2) := fun y => by
    rw [← Real.sqrt_sq (nm_nonneg _), nm_sq]; simp
  have k := nm_sum I fun γ e => ((√(x γ e) : ℝ) : ℂ)
  have e1 : (∑ γ ∈ I, fun e => ((√(x γ e) : ℝ) : ℂ)) = fun e => ((∑ γ ∈ I, √(x γ e) : ℝ) : ℂ) := by
    funext e; simp [Finset.sum_apply]
  simp only [e1, nv] at k
  refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun e _ => (Real.sqrt_le_iff.1 (h e)).2))
    (k.trans (sum_le_sum fun γ m => le_of_eq ?_))
  simp only [Real.sq_sqrt (x0 γ m _)]

/-- The part of f on which H satisfies h. -/
def sel (h : (X → Y) → Prop) (f : Fam X Y W) : Fam X Y W := fun H H' => if h H then f H H' else 0
omit [Fintype X] [Fintype Y] [Fintype W] in
theorem sel_add (h) (u v : Fam X Y W) : sel h (u + v) = sel h u + sel h v := by
  funext H H'; simp only [sel, Pi.add_apply]; split_ifs <;> simp
omit [Fintype X] [Fintype Y] [Fintype W] in
theorem sel_sel (h h') (u : Fam X Y W) : sel h (sel h' u) = sel (fun H => h' H ∧ h H) u := by
  funext H H'; by_cases a : h H <;> by_cases b : h' H <;> simp [sel, a, b]
theorem rip_sel (h) (u v : Fam X Y W) : rip (sel h u) v = rip (sel h u) (sel h v) :=
  expect_congr rfl fun H _ => expect_congr rfl fun H' _ => sum_congr rfl fun w _ => by
    by_cases a : h H <;> simp [sel, a, rdot]
theorem rip_split (a : X) (u v : Fam X Y W) : ∑ y, rip (sel (· a = y) u) (sel (· a = y) v) = rip u v := by
  simp only [rip, ← expect_sum_comm]
  refine expect_congr rfl fun H _ => expect_congr rfl fun H' _ => ?_
  rw [Fintype.sum_eq_single (H a) fun y ne => by simp [sel, ne.symm, rdot]]
  simp [sel]
theorem nn_split (a : X) (u : Fam X Y W) : ∑ y, nn (sel (· a = y) u) = nn u := by
  simp only [nn, ← expect_sum_comm]
  refine expect_congr rfl fun H _ => expect_congr rfl fun H' _ => ?_
  rw [Fintype.sum_eq_single (H a) fun y ne => by simp [sel, ne.symm, nm_zero]]
  simp [sel]
omit [Fintype W] in
theorem avg_sel {Z : Finset X} {h} (k : ∀ G H, h (merge Z G H) ↔ h H) (u : Fam X Y W) : avg Z (sel h u) = sel h (avg Z u) := by
  funext H H' w
  by_cases a : h H <;> simp [avg, sel, k, a]
omit [Fintype W] in
theorem avg_add (Z : Finset X) (u v : Fam X Y W) : avg Z (u + v) = avg Z u + avg Z v := by
  funext H H' w; simp [avg, sum_add_distrib, add_div]

variable [Nonempty Y]
theorem rip_le (u v : Fam X Y W) : rip u v ≤ √(nn u) * √(nn v) := by
  rw [rip_avec, sqrt_nn, sqrt_nn]
  refine le_trans (le_of_eq ?_) ((Complex.re_le_norm _).trans (dot_le (avec u) (avec v)))
  simp [rdot, dotProduct, Complex.re_sum]
theorem nn_tri (u v : Fam X Y W) : √(nn (u + v)) ≤ √(nn u) + √(nn v) := by
  simp only [sqrt_nn, avec_add]; exact nm_add _ _
theorem nn_rest (Z : Finset X) (u : Fam X Y W) :
    nn (u - avg Z u) = ∑ b, if ∃ x ∈ Z, b.2.2 x ≠ none then ‖avec u b‖ ^ 2 else 0 := by
  simp only [nn_avec, nm_sq, avec_sub, Pi.sub_apply, avec_avg]
  exact sum_congr rfl fun b _ => by split_ifs <;> simp
theorem nn_sel {V : Finset X} {h} (k : ∀ G H, h (merge V G H) ↔ h G) {u : Fam X Y W} (hu : ∀ G H, u (merge V G H) = u H) :
    nn (sel h u) = (𝔼 G, if h G then 1 else 0) * nn u := by
  rw [nn, ← expect_merge V, nn, mul_expect]
  refine expect_congr rfl fun H _ => ?_
  rw [expect_mul]
  exact expect_congr rfl fun G _ => by by_cases a : h G <;> simp [sel, k, a, hu, nm_zero]

namespace Lay
instance fintype : (t : Lay X Y) → Fintype t.Path
  | done => inferInstanceAs (Fintype Unit)
  | shut _ k => k.fintype
  | call _ k => @Sigma.instFintype _ _ (fun y => (k y).fintype) _
/-- G gives these answers. -/
def Ans (G : X → Y) : (t : Lay X Y) → t.Path → Prop
  | done, _ => True
  | shut _ k, π => k.Ans G π
  | call a k, π => G a = π.1 ∧ (k π.1).Ans G π.2
/-- The term for layer j in ⟨u, (1 − M) v⟩. -/
def term : Lay X Y → ℕ → Fam X Y W → Fam X Y W → ℝ
  | done, _, _, _ => 0
  | shut Z _, 0, u, v => rip (u - avg Z u) (v - avg Z v)
  | shut Z k, j + 1, u, v => k.term j u (avg Z v)
  | call a k, j, u, v => ∑ y, (k y).term j (sel (· a = y) u) (sel (· a = y) v)
/-- m_j², and with fresh = true n_j². -/
def sq (fresh : Bool) : Lay X Y → ℕ → Fam X Y W → ℝ
  | done, _, _ => 0
  | shut Z _, 0, u => nn (u - avg Z u)
  | shut Z k, j + 1, u => k.sq fresh j (if fresh then avg Z u else u)
  | call a k, j, u => ∑ y, (k y).sq fresh j (sel (· a = y) u)

omit [Nonempty Y] in
theorem sum_call {a : X} {k : Y → Lay X Y} (f : (call a k).Path → ℝ) : ∑ π, f π = ∑ y, ∑ π, f ⟨y, π⟩ :=
  Fintype.sum_sigma (α := fun y => (k y).Path) f
omit [Nonempty Y] in
theorem ans_one (G : X → Y) (r : ℝ) : ∀ t : Lay X Y, ∑ π, (if t.Ans G π then r else 0) = r
  | done => (Fintype.sum_unique (ι := Unit) _).trans (if_pos trivial)
  | shut _ k => k.ans_one G r
  | call a k => by
    rw [sum_call, Fintype.sum_eq_single (G a) fun y ne => by simp [Ans, ne.symm]]
    simpa [Ans] using (k (G a)).ans_one G r
omit [Nonempty Y] [Fintype X] [Fintype Y] in
theorem Ok.disjoint : ∀ {t : Lay X Y} {l U Z}, t.Ok l U Z → ∀ π, Disjoint (t.closed π) U
  | done, _, _, _, _, _ => disjoint_empty_left _
  | shut _ _, _, _, _, h, π => disjoint_union_left.2 ⟨h.2.1, (h.2.2.disjoint π).mono_right subset_union_left⟩
  | call _ _, _, _, _, h, π => (h.2 π.1).disjoint π.2
omit [Nonempty Y] [Fintype X] [Fintype Y] in
theorem Ok.reads {G G' : X → Y} : ∀ {t : Lay X Y} {l U Z}, t.Ok l U Z → ∀ π, (∀ x ∈ Z ∪ t.closed π, G x = G' x) →
    (t.Ans G π ↔ t.Ans G' π)
  | done, _, _, _, _, _, _ => Iff.rfl
  | shut _ _, _, _, _, h, π, k => h.2.2.reads π fun x m => k x (mem_union_right _ m)
  | call a _, _, _, _, h, π, k => and_congr (by rw [k a (mem_union_left _ h.1)]) ((h.2 π.1).reads π.2 k)
omit [Nonempty Y] in
theorem sq_nonneg' (b : Bool) : ∀ (t : Lay X Y) j (u : Fam X Y W), 0 ≤ t.sq b j u
  | done, _, _ => le_rfl
  | shut _ _, 0, _ => nn_nonneg _
  | shut _ k, j + 1, _ => k.sq_nonneg' b j _
  | call _ k, j, _ => sum_nonneg fun y _ => (k y).sq_nonneg' b j _

/-- The telescoping sum. -/
theorem Ok.telescope : ∀ {t : Lay X Y} {l U Z}, t.Ok l U Z → Z ⊆ U → ∀ u v : Fam X Y W,
    rip u v - ∑ π, rip (sel (t.Ans · π) u) (avg (t.closed π) v) = ∑ j ∈ range l, t.term j u v
  | done, _, _, _, _, _, u, v => by
    rw [show (∑ π : (done : Lay X Y).Path, rip (sel (done.Ans · π) u) (avg (done.closed π) v)) = _ from
      Fintype.sum_unique (ι := Unit) _]
    simp [term, closed, Ans, rip_avec, avec_avg, show sel (fun _ => True) u = u from funext₂ fun _ _ => if_pos trivial]
  | shut Z k, l, U, _, h, _, u, v => by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
    have ih := h.2.2.telescope subset_union_right u (avg Z v)
    rw [sum_range_succ', Nat.succ_sub_one] at *
    simp only [term, ← ih]
    have a : ∀ π, rip (sel (k.Ans · π) u) (avg (Z ∪ k.closed π) v) = rip (sel (k.Ans · π) u) (avg (k.closed π) (avg Z v)) :=
      fun π => by
      simp only [rip_avec, avec_avg]
      refine sum_congr rfl fun b _ => ?_
      by_cases a : ∃ x ∈ Z, b.2.2 x ≠ none <;> by_cases a' : ∃ x ∈ k.closed π, b.2.2 x ≠ none <;>
        simp only [mem_union, or_and_right, exists_or, a, a', if_true, if_false, or_self, or_true, true_or]
    have b : rip u v = rip u (avg Z v) + rip (u - avg Z u) (v - avg Z v) := by
      simp only [rip_avec, avec_sub, Pi.sub_apply, avec_avg, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by split_ifs <;> simp [rdot]
    rw [b, show (∑ π : (shut Z k).Path, rip (sel ((shut Z k).Ans · π) u) (avg ((shut Z k).closed π) v)) = _ from
      sum_congr rfl fun π _ => a π]
    exact (add_sub_right_comm _ _ _)
  | call a k, l, U, Z, h, s, u, v => by
    simp only [term]
    rw [sum_comm, ← rip_split a, sum_call, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← (h.2 y).telescope s]
    congr 1
    refine sum_congr rfl fun π _ => ?_
    have n : a ∉ (k y).closed π := disjoint_right.1 ((h.2 y).disjoint π) (s h.1)
    rw [avg_sel fun G H => by rw [merge, if_neg n], sel_sel]
    refine (rip_sel _ _ _).trans (Eq.trans ?_ (rip_sel _ _ _).symm)
    simp only [sel_sel, Ans, closed, ← and_assoc, and_self]
theorem term_le : ∀ (t : Lay X Y) j (u v : Fam X Y W), t.term j u v ≤ √(t.sq false j u) * √(t.sq true j v)
  | done, _, _, _ => by simp [term, sq]
  | shut _ _, 0, _, _ => rip_le _ _
  | shut _ k, j + 1, _, _ => k.term_le j _ _
  | call _ k, j, _, _ => (sum_le_sum fun y _ => (k y).term_le j _ _).trans
    (Real.sum_sqrt_mul_sqrt_le _ (fun _ => sq_nonneg' ..) fun _ => sq_nonneg' ..)
theorem sq_le : ∀ (t : Lay X Y) j (u : Fam X Y W), t.sq false j u ≤ nn u
  | done, _, _ => nn_nonneg _
  | shut Z _, 0, u => by
    rw [sq, nn_rest, nn_avec, nm_sq]; exact sum_le_sum fun b _ => by split_ifs <;> simp
  | shut _ k, j + 1, _ => k.sq_le j _
  | call a k, j, u => (sum_le_sum fun y _ => (k y).sq_le j _).trans_eq (nn_split a u)
theorem sq_tri : ∀ (t : Lay X Y) j (u v : Fam X Y W), √(t.sq false j (u + v)) ≤ √(t.sq false j u) + √(t.sq false j v)
  | done, _, _, _ => by simp [sq]
  | shut Z _, 0, u, v => by rw [sq, avg_add, add_sub_add_comm]; exact nn_tri _ _
  | shut _ k, j + 1, _, _ => k.sq_tri j _ _
  | call a k, j, u, v => by
    have := mink (univ : Finset Bool) (s := fun y => (k y).sq false j (sel (· a = y) (u + v)))
      (x := fun b y => (k y).sq false j (sel (· a = y) (if b then u else v))) (fun _ _ _ => sq_nonneg' ..) fun y => by
        rw [sel_add, Fintype.sum_bool]; exact (k y).sq_tri j _ _
    rwa [Fintype.sum_bool] at this
/-- m_j ≤ n_0 + … + n_j. -/
theorem sq_fresh : ∀ (t : Lay X Y) j (u : Fam X Y W), √(t.sq false j u) ≤ ∑ i ∈ range (j + 1), √(t.sq true i u)
  | done, _, _ => by simp [sq]
  | shut _ _, 0, _ => by simp [sq]
  | shut Z k, j + 1, u => by
    have a := k.sq_tri j (avg Z u) (u - avg Z u)
    rw [add_sub_cancel] at a
    rw [sum_range_succ']
    exact a.trans (add_le_add (k.sq_fresh j _) (Real.sqrt_le_sqrt (k.sq_le j _)))
  | call _ k, j, _ => mink _ (fun _ _ _ => sq_nonneg' ..) fun y => (k y).sq_fresh j _
/-- Untouched cells give fresh answers. -/
theorem Ok.fresh : ∀ {t : Lay X Y} {l U Z}, t.Ok l U Z → ∀ {V : Finset X}, Z ⊆ V → V ⊆ U → ∀ j {h : (X → Y) → Prop},
    (∀ G G', (∀ x ∈ V, G x = G' x) → (h G ↔ h G')) → ∀ {u : Fam X Y W}, (∀ G H, u (merge V G H) = u H) →
    t.sq true j (sel h u) ≤ ∑ b, (𝔼 G, if h G ∧ ∃ x ∈ t.nth G j, b.2.2 x ≠ none then 1 else 0) * ‖avec u b‖ ^ 2
  | done, _, _, _, _, _, _, _, _, _, _, _, _ =>
    sum_nonneg fun _ _ => mul_nonneg (expect_nonneg fun _ _ => by positivity) (sq_nonneg _)
  | shut Z k, _, U, _, ok, V, _, s, j, h, r, u, hu => by
    have dj : ∀ x ∈ V, x ∉ Z := fun x m => disjoint_right.1 ok.2.1 (s m)
    have e : avg Z (sel h u) = sel h (avg Z u) := avg_sel (fun G H => r _ _ fun x m => if_neg (dj x m)) u
    have iv : ∀ G H, avg Z u (merge (V ∪ Z) G H) = avg Z u H := fun G H => funext₂ fun H' w => by
      have : ∀ G', merge Z G' (merge (V ∪ Z) G H) = merge V G (merge Z G' H) := fun G' => funext fun x => by
        by_cases a : x ∈ Z
        · simp [merge, a, show x ∉ V from fun m => dj x m a]
        · simp [merge, a]
      simp only [avg, this, hu]
    cases j with
    | zero =>
      have : sel h u - sel h (avg Z u) = sel h (u - avg Z u) := by
        funext H H'; simp only [sel, Pi.sub_apply]; split_ifs <;> simp
      rw [sq, e, this, nn_sel (V := V) (fun G H => r _ _ fun x m => if_pos m) fun G H => by
        have := iv (merge V G H) H
        rw [show merge (V ∪ Z) (merge V G H) H = merge V G H from funext fun x => by
          by_cases a : x ∈ V <;> simp [merge, a]] at this
        simp only [Pi.sub_apply, hu, this], nn_rest, mul_sum]
      exact sum_le_sum fun b _ => by by_cases a : ∃ x ∈ Z, b.2.2 x ≠ none <;> simp only [nth, a] <;> simp
    | succ j =>
      rw [sq, if_pos rfl, e]
      refine (ok.2.2.fresh subset_union_right (union_subset_union_left s) j
        (fun G G' m => r _ _ fun x a => m x (mem_union_left _ a)) iv).trans (sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left ?_ (expect_nonneg fun _ _ => by positivity))
      rw [avec_avg]; split_ifs <;> simp
  | call a k, _, _, _, ok, V, s', s, j, h, r, u, hu => by
    simp only [sq, sel_sel]
    refine (sum_le_sum fun y _ => (ok.2 y).fresh s' s j
      (fun G G' m => and_congr (r _ _ m) (by rw [m a (s' ok.1)])) hu).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul, ← expect_sum_comm]
    refine congrArg (· * _) (expect_congr rfl fun G _ => ?_)
    rw [Fintype.sum_eq_single (G a) fun y ne => by simp [ne.symm]]
    simp only [nth, and_true]
    congr
end Lay

section run
variable {E : Type} [Fintype E] (μ : Dist E) {t : E → Lay X Y} {l T : ℕ} {U : Finset X} (ok : ∀ e, (t e).Ok l U ∅) {p : ℕ → ℝ}
  (mass : ∀ j x, (μ.mean fun e => 𝔼 G : X → Y, if x ∈ (t e).nth G j then 1 else 0) ≤ p j)
include ok mass
theorem fresh_le {u : Fam X Y W} (small : ∀ b, avec u b ≠ 0 → entries b.2.2 ≤ T) (j : ℕ) :
    √(∑ e, μ.p e * (t e).sq true j u) ≤ √T * √(p j) * √(nn u) := by
  have q : p j ≤ √(p j) ^ 2 := by
    rcases le_total 0 (p j) with a | a
    exacts [(Real.sq_sqrt a).ge, a.trans (sq_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (nn_nonneg _), nn_avec, nm_sq, mul_sum]
  have f := fun e => (ok e).fresh subset_rfl (empty_subset _) j (h := fun _ => True) (fun _ _ _ => Iff.rfl) (u := u)
    fun G H => by rw [merge_empty]
  rw [show sel (fun _ => True) u = u from funext₂ fun _ _ => if_pos trivial] at f
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (f e) (μ.nonneg e)).trans ?_
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  by_cases z : avec u b = 0
  · simp [z]
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right (le_trans (b := ∑ x with b.2.2 x ≠ none,
    μ.mean fun e => 𝔼 G : X → Y, if x ∈ (t e).nth G j then 1 else 0) ?_ ?_) (sq_nonneg _)
  · simp only [Dist.mean]
    rw [sum_comm]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_sum, ← expect_sum_comm]
    refine mul_le_mul_of_nonneg_left (expect_le_expect fun G _ => ?_) (μ.nonneg e)
    split_ifs with k
    · obtain ⟨-, x, m, ne⟩ := k
      exact le_trans (if_pos m).ge (single_le_sum (f := fun x => if x ∈ (t e).nth G j then (1 : ℝ) else 0)
        (fun _ _ => by positivity) (mem_filter.2 ⟨mem_univ x, ne⟩))
    · exact sum_nonneg fun _ _ => by positivity
  · refine (sum_le_card_nsmul _ _ _ fun x _ => (mass j x).trans q).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small b z) (sq_nonneg _)
/-- ⟨u, (1 − M) v⟩ ≤ T P ‖u‖ ‖v‖. -/
theorem run_le {u v : Fam X Y W} (su : ∀ b, avec u b ≠ 0 → entries b.2.2 ≤ T) (sv : ∀ b, avec v b ≠ 0 → entries b.2.2 ≤ T) :
    rip u v - ∑ e, μ.p e * ∑ π, rip (sel ((t e).Ans · π) u) (avg ((t e).closed π) v)
      ≤ T * (∑ j ∈ range l, ∑ i ∈ range (j + 1), √(p i) * √(p j)) * (√(nn u) * √(nn v)) := by
  rw [← one_mul (rip u v), ← μ.total, sum_mul, ← sum_sub_distrib]
  simp only [← mul_sub, fun e => (ok e).telescope (empty_subset _) u v]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have n := fun e b j (u : Fam X Y W) => mul_nonneg (μ.nonneg e) ((t e).sq_nonneg' b j u)
  have a : ∑ e, μ.p e * (t e).term j u v ≤ √(∑ e, μ.p e * (t e).sq false j u) * √(∑ e, μ.p e * (t e).sq true j v) := by
    refine le_trans (sum_le_sum fun e _ => ?_) (Real.sum_sqrt_mul_sqrt_le _ (fun e => n e _ _ _) fun e => n e _ _ _)
    rw [Real.sqrt_mul (μ.nonneg e), Real.sqrt_mul (μ.nonneg e), mul_mul_mul_comm, Real.mul_self_sqrt (μ.nonneg e)]
    exact mul_le_mul_of_nonneg_left ((t e).term_le j u v) (μ.nonneg e)
  have b : √(∑ e, μ.p e * (t e).sq false j u) ≤ ∑ i ∈ range (j + 1), √(∑ e, μ.p e * (t e).sq true i u) :=
    mink _ (fun i _ e => n e _ _ _) fun e => by
      simp only [Real.sqrt_mul (μ.nonneg e), ← mul_sum]
      exact mul_le_mul_of_nonneg_left ((t e).sq_fresh j u) (Real.sqrt_nonneg _)
  refine a.trans ((mul_le_mul (b.trans (sum_le_sum fun i _ => fresh_le μ ok mass su i)) (fresh_le μ ok mass sv j)
    (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => by positivity)).trans_eq ?_)
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  nth_rw 3 [← Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) T)]
  ring
end run

end OracleKit
