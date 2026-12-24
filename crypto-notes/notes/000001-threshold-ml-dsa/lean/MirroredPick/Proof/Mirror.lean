import MirroredPick.Proof.Step
import MirroredPick.Proof.Search
import MirroredPick.Proof.Sums
import Common.Tools.GaussTail
/-! # The masses of the outcomes and the order of patterns -/
noncomputable section
namespace MirroredPick
open Classical Finset Common
open scoped ENNReal

theorem each_support {α : Type} {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α} (hv : v ∈ (each n p).support) (i : Fin n) :
    v i ∈ (p i).support := by
  have h : mean (each n p) (fun x => ind (x i ∉ (p i).support)) = 0 := by
    rw [Gauss.mean_each_coord p i fun a => ind (a ∉ (p i).support), mean_ind_eq_zero]
    exact fun a ha h => h ha
  exact not_not.1 ((mean_ind_eq_zero _ _).1 h v hv)

theorem between {V : Type} (p : PMF V) {E A A' : V → Prop} (h1 : ∀ v ∈ p.support, E v → A' v ∧ ¬ A v)
    (h2 : ∀ v ∈ p.support, A v → A' v) :
    (mean p fun v => ind (E v)).toReal ≤ (mean p fun v => ind (A' v)).toReal - (mean p fun v => ind (A v)).toReal := by
  rw [le_sub_iff_add_le, ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← mean_add]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_mono _ fun v hv => ?_)
  by_cases e : E v
  · rw [ind_pos e, ind_neg (h1 v hv e).2, ind_pos (h1 v hv e).1, add_zero]
  · rw [ind_neg e, zero_add]; exact ind_mono (h2 v hv)

/-- The chance of *above* at a boundary `S` with the function `g`. -/
def side (g : ℤ → ℝ) (S : ℤ) (σ : ℤˣ) (u : ℤ) : ℝ := if σ = 1 then g (u - S) else 1 - g (S - u)

theorem side_anti {c L : ℕ} {g g' : ℤ → ℝ} (hg : Rise c g) (hg' : Rise c g') (hL : 2 * c ≤ L) (S' : ℤ) (σ : ℤˣ) (u : ℤ) :
    side g (S' + L) σ u ≤ side g' S' σ u := by
  unfold side
  split_ifs
  · by_cases h : u - (S' + L) ≤ -c
    · rw [hg.zero _ h]; exact hg'.nonneg _
    · rw [hg'.one _ (by omega)]; exact hg.le_one _
  · by_cases h : S' - u ≤ -c
    · rw [hg'.zero _ h]; have := hg.nonneg (S' + L - u); linarith
    · rw [hg.one _ (by omega)]; have := hg'.le_one (S' - u); linarith

namespace Kit
variable {r : Row} {κ : Kit} (hr : r.Ok) (hκ : κ.Ok r) {σ : ℤˣ} {u S : ℤ}

/-- The chance over `a` that the top bit is 0. -/
def rise (r : Row) (κ : Kit) (d : ℤ) : ℝ := (mean (κ.second r d) fun a => ind (κ.shift r a < d)).toReal

include hr hκ
theorem rise_ok : Rise r.c (κ.rise r) where
  nonneg _ := ENNReal.toReal_nonneg
  le_one _ := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one ..)
  zero d h := by
    rw [rise, (mean_ind_eq_zero _ _).2 fun a ha => by have := shift_range hr hκ ha; omega]; rfl
  one d h := by
    rw [rise, mean_congr _ (g' := fun _ => 1) fun a ha => ind_pos (by have := shift_range hr hκ ha; omega), mean_const]
    rfl

variable (hd : 100 * |u - S| ≤ (50 * r.ϰ - 1) * r.line)
include hd

theorem verdict_true : (mean (κ.verdict r σ u S) fun b => ind (b = true)).toReal = side (κ.rise r) S σ u := by
  unfold verdict side
  rw [mean_map]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [Units.val_one, one_mul, iff_true, decide_eq_true_eq, if_true]
    exact congrArg _ (mean_congr _ fun a ha => ind_congr (zero_iff hr hκ hd ha))
  · have n : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, neg_sub, n, iff_false, decide_eq_true_eq, if_false]
    rw [abs_sub_comm] at hd
    rw [mean_congr _ fun a ha => ind_congr (not_congr (zero_iff hr hκ hd ha)), eq_sub_iff_add_eq', rise,
      ← ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), mean_ind_add_not]
    rfl

theorem verdict_support {b : Bool} (hb : b ∈ (κ.verdict r σ u S).support) :
    (b = true → S - r.c < u) ∧ (b = false → u < S + r.c) := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  have s := shift_range hr hκ ha
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [Units.val_one, one_mul, iff_true, decide_eq_true_eq, decide_eq_false_iff_not] at ha s ⊢
    rw [zero_iff hr hκ hd ha]
    omega
  · have n : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, neg_sub, n, iff_false, decide_eq_true_eq,
      decide_eq_false_iff_not, not_not] at ha s ⊢
    rw [abs_sub_comm] at hd
    rw [zero_iff hr hκ hd ha]
    omega

end Kit

namespace Nonce
variable {ν : Nonce} {σ : ℤˣ} {u y : ℤ} {k : ℕ}

/-- The start `x₀` of the point. -/
def start (ν : Nonce) : ℤ := ν.s₀ - ((ν.T - 1) * (ν.U / 2 ^ (ν.l + 1)) : ℕ)
/-- The verdicts on all boundaries. -/
def verdicts (ν : Nonce) (σ : ℤˣ) (u : ℤ) : PMF (Fin (ν.K + 1) → Bool) :=
  each (ν.K + 1) fun i => (ν.kit i).verdict ν.toRow σ u (ν.S i)
/-- The verdicts as a function of the number of the boundary. -/
def look (ν : Nonce) (v : Fin (ν.K + 1) → Bool) (i : ℕ) : Bool := v (Fin.ofNat _ i)
/-- The chance of an outcome at a given sign and point. -/
def chance (ν : Nonce) (o : Outcome) (σ : ℤˣ) (u : ℤ) : ℝ≥0∞ :=
  mean (ν.verdicts σ u) fun v => ind ((search ν.b₁ ν.bs (ν.look v)).1 = o ∧ ¬ ν.Cross u ∧ ¬ ν.Wrap u)

theorem S_zero : ν.S 0 = 0 := by simp [S]
theorem S_succ (k : ℕ) : ν.S (k + 1) = ν.S k + ν.L (k + 1) := by
  unfold S; rw [sum_Icc_succ_top (by omega)]
theorem S_mono : Monotone ν.S := monotone_nat_of_le_succ fun k => by rw [S_succ]; omega
theorem S_nonneg (k : ℕ) : 0 ≤ ν.S k := S_zero ▸ S_mono (Nat.zero_le k)
theorem S_pred (hk : 1 ≤ k) : ν.S k = ν.S (k - 1) + ν.L k := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact S_succ k
theorem val_ofNat {i : ℕ} (hi : i ≤ ν.K) : (Fin.ofNat (ν.K + 1) i : ℕ) = i := Nat.mod_eq_of_lt (by omega)

theorem mean_under (σ : ℤˣ) (g : ℤ × Run → ℝ≥0∞) : mean (ν.under σ) g =
    mean (interval 0 (ν.line - 1)) fun y => mean (ν.verdicts σ (ν.point σ y)) fun v =>
      g (ν.point σ y, search ν.b₁ ν.bs (ν.look v)) := by
  unfold under
  simp only [mean_bind', mean_pure']
  rfl

theorem mem_game {z : ℤ × Run} (hz : z ∈ ν.game.support) : ∃ σ y, y ∈ (interval 0 (ν.line - 1)).support ∧
    ∃ v ∈ (ν.verdicts σ (ν.point σ y)).support, z = (ν.point σ y, search ν.b₁ ν.bs (ν.look v)) := by
  obtain ⟨σ, -, h⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  exact ⟨σ, y, hy, v, hv, (PMF.mem_support_pure_iff ..).1 h⟩

theorem point_one (y : ℤ) : ν.point 1 y = y + ν.start := by
  unfold point start; simp only [Units.val_one]; ring

variable (hν : ν.Ok)
include hν

theorem sizes : -(ν.c : ℤ) < ν.start ∧ ν.start ≤ ν.c ∧ 2 * ν.c ≤ ν.zone ∧ 4 * ν.zone ≤ ν.line ∧ 4 ≤ ν.ϰ ∧
    2 * (ν.line / 2) = ν.line ∧ 0 < ν.line := by
  have hr := hν.1
  have t : ν.T - 1 ≤ 16 := by have := hr.2.2.2.2.1; omega
  have h1 : (ν.T - 1) * (ν.U / 2 ^ ν.l + 2 ^ 15) ≤ (ν.T - 1) * (ν.U / 2 ^ ν.l) + 16 * 2 ^ 15 := by
    rw [mul_add]; gcongr
  have h2 := hν.2.2.2.2
  have h3 := Row.half_low hr
  have h4 := Row.U_ge hr
  have h5 := Row.U_le hr
  have h6 := Row.low_le hr
  have h7 := Row.line_eq hr
  unfold start Row.c Row.zone
  omega

theorem point_neg (y : ℤ) : ν.point (-1) y = ν.line - y - ν.start := by
  have := (sizes hν).2.2.2.2.2.1
  unfold point start; simp only [Units.val_neg, Units.val_one]; omega

theorem point_range (hy : y ∈ (interval 0 (ν.line - 1)).support) :
    -(ν.c : ℤ) < ν.point σ y + 1 ∧ ν.point σ y ≤ ν.line + ν.c := by
  have := mem_interval.1 hy
  have := sizes hν
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [point_one]; omega
  · rw [point_neg hν]; omega

theorem in_range (hu : u ≤ ν.line + ν.c) (hw : ¬ ν.Wrap u) {i : ℕ} (hi : i ≤ ν.K) :
    100 * |u - ν.S i| ≤ (50 * ν.ϰ - 1) * ν.line := by
  have h1 : 100 * (ν.S ν.K - u) ≤ (50 * ν.ϰ - 1) * ν.line := range_iff.1 (by rw [Int.cast_sub]; exact not_lt.1 hw)
  have h2 := S_mono (ν := ν) hi
  have h3 := S_nonneg (ν := ν) i
  have h4 := sizes hν
  have h5 := Row.line_eq hν.1
  rcases h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h1 ⊢ <;> rw [e2] at hu h4 <;> push_cast at h1 hu ⊢ <;>
    rcases abs_cases (u - ν.S i) with h | h <;> omega

theorem look_support (hu : u ≤ ν.line + ν.c) (hw : ¬ ν.Wrap u) {v} (hv : v ∈ (ν.verdicts σ u).support) {i : ℕ}
    (hi : i ≤ ν.K) : (ν.look v i = true → ν.S i - ν.c < u) ∧ (ν.look v i = false → u < ν.S i + ν.c) := by
  have h := each_support hv (Fin.ofNat _ i)
  simp only [val_ofNat hi] at h
  exact Kit.verdict_support hν.1 (hν.2.2.2.1 i) (in_range hν hu hw hi) h

theorem look_true (hu : u ≤ ν.line + ν.c) (hw : ¬ ν.Wrap u) {i : ℕ} (hi : i ≤ ν.K) :
    (mean (ν.verdicts σ u) fun v => ind (ν.look v i = true)).toReal = side ((ν.kit i).rise ν.toRow) (ν.S i) σ u := by
  unfold verdicts look
  rw [Gauss.mean_each_coord _ (Fin.ofNat _ i) fun b => ind (b = true)]
  simp only [val_ofNat hi]
  exact Kit.verdict_true hν.1 (hν.2.2.2.1 i) (in_range hν hu hw hi)

theorem mass_eq (o : Outcome) : ν.mass o = (∑ y : Fin (ν.line - 1 + 1), (ν.chance o 1 (ν.point 1 y)).toReal +
    ∑ y : Fin (ν.line - 1 + 1), (ν.chance o (-1) (ν.point (-1) y)).toReal) / (2 * ν.line) := by
  have l := (sizes hν).2.2.2.2.2.2
  have fin (σ u) : ν.chance o σ u ≠ ⊤ := mean_ind_ne_top _ _
  have one (σ : ℤˣ) : mean (ν.under σ) (fun z => ind (z.2.1 = o ∧ ¬ ν.Cross z.1 ∧ ¬ ν.Wrap z.1)) =
      (∑ y : Fin (ν.line - 1 + 1), ν.chance o σ (ν.point σ y)) / ν.line := by
    rw [mean_under, interval, mean_map', mean_unif, Fintype.card_fin, Nat.sub_add_cancel l]
    simp only [zero_add]
    rfl
  rw [mass, ← mean_ind, game, mean_bind, mean_unif, UnitsInt.univ, sum_pair (by decide), one, one,
    Fintype.card_units_int, ← ENNReal.add_div, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun _ _ => fin _ _) (ENNReal.sum_ne_top.2 fun _ _ => fin _ _),
    ENNReal.toReal_sum fun _ _ => fin _ _, ENNReal.toReal_sum fun _ _ => fin _ _]
  simp only [ENNReal.toReal_natCast, Nat.cast_ofNat, ENNReal.toReal_ofNat]
  rw [div_div, mul_comm]

theorem mass_le (o : Outcome) {L : ℕ} {g g' : ℤ → ℝ} (hg : Rise ν.c g) (hg' : Rise ν.c g') (hL : 2 * ν.c ≤ L) (S' : ℤ)
    (h : ∀ σ, ∀ y ∈ (interval 0 (ν.line - 1)).support, ¬ ν.Wrap (ν.point σ y) →
      (ν.chance o σ (ν.point σ y)).toReal ≤ side g' S' σ (ν.point σ y) - side g (S' + L) σ (ν.point σ y)) :
    ν.mass o ≤ L / ν.line := by
  have l : (0 : ℝ) < ν.line := by exact_mod_cast (sizes hν).2.2.2.2.2.2
  have all (σ : ℤˣ) (y : Fin (ν.line - 1 + 1)) : (ν.chance o σ (ν.point σ y)).toReal ≤
      side g' S' σ (ν.point σ y) - side g (S' + L) σ (ν.point σ y) := by
    by_cases w : ν.Wrap (ν.point σ y)
    · rw [chance, (mean_ind_eq_zero _ _).2 fun _ _ e => e.2.2 w, ENNReal.toReal_zero, sub_nonneg]
      exact side_anti hg hg' hL ..
    · exact h σ y (mem_interval.2 (by have := y.2; omega)) w
  have key := mirror_sum hg hg' hL S' (ψ := fun y : Fin (ν.line - 1 + 1) => ν.point 1 y)
    (ψ' := fun y : Fin (ν.line - 1 + 1) => ν.point (-1) y)
    (fun a b e => by simp only [point_one] at e; exact Fin.ext (by omega))
    (fun a b e => by simp only [point_neg hν] at e; exact Fin.ext (by omega))
  rw [mass_eq hν, div_le_div_iff₀ (by positivity) l]
  have a := sum_le_sum fun y (_ : y ∈ univ) => all 1 y
  have b := sum_le_sum fun y (_ : y ∈ univ) => all (-1) y
  have n : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [side, if_true, n, if_false, sub_sub_sub_cancel_left] at a b
  nlinarith

theorem edge : Rise ν.c fun d => if ν.start ≤ d then 1 else 0 := rise_edge (sizes hν).1 (sizes hν).2.1

theorem side_start (hy : y ∈ (interval 0 (ν.line - 1)).support) :
    side (fun d => if ν.start ≤ d then 1 else 0) 0 σ (ν.point σ y) = 1 := by
  have := mem_interval.1 hy
  have := sizes hν
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [side, if_pos rfl, point_one, if_pos (by omega)]
  · rw [side, if_neg (by decide), point_neg hν, if_neg (by omega), sub_zero]

theorem side_end (hy : y ∈ (interval 0 (ν.line - 1)).support) {S : ℤ} (hS : ν.line ≤ S) :
    side (fun d => if ν.start ≤ d then 1 else 0) S σ (ν.point σ y) = 0 := by
  have := mem_interval.1 hy
  have := sizes hν
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [side, if_pos rfl, point_one, if_neg (by omega)]
  · rw [side, if_neg (by decide), point_neg hν, if_pos (by omega), sub_self]

theorem pass_le (hk : k ∈ Icc 1 ν.K) : ν.mass (.pass k) ≤ ν.L k / ν.line := by
  obtain ⟨k1, k2⟩ := mem_Icc.1 hk
  have sz := sizes hν
  have hS := S_pred (ν := ν) k1
  by_cases short : ν.L k ≤ ν.zone
  · have z (σ : ℤˣ) (y : Fin (ν.line - 1 + 1)) : ν.chance (.pass k) σ (ν.point σ y) = 0 := by
      refine (mean_ind_eq_zero _ _).2 fun v hv e => e.2.1 ?_
      have pr := point_range hν (σ := σ) (y := y) (mem_interval.2 (by have := y.2; omega))
      obtain ⟨-, a, b⟩ := search_pass hν.2.2.1 e.1
      have hi := (look_support hν pr.2 e.2.2 hv k2).2 b
      refine ⟨k, hk, short, ?_, by omega⟩
      rcases a with rfl | a
      · rw [S_zero]; omega
      · have := (look_support hν pr.2 e.2.2 hv (i := k - 1) (by omega)).1 a
        omega
    rw [mass_eq hν]
    simp only [z, ENNReal.toReal_zero, sum_const_zero, add_zero, zero_div]
    positivity
  have top := Kit.rise_ok hν.1 (hν.2.2.2.1 k)
  by_cases one : k = 1
  · subst one
    refine mass_le hν _ top (edge hν) (by omega) 0 fun σ y hy w => ?_
    have pr := point_range hν (σ := σ) hy
    rw [side_start hν hy, show (0 : ℤ) + ν.L 1 = ν.S 1 by rw [hS, S_zero], ← look_true hν pr.2 w k2]
    have := between (ν.verdicts σ (ν.point σ y)) (A' := fun _ => True) (A := fun v => ν.look v 1 = true)
      (E := fun v => (search ν.b₁ ν.bs (ν.look v)).1 = .pass 1 ∧ ¬ ν.Cross (ν.point σ y) ∧ ¬ ν.Wrap (ν.point σ y))
      (fun v _ e => ⟨trivial, by rw [(search_pass hν.2.2.1 e.1).2.2]; simp⟩) fun _ _ _ => trivial
    simpa only [chance, ind_pos trivial, mean_const, ENNReal.toReal_one] using this
  · refine mass_le hν _ top (Kit.rise_ok hν.1 (hν.2.2.2.1 (k - 1))) (by omega) (ν.S (k - 1)) fun σ y hy w => ?_
    have pr := point_range hν (σ := σ) hy
    rw [← hS, ← look_true hν pr.2 w k2, ← look_true hν pr.2 w (i := k - 1) (by omega)]
    refine between _ (fun v _ e => ?_) fun v hv a => ?_
    · obtain ⟨-, a, b⟩ := search_pass hν.2.2.1 e.1
      exact ⟨a.resolve_left one, by rw [b]; simp⟩
    · have h1 := (look_support hν pr.2 w hv k2).1 a
      by_contra c
      have h2 := (look_support hν pr.2 w hv (i := k - 1) (by omega)).2 (by simpa using c)
      omega

theorem high_le : ν.mass .high ≤ 1 - ν.S ν.K / ν.line + max 0 (ν.S ν.K + ν.zone - ν.line : ℝ) / ν.line := by
  have sz := sizes hν
  have l : (0 : ℝ) < ν.line := by exact_mod_cast sz.2.2.2.2.2.2
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (L : ℤ) = max (ν.line - ν.S ν.K) ν.zone := ⟨(max (ν.line - ν.S ν.K) ν.zone).toNat, by omega⟩
  refine (mass_le hν _ (L := L) (edge hν) (Kit.rise_ok hν.1 (hν.2.2.2.1 ν.K)) (by omega) (ν.S ν.K)
    fun σ y hy w => ?_).trans (le_of_eq ?_)
  · have pr := point_range hν (σ := σ) hy
    rw [side_end hν hy (by omega), sub_zero, ← look_true hν pr.2 w le_rfl]
    exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono _ fun v _ e => search_high hν.2.1 hν.2.2.1 e.1)
  · have e : (L : ℝ) = ν.line - ν.S ν.K + max 0 (ν.S ν.K + ν.zone - ν.line : ℝ) := by
      have : (L : ℤ) = ν.line - ν.S ν.K + max 0 (ν.S ν.K + ν.zone - ν.line) := by omega
      exact_mod_cast this
    rw [e]; field_simp

theorem ordered {z : ℤ × Run} (hz : z ∈ ν.game.support) (hc : ¬ ν.Cross z.1) (hw : ¬ ν.Wrap z.1) :
    (∃ k ∈ Icc 1 ν.K, z.2 = (.pass k, ν.path k)) ∨ z.2 = (.high, ν.path (ν.K + 1)) := by
  obtain ⟨σ, y, hy, v, hv, rfl⟩ := mem_game hz
  have pr := point_range hν (σ := σ) hy
  have sz := sizes hν
  have ex : ∃ i, 1 ≤ i ∧ (ν.K < i ∨ ν.look v i = false) := ⟨ν.K + 1, by omega, .inl (by omega)⟩
  obtain ⟨k1, k2⟩ := Nat.find_spec ex
  have k3 : Nat.find ex ≤ ν.K + 1 := Nat.find_min' ex ⟨by omega, .inl (by omega)⟩
  have least := fun i => Nat.find_min ex (m := i)
  generalize Nat.find ex = k at *
  have pat : ∀ i ∈ Icc 1 ν.K, ν.look v i = decide (i < k) := fun i hi => by
    obtain ⟨i1, i2⟩ := mem_Icc.1 hi
    by_cases c : i < k
    · have := least i c
      rw [decide_eq_true c]
      by_contra f
      exact this ⟨i1, .inr (by simpa using f)⟩
    · rw [decide_eq_false c]
      have f := k2.resolve_left (by omega)
      by_contra t
      have ne : i ≠ k := fun e => t (e ▸ f)
      have a := (look_support hν pr.2 hw hv i2).1 (by simpa using t)
      have b := (look_support hν pr.2 hw hv (i := k) (by omega)).2 f
      have m1 := S_mono (ν := ν) (show k ≤ i - 1 by omega)
      have m2 := S_pred (ν := ν) i1
      exact hc ⟨i, hi, by omega, by simp only; omega, by simp only; omega⟩
  have e : search ν.b₁ ν.bs (ν.look v) = search ν.b₁ ν.bs (· < k) := search_congr hν.2.2.1 pat
  by_cases c : k ≤ ν.K
  · exact .inl ⟨k, mem_Icc.2 ⟨k1, c⟩, e ▸ Prod.ext (search_ordered hν.2.2.1 (mem_Icc.2 ⟨k1, c⟩)) rfl⟩
  · obtain rfl : k = ν.K + 1 := by omega
    exact .inr (e ▸ Prod.ext search_all rfl)

theorem total (hL : ∀ k ∈ Icc 1 ν.K, ν.zone < ν.L k) (hS : ν.S ν.K + ν.zone ≤ ν.line) :
    1 ≤ ∑ k ∈ Icc 1 ν.K, ν.mass (.pass k) + ν.mass .high := by
  have sz := sizes hν
  have key : (1 : ℝ≥0∞) ≤ ∑ k ∈ Icc 1 ν.K, mean ν.game (fun z => ind (z.2.1 = .pass k ∧ ¬ ν.Cross z.1 ∧ ¬ ν.Wrap z.1)) +
      mean ν.game fun z => ind (z.2.1 = .high ∧ ¬ ν.Cross z.1 ∧ ¬ ν.Wrap z.1) := by
    refine le_trans (le_mean ν.game fun z hz => (ind_pos ?_).ge)
      ((mean_ind_or_le _ _ _).trans (add_le_add (mean_ind_exists_le _ _ _) le_rfl))
    have hc : ¬ ν.Cross z.1 := fun ⟨k, hk, h, _⟩ => absurd (hL k hk) (by omega)
    have hw : ¬ ν.Wrap z.1 := by
      obtain ⟨σ, y, hy, v, hv, rfl⟩ := mem_game hz
      have pr := point_range hν (σ := σ) hy
      rw [Wrap, not_lt, ← Int.cast_sub, range_iff]
      rcases Row.line_eq hν.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> rw [e2] at hS sz <;> push_cast at hS ⊢ <;> omega
    rcases ordered hν hz hc hw with ⟨k, hk, e⟩ | e
    · exact .inl ⟨k, hk, by rw [e], hc, hw⟩
    · exact .inr ⟨by rw [e], hc, hw⟩
  have fin := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ => mean_ind_ne_top _ _,
    mean_ind_ne_top _ _⟩) key
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun _ _ => mean_ind_ne_top _ _) (mean_ind_ne_top _ _),
    ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _] at fin
  simpa only [mass, mean_ind, ENNReal.toReal_one] using fin

end Nonce

theorem masses : Masses := fun ν hν => by
  refine ⟨fun k => Nonce.pass_le hν, Nonce.high_le hν, fun hL hS => ?_⟩
  have tot := Nonce.total hν hL hS
  have hi := Nonce.high_le hν
  rw [max_eq_left (by have : ((ν.S ν.K + ν.zone : ℤ) : ℝ) ≤ (ν.line : ℤ) := by exact_mod_cast hS
                      push_cast at this; linarith), zero_div, add_zero] at hi
  have e : ∑ k ∈ Icc 1 ν.K, (ν.L k / ν.line : ℝ) = ν.S ν.K / ν.line := by
    rw [← sum_div, Nonce.S]; push_cast; rfl
  have le := sum_le_sum fun k (hk : k ∈ Icc 1 ν.K) => Nonce.pass_le hν hk
  refine ⟨(sum_eq_sum_iff_of_le fun k hk => Nonce.pass_le hν hk).1 (by linarith), by linarith⟩

theorem order : Order := fun _ hν _ hz hc hw => Nonce.ordered hν hz hc hw

end MirroredPick
