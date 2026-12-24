import Pingo.Folding.Proof.Field

/-! # Witnesses for the folding: systems, counts that are reached, and coins that show a value -/
noncomputable section
namespace Pingo.Folding.Witness
open Finset Function Classical Common
open scoped ENNReal
variable {F : Type} [Field F]

/-- A list of `m` values as a vector, with zeros after. -/
def vec {m : ℕ} (a : Fin m → F) (i : ℕ) : F := if h : i < m then a ⟨i, h⟩ else 0

theorem dot_vec {m k : ℕ} (h : m ≤ k) (a b : Fin m → F) : dot k (vec a) (vec b) = ∑ j, a j * b j := by
  rw [dot, ← sum_subset (range_mono h) fun i _ hi => by simp [vec, show ¬ i < m by simpa using hi], sum_range]
  simp [vec]

/-- The equations `e_j² = e_j`, as for the bits of the relation. -/
def bits {m n : ℕ} (h : m ≤ 2 ^ n) (e : Fin m → F) (μ : Fin n → F × F) : System F m n where
  gap j := e j * e j - e j
  claim w := ⟨vec e, vec fun j => w j * e j, ∑ j, w j * e j⟩
  weighs w := by rw [dot_vec h, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  mask := μ

/-- A true and a false system of 37 equations on 512 places. -/
theorem bits_true (μ : Fin 9 → Fp × Fp) : (bits (m := 37) (by norm_num) (fun _ => 1) μ).Holds := fun _ => by simp [bits]
theorem bits_false (μ : Fin 9 → Fp × Fp) : ¬ (bits (m := 37) (by norm_num) (fun _ => 2) μ).Holds := fun h =>
  two_ne (by have := h 0; simp only [bits] at this; linear_combination this)

/-- Points of degree 1 that are not all equal, at five places of the field of the check. -/
def five : Places 5 Fp where
  x j := ((j.val + 1 : ℕ) : Fp)
  inj i j e := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    have p : 6 < prime := by decide +kernel
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  ne j e := by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e)
    have p : 6 < prime := by decide +kernel
    omega
theorem line (v a : Fp) : five.Shares univ 1 (fun j => v + a * five.x j) v :=
  ⟨Polynomial.C a * Polynomial.X + Polynomial.C v, Polynomial.degree_linear_le, by simp, fun j _ => by simp [add_comm]⟩

/-- **The count of a level is reached.** The false claim `0 = 1` becomes true at the coins 0 and 2. -/
theorem two_coins (two : (2 : F) ≠ 0) :
    ¬ (⟨0, 0, 1⟩ : Triple F).Holds (2 * 1) ∧ {s | (step 1 s 0 0 (⟨0, 0, 1⟩ : Triple F)).Holds 1}.encard = 2 := by
  have n : ¬ (⟨0, 0, 1⟩ : Triple F).Holds (2 * 1) := by simp [Triple.Holds, dot]
  refine ⟨n, (level two 1 _ n 0 0).1.antisymm (le_trans (Set.encard_pair two.symm).ge (Set.encard_le_encard ?_))⟩
  rintro s (rfl | rfl) <;> simp [Triple.Holds, dot, step, halve]

/-- **Control: 2 must not be zero.** Modulo 2 the true claim `1 · 1 = 1` gives `Δ = 1` at the coin 0. -/
theorem char_two : let c : Triple (ZMod 2) := ⟨vec ![1], vec ![1], 1⟩
    c.Holds (2 ^ 1) ∧ ¬ Leaves (fun t => ∀ γ, point 1 t.v t.s t.x γ 0 c = 0) (fold 1 c.X c.Y 0) := by
  refine ⟨by simp [Triple.Holds, dot, vec, sum_range_succ], fun h => ?_⟩
  have two : (2 : ZMod 2) = 0 := rfl
  have := h 0 0
  simp [Shown.cons, point, close, step, sent, halve, dot, vec, two] at this

/-! ## Coins from a fixed list -/

/-- The host that gives the coin `s l` at level `l`. -/
def listed (s : ℕ → F) (_ : F × F) (l : ℕ) : PMF (F × ℕ) := .pure (s l, l + 1)

variable [Fintype F]

theorem listed_coins (s : ℕ → F) : ∀ (n l : ℕ),
    mean (lawWith (listed s) (ideal n) l) (fun r => ind (r.1.s ≠ fun i : Fin n => s (l + i))) = 0
  | 0, l => by
    refine le_antisymm (mean_le _ fun r _ => (ind_neg (not_not.2 (Subsingleton.elim _ _))).le) zero_le
  | n + 1, l => by
    rw [mean_ideal_succ]
    simp only [listed, mean_pure]
    refine le_antisymm (mean_le _ fun v _ => le_trans (mean_ind_mono _ ?_) (listed_coins s n (l + 1)).le) zero_le
    refine fun t _ x e => x ?_
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    simp only [Shown.cons, Fin.cons_succ, e, Fin.val_succ]
    congr 1; omega

/-- The premise of `Hides` is met by the coin 2 at each level, with `x_*` at the last of the 437 places of the design. -/
theorem hides_two (X Y : ℕ → Fp) :
    lawWith (listed fun _ => 2) (real 9 X Y 436 (unif _)) 0 = lawWith (listed fun _ => (2 : Fp)) (ideal 9) 0 :=
  hides 9 X Y 436 (by norm_num) _ (fun _ _ r hr => by
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨two_ne, fun e => one_ne_zero (by linear_combination e : (1 : Fp) = 0)⟩) 0

/-- If the weight of `x_*` is zero, the honest value `x` is a fixed combination of the other places of `X`, which a uniform value
meets with chance `1 / |F|` only. -/
theorem shows (s : ℕ → F) {n p : ℕ} (hp : p < 2 ^ n) (h : factor n (fun i => s i) p = 0) (X Y : ℕ → F) :
    mean (lawWith (listed s) (real n X Y p (unif _)) 0) (fun r => ind (r.1.x = folded n (fun i => s i) X)) = 1 ∧
    mean (lawWith (listed s) (ideal n) 0) (fun r => ind (r.1.x = folded n (fun i => s i) X)) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  refine ⟨?_, by rw [mean_ideal]; simp only [mean_ind_eq, unif_apply, mean_const]⟩
  rw [real_unif, mean_bind, ← mean_const (lawWith (listed s) (ideal n) 0) 1]
  refine mean_congr _ fun r hr => ?_
  have e : r.1.s = fun i : Fin n => s i := by simpa using (mean_ind_eq_zero _ _).1 (listed_coins s n 0) r hr
  have x : ∀ z, folded n (fun i => s i) (update X p z) = folded n (fun i => s i) X := fun z => by
    conv_rhs => rw [← update_eq_self p X]
    simp only [folded_update hp, h, zero_mul]
  simp only [mean_map, e, x, ind_true, mean_const]

/-- **Control: a coin that is 0 or 1 shows a value.** At place 436 of 512, the coin 0 at the first level or the coin 1 at the
third level removes `x_*` from `x`, whatever the other coins are. With all coins 0, `x` is the first entry of `X`. -/
theorem coin_zero (s : ℕ → F) (h : s 0 = 0) : factor 9 (fun i => s i) 436 = 0 := by simp [factor, h]
theorem coin_one (s : ℕ → F) (h : s 2 = 1) : factor 9 (fun i => s i) 436 = 0 := by simp [factor, Fin.tail, h]
theorem all_zero : ∀ (n : ℕ) (X : ℕ → F), folded n (fun _ => 0) X = X 0
  | 0, X => folded_zero _ X
  | n + 1, X => by rw [folded_succ]; exact (all_zero n _).trans (by simp [halve])
theorem shows_first (X Y : ℕ → Fp) :
    mean (lawWith (listed fun _ => 0) (real 9 X Y 436 (unif _)) 0) (fun r => ind (r.1.x = X 0)) = 1 := by
  have := (shows (n := 9) (p := 436) (fun _ => (0 : Fp)) (by norm_num) (coin_zero (fun _ => 0) rfl) X Y).1
  rwa [all_zero] at this

end Pingo.Folding.Witness
