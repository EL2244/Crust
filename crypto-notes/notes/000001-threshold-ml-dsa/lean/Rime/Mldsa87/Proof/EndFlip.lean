import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndFlipLazy
import Rime.Mldsa87.Proof.EndSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

theorem avg_tsum {α ι : Type} (p : PMF α) (F : ι → α → ℝ≥0∞) : avg p (fun a => ∑' L, F L a) = ∑' L, avg p (F L) := by
  unfold avg; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem avg_add' {α : Type} (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by
  unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
variable (f : X ρ T Cn ((Key × Mat) × State ρ T)) (hf : ∀ G G' : (z : Cell ρ T) → z.Ans Cn, fixed G f = fixed G' f)
  (hinv : ∀ G : (z : Cell ρ T) → z.Ans Cn, ∀ y ∈ (fixed G f).support, Inv O G y.2) (B : Caller ρ T)
theorem win_eq (w : Win) (E : Res ρ T → ℝ≥0∞)
    (h : ∀ (G : (z : Cell ρ T) → z.Ans Cn) o s, indB (Hop.eval G (ending O .plain w o s)) = E (Hop.eval G (close O o s))) :
    lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (play f (answer O .plain) (ending O .plain w) B) (fun _ => none) true =
      avg (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (plainQ O f B) fun _ => none) E := by
  have := countable_ans (ρ := ρ) (T := T) (Cn := Cn)
  rw [← avg_true]
  refine lazy_avg_eq (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) _ _ _ _ _ _ fun G => ?_
  unfold plainQ
  rw [cover_none, avg_play, avg_play]
  refine congrArg _ (funext fun y => congrArg (fun F => Hop.val _ F (B y.1) y.2) (funext fun a => funext fun s => ?_))
  rw [fixed_eval (g := G) (noDraw_ending O w a s), fixed_eval (g := G) (noDraw_close O a s), avg_pure, avg_pure]
  exact h G a s
include hinv in
theorem given_le : avg (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (plainQ O f B) fun _ => none) given ≤
    avg (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (plainQ O f B) fun _ => none) unset +
      ∑' L, avg (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (plainQ O f B) fun _ => none) (flipped L true) := by
  have := countable_ans (ρ := ρ) (T := T) (Cn := Cn)
  rw [← avg_tsum, ← avg_add']
  refine lazy_avg_le _ _ _ _ _ _ _ fun G => ?_
  unfold plainQ
  rw [cover_none, avg_play, avg_play]
  refine avg_le_avg fun y hy => val_le_rel (fun s t => s = t ∧ Inv O G s) ?_ ?_ _ _ _ ⟨rfl, hinv G y hy⟩
  · rintro a s _ ⟨rfl, inv⟩
    rw [fixed_eval (g := G) (noDraw_close O a s), avg_pure, avg_pure]
    exact split O G a s inv
  · rintro x s _ F F' ⟨rfl, inv⟩ le
    exact avg_le_avg fun r hr => le r.1 r.2 r.2 ⟨rfl, inv_keep O G x s inv r hr⟩
theorem avg_under {N m : ℕ} [Nonempty (Fin N)] (h : m ≤ N) :
    avg (unif (Fin N)) (fun c => if decide (c.val < m) then 1 else 0) = m / N := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, decide_eq_true_eq, ← Finset.mul_sum,
    Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right h]
  rw [ENNReal.div_eq_inv_mul]
theorem heads_rate (h : ρ.rate < 1) : avg (unif (Fin (2 ^ 128))) (fun c => if heads ρ c then 1 else 0) = .ofReal ρ.rate := by
  have le : ⌊2 ^ 128 / ρ.M⌋₊ ≤ 2 ^ 128 := by
    rw [Row.rate, div_lt_one (by positivity)] at h
    exact_mod_cast h.le
  refine (avg_under le).trans ?_
  rw [Row.rate, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
theorem tails_rate (h0 : 0 ≤ ρ.rate) (h : ρ.rate < 1) :
    avg (unif (Fin (2 ^ 128))) (fun c => if heads ρ c then 0 else 1) = .ofReal (1 - ρ.rate) := by
  have one : avg (unif (Fin (2 ^ 128))) (fun c => if heads ρ c then 0 else 1) + .ofReal ρ.rate = 1 := by
    rw [← heads_rate h, ← avg_add']
    refine Eq.trans (congrArg _ (funext fun c => ?_)) (avg_const (unif (Fin (2 ^ 128))) 1)
    split_ifs
    exacts [zero_add _, add_zero _]
  rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top one
include hf hinv in
theorem flip_core (h0 : 0 ≤ ρ.rate) (h : ρ.rate < 1) :
    (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (play f (answer O .plain) (ending O .plain .given) B) (fun _ => none) true).toReal ≤
      1 / (1 - ρ.rate) *
        (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (play f (answer O .plain) (ending O .plain .unset) B) (fun _ => none) true).toReal := by
  have top := PMF.apply_ne_top (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn))
    (play f (answer O .plain) (ending O .plain .unset) B) fun _ => none) true
  have top' := PMF.apply_ne_top (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn))
    (play f (answer O .plain) (ending O .plain .given) B) fun _ => none) true
  rw [win_eq O f B .unset unset fun G => ending_unset O G] at top ⊢
  rw [win_eq O f B .given given fun G => ending_given O G] at top' ⊢
  have split := given_le O f hinv B
  have turn := ENNReal.tsum_le_tsum fun L => flip_label O f hf B L
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, heads_rate h, tails_rate h0 h] at turn
  have down : ∑' L, avg (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (plainQ O f B) fun _ => none) (flipped L false) ≤
      avg (lazy (Cell.law (ρ := ρ) (T := T) (Cn := Cn)) (plainQ O f B) fun _ => none) unset := by
    rw [← avg_tsum]; exact avg_le_avg fun r _ => down_le r
  generalize avg _ given = P at *
  generalize avg _ unset = U at *
  have key : .ofReal (1 - ρ.rate) * P ≤ U :=
    calc _ ≤ .ofReal (1 - ρ.rate) * U + .ofReal ρ.rate * U := by
          refine (mul_le_mul' le_rfl split).trans ?_
          rw [mul_add]
          exact add_le_add le_rfl (turn.trans (mul_le_mul' le_rfl down))
      _ = U := by rw [← add_mul, ← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one, one_mul]
  have := ENNReal.toReal_mono top key
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith), mul_comm]
  exact this
end Rime.Mldsa87.Ideal.Flipping
namespace Rime.Mldsa87.Ideal
open Classical Shared.Games Shared.GamesRime Common Rime.Mldsa87.Ideal.Flipping
theorem flips (G : Given) : Flips := by
  intro ρ T Cn _ _ O B fine _ _ _
  obtain ⟨h0, h, -⟩ := (G.fig.1 ρ fine 2 le_rfl).grid
  have sam {β : Type} (g : (z : Cell ρ T) → z.Ans Cn) (q : PMF β) : fixed g (sample q : X ρ T Cn β) = q := PMF.bind_pure q
  unfold world
  rw [chance_on, chance_on]
  refine flip_core O _ (fun g g' => ?_) (fun g y hy => ?_) B h0.le h
  · simp only [fixed_bind, sam, fixed_pure]
  · simp only [fixed_bind, sam, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
    obtain ⟨i, -, t, -, rfl⟩ := hy
    exact ⟨fun _ _ e => (nomatch e), fun _ _ _ => rfl, fun _ _ _ _ e => nomatch e⟩
end Rime.Mldsa87.Ideal
