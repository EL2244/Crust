import Mathlib
import WalkLemma
open Finset Real
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Join
open Walk Classical
variable (q : ℕ) [NeZero q] (l t : ℕ) [NeZero l]
abbrev M (q a b : ℕ) := Matrix (Fin a) (Fin b) (ZMod q)
/-- the world after the first hop and before rh is drawn; μ = sub-probability; v0 = (A*, valid_i), v1 = (A*, valid_(i+1)) -/
structure World where
  n : ℕ
  μ : Fin n → ℝ
  μ0 : ∀ ω, 0 ≤ μ ω
  μ1 : ∑ ω, μ ω ≤ 1
  v0 : Fin n → Prop
  v1 : Fin n → Prop
  e0 : Fin n → M q (14 * l) l
  y : Fin n → M q (14 * l) l
  η : Fin n → M q (t + 1) l
variable {q l t}
noncomputable def World.lo (W : World q l t) (r : ℝ) : ℝ := ∑ ω, W.μ ω * if W.v0 ω then gq q l r (W.e0 ω) else 0
noncomputable def World.hi (W : World q l t) (r : ℝ) : ℝ :=
  ∑ ω, W.μ ω * if W.v1 ω then av fun ρ : Fin (14 * l) → Fin (t + 1) → Coin => gq q l r (W.y ω + cm q ρ * W.η ω) else 0
/-- Pr F*; row 0 of η is x's -/
noncomputable def World.F (W : World q l t) (R B : ℝ) : ℝ :=
  ∑ ω, W.μ ω * if W.v1 ω ∧ (∀ c, nrm (W.η ω 0 c) ≤ R) ∧ ¬ (W.v0 ω ∧ Box q B (W.e0 ω - W.y ω)) then 1 else 0
theorem gq01 {u : ℕ} (r : ℝ) (y : M q u l) : 0 ≤ gq q l r y ∧ gq q l r y ≤ 1 :=
  ⟨le_inf' _ _ fun _ _ => le_min zero_le_one (by positivity), (inf'_le _ (mem_univ 0)).trans (min_le_left _ _)⟩
theorem box_col {u : ℕ} {B : ℝ} {p : M q u l} (h : Box q B p) (c) : ∑ j, nrm (p j c) ^ 2 ≤ (√u * B)^2 := by
  rw [mul_pow, sq_sqrt (by positivity)]
  exact (sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (h j c) 2).trans (by simp)
theorem su : 0 < √((14 * l : ℕ) : ℝ) := sqrt_pos.2 (by have := NeZero.pos l; positivity)

theorem join_hi_lo (W : World q l t) (r R B : ℝ) (hr : 0 < r) (hB : 0 < B) (hR : 4 * r ≤ R) (hq : 8 * ((t + 1 : ℕ) : ℝ) * R ≤ q) :
    W.hi r ≤ W.lo (r + √((14 * l : ℕ) : ℝ) * B) + 2 * (1/2)^l + W.F R B := by
  have e : (0:ℝ) < (1/2)^l := by positivity
  have : ∑ ω, W.μ ω * (2 * (1/2)^l) ≤ 2 * (1/2)^l := by rw [← sum_mul]; nlinarith [W.μ1]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl this) le_rfl)
  simp only [World.hi, World.lo, World.F, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (W.μ0 ω)
  obtain ⟨w1, w2, w4⟩ := walk_matrix_form q l (t + 1) (by omega) r R hr hR hq (W.y ω) (W.η ω)
  have g0 := (gq01 (r + √((14 * l : ℕ) : ℝ) * B) (W.e0 ω)).1
  have a1 : (av fun ρ : Fin (14 * l) → Fin (t + 1) → Coin => gq q l r (W.y ω + cm q ρ * W.η ω)) ≤ 1 :=
    (av_mono fun _ => (gq01 _ _).2).trans (av_const 1).le
  by_cases b : Box q R (W.η ω)
  · by_cases c : W.v0 ω ∧ Box q B (W.e0 ω - W.y ω)
    · have := (w4 _ _ (mul_pos su hB) (box_col c.2)).1
      rw [add_sub_cancel] at this
      have := w1 b
      rw [if_pos c.1]; split_ifs <;> linarith
    · by_cases v : W.v1 ω
      · rw [if_pos v, if_pos (show W.v1 ω ∧ _ from ⟨v, b 0, c⟩)]; split_ifs <;> linarith
      · rw [if_neg v]; split_ifs <;> linarith
  · have := w2 b
    split_ifs <;> linarith

/-- **The oracle-free recursion, hops as hypotheses**, parameters: u = 14 lam, u' = lam, t^ = t+1, r_i = (Wb+2-i)√u B, R = 4 r_1, q ≥ 16 t^(R+B).
p i = E Phi_i; elo bounds lo of world i by p i, ehi bounds p (i+1) by hi of world i, f ≥ Pr F*, e = the two end hops. Top = world Wb+1 (v1 = A*, v0 = A* and valid), Bot = world 1 (v0 implies Extract succeeds). -/
theorem mainHops (Wb : ℕ) (B : ℝ) (hB : 0 < B) (r : ℕ → ℝ) (hr : ∀ i, r i = (Wb + 2 - i) * (√((14 * l : ℕ) : ℝ) * B))
    (hq : 16 * ((t + 1 : ℕ) : ℝ) * (4 * r 1 + B) ≤ q) (p : ℕ → ℝ) (W : ℕ → World q l t) (elo ehi f e A good : ℝ)
    (Hlo : ∀ i, 1 ≤ i → i ≤ Wb → (W i).lo (r i) ≤ p i + elo) (Hhi : ∀ i, 1 ≤ i → i ≤ Wb → p (i+1) ≤ (W i).hi (r (i+1)) + ehi)
    (hFbound : ∀ i, 1 ≤ i → i ≤ Wb → (W i).F (4 * r 1) B ≤ f)
    (Top Bot : World q l t) (top : p (Wb+1) = Top.lo (r (Wb+1))) (hT : ∀ ω, Top.v1 ω → Top.v0 ω ∧ Box q B (Top.e0 ω))
    (hA : A ≤ (∑ ω, Top.μ ω * if Top.v1 ω then 1 else 0) + e)
    (bot : p 1 = Bot.lo (r 1)) (hG : (∑ ω, Bot.μ ω * if Bot.v0 ω then 1 else 0) ≤ good) :
    A - good ≤ Wb * (elo + ehi + f + 2 * (1/2)^l) + e := by
  have s := mul_pos (su (l := l)) hB
  have t1 : (1:ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
  have w0 : (0:ℝ) ≤ Wb := by positivity
  have r1 : 0 < r 1 := by rw [hr]; push_cast at *; nlinarith
  have hq' : 8 * ((t + 1 : ℕ) : ℝ) * (4 * r 1) ≤ q := by nlinarith
  have ch : ∀ i ≤ Wb, p (i+1) ≤ p 1 + i * (elo + ehi + f + 2 * (1/2)^l) := fun i hi => by
    induction i with
    | zero => simp
    | succ i ih =>
      have i1 : ((i:ℝ) + 1) ≤ Wb := by exact_mod_cast hi
      have i0 : (0:ℝ) ≤ i := by positivity
      have a := join_hi_lo (W (i+1)) (r (i+1+1)) (4 * r 1) B (by rw [hr]; push_cast at *; nlinarith) hB
        (by rw [hr, hr]; push_cast at *; nlinarith) hq'
      rw [show r (i+1+1) + √((14 * l : ℕ) : ℝ) * B = r (i+1) by rw [hr, hr]; push_cast; ring] at a
      have := ih (by omega); have := Hlo (i+1) (by omega) hi; have := Hhi (i+1) (by omega) hi; have := hFbound (i+1) (by omega) hi
      push_cast; linarith
  have a : (∑ ω, Top.μ ω * if Top.v1 ω then 1 else 0) ≤ p (Wb+1) := by
    rw [top, show r (Wb+1) = √((14 * l : ℕ) : ℝ) * B by rw [hr]; push_cast; ring]
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (Top.μ0 ω)
    by_cases v : Top.v1 ω
    · rw [if_pos v, if_pos (hT ω v).1,
        ((walk_matrix_form q l (t + 1) (by omega) (r 1) _ r1 le_rfl hq' (Top.y ω) (Top.η ω)).2.2 _ _ s (box_col (hT ω v).2)).2]
    · rw [if_neg v]; split_ifs; exacts [(gq01 _ _).1, le_rfl]
  have b : p 1 ≤ good := by
    refine le_trans ?_ hG
    rw [bot]; refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (Bot.μ0 ω)
    split_ifs; exacts [(gq01 _ _).2, le_rfl]
  linarith [ch Wb le_rfl]

/-- the hypothesis on half: floor(q/2) has centred size ≥ (q-1)/2. -/
theorem half_norm : (q:ℝ) / 2 - 1/2 ≤ ‖emb q ((q / 2 : ℕ) : ZMod q)‖ := by
  rw [norm_emb, nrm, ZMod.valMinAbs_natCast_of_le_half le_rfl]
  have : q ≤ 2 * (q / 2) + 1 := by omega
  have h : (q:ℝ) ≤ 2 * ((q / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
  rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; linarith
end Join
#print axioms Join.mainHops
#print axioms Join.half_norm
