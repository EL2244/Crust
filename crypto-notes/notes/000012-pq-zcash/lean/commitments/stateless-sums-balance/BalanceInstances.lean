import TwoAnswerOpening
import Carrying
/-! The count behind Theorem 2(c), and instances and attacks for Theorem 2(a) at the sets of D.5. -/
open Finset Counting Ring256 ShortVectorCount
namespace OneMessageBalance

/-! ## The third quantity under δ -/
theorem card_chal {P : Params} (𝓒 : Finset R) (h : ∀ c ∈ 𝓒, P.Chal c) : #𝓒 ≤ Nat.choose 256 P.tc * 2 ^ P.tc := by
  classical
  have inj : Function.Injective coef := fun v w e => basis.repr.injective (Finsupp.ext fun i => congrFun e i)
  rw [← card_image_of_injective 𝓒 inj]
  refine (card_le_card (t := (powersetCard P.tc univ).biUnion fun S =>
    Fintype.piFinset fun i => if i ∈ S then {1, -1} else {0}) fun z hz => ?_).trans (card_biUnion_le.trans ?_)
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
    refine mem_biUnion.2 ⟨_, mem_powersetCard.2 ⟨subset_univ _, (h c hc).weight⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    have := abs_le.1 ((h c hc).ternary i)
    by_cases e : coef c i = 0 <;> simp [e]; omega
  · refine (sum_le_card_nsmul _ _ (2 ^ P.tc) fun S hS => ?_).trans (by simp)
    simp [Fintype.card_piFinset, apply_ite card, prod_ite_mem, (mem_powersetCard.1 hS).2]

/-- 2 |𝓒|² |𝓑₁| q₁^(-μ₁ d) ≤ 2^-149 -/
theorem third_quantity {P : Params} (hP : P ∈ sets) (𝓒 : Finset R) (h𝓒 : ∀ c ∈ 𝓒, P.Chal c) (p) :
    2 * (#𝓒 : ℝ) ^ 2 * #(box P.l₁ P.μ₁ P.u₁ P.s₁ P.e₁ p) / P.q₁ ^ (256 * P.μ₁) ≤ 1 / 2 ^ 149 := by
  obtain ⟨⟨-, r1⟩, -⟩ := radii (sets_check P hP)
  obtain ⟨-, y1, -, -, -, -, b⟩ := sets_check P hP
  have h1 : (#𝓒 : ℝ) ≤ (Nat.choose 256 P.tc * 2 ^ P.tc : ℕ) := by exact_mod_cast card_chal 𝓒 h𝓒
  have h2 := (card_box (l := P.l₁) (μ := P.μ₁) (h := p)).trans (main_le p r1 y1)
  have b' := (Rat.cast_le (K := ℝ)).2 b
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast,
    Rat.cast_ofNat] at b'
  refine le_trans ?_ (b'.trans (by norm_num))
  gcongr

/-- For every matrix, a uniform commitment C has a short opening of d C, for d = 1 or a difference of two challenges,
with probability at most 2^-150. -/
theorem no_short_opening {P : Params} (hP : P ∈ sets) (M : Mat P.q₁ P.μ₁ P.l₁) (𝓒 : Finset R) [Nonempty 𝓒]
    (h𝓒 : ∀ c ∈ 𝓒, P.Chal c) :
    prob (fun C : Fin P.μ₁ → Rq P.q₁ => ∃ d, (d = 1 ∨ ∃ c ∈ 𝓒, ∃ c' ∈ 𝓒, c ≠ c' ∧ d = c - c') ∧
      ∃ u s e, rms ![u] ≤ P.u₁ ∧ rms s ≤ P.s₁ ∧ rms e ≤ P.e₁ ∧ com M u s e = red P.q₁ d • C) ≤ 1 / 2 ^ 150 := by
  classical
  have hq := (q_prime P hP).1
  have : Finite (Rq P.q₁) := Nat.finite_of_card_ne_zero (by rw [card_Rq hq.ne_zero]; have := hq.pos; positivity)
  obtain ⟨⟨p1, -⟩, -⟩ := radii (sets_check P hP)
  obtain ⟨c₀', hc₀⟩ := ‹Nonempty 𝓒›
  let d := fun z : R × R => if z.1 = z.2 then 1 else z.1 - z.2
  let B := box P.l₁ P.μ₁ _ _ _ p1
  calc _ ≤ prob fun C => ∃ z ∈ (𝓒 ×ˢ 𝓒) ×ˢ B, ∀ i, LinearMap.toSpanSingleton (Rq P.q₁) _ (red P.q₁ (d z.1)) (C i)
        = com M (z.2.1 0) z.2.2.1 z.2.2.2 i := prob_mono fun C ⟨d', hd, u, s, e, h1, h2, h3, h4⟩ => by
        obtain ⟨z, hz, rfl⟩ : ∃ z ∈ 𝓒 ×ˢ 𝓒, d z = d' := by
          rcases hd with rfl | ⟨c, hc, c', hc', ne, rfl⟩
          exacts [⟨(c₀', c₀'), by simpa, by simp [d]⟩, ⟨(c, c'), by simp [hc, hc'], by simp [d, ne]⟩]
        exact ⟨(z, ![u], s, e), mem_product.2 ⟨hz, mem_box.2 ⟨h1, h2, h3⟩⟩, fun i => by simp [h4, mul_comm]⟩
    _ ≤ ∑ _z ∈ (𝓒 ×ˢ 𝓒) ×ˢ B, 1 / ((P.q₁ ^ 256 : ℕ) : ℝ) ^ P.μ₁ := by
        refine (prob_union _ _).trans (sum_le_sum fun z hz => prob_rows _ _ _ (pow_pos hq.pos _) ?_)
        obtain ⟨h1, h2⟩ := mem_product.1 (mem_product.1 hz).1
        have hu : IsUnit (red P.q₁ (d z.1)) := by
          simp only [d]; split_ifs with e
          exacts [by simp, (diff_invertible hP (h𝓒 _ h1) (h𝓒 _ h2) e).2]
        rw [← card_Rq hq.ne_zero]
        refine Nat.card_le_card_of_surjective Subtype.val fun y => ⟨⟨y, y * ↑hu.unit⁻¹, ?_⟩, rfl⟩
        simp [mul_assoc]
    _ ≤ _ := by
        have := third_quantity hP 𝓒 h𝓒 p1
        rw [sum_const, card_product, card_product, nsmul_eq_mul, mul_one_div, Nat.cast_pow, ← pow_mul, Nat.cast_mul,
          Nat.cast_mul, ← pow_two]
        rw [mul_assoc, mul_div_assoc] at this
        linarith

/-! ## Challenges, from the Rudin–Shapiro polynomials -/
noncomputable def RS (ζ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, 1)
  | k + 1 => ((RS ζ k).1 + ζ ^ 2 ^ k * (RS ζ k).2, (RS ζ k).1 - ζ ^ 2 ^ k * (RS ζ k).2)

theorem RS_le {ζ : ℂ} (h : ‖ζ‖ = 1) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (h2 : 2 ^ (k + 1) ≤ b ^ 2) : ‖(RS ζ k).1‖ ≤ b := by
  have : ‖(RS ζ k).1‖ ^ 2 + ‖(RS ζ k).2‖ ^ 2 = 2 ^ (k + 1) := by
    clear h2; induction k with
    | zero => norm_num [RS]
    | succ k ih => simp only [RS]; rw [parallelogram_law_with_norm ℝ, norm_mul, norm_pow, h, one_pow, one_mul, ih]; ring
  exact abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖(RS ζ k).2‖]) hb |>.2

def signs (t i : ℕ) : ℤ := if i < t then [1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1].getD i 0 else 0
noncomputable def chal (t : ℕ) : R := basis.equivFun.symm fun i => signs t i

theorem chal_ok : ∀ P ∈ sets, P.Chal (chal P.tc) := by
  have hc : ∀ t i, coef (chal t) i = signs t i := fun t i => congrFun (basis.equivFun.apply_symm_apply _) i
  have he : ∀ t ≤ 256, ∀ ζ h, ev ζ h (chal t) = ∑ i ∈ range t, (signs t i : ℂ) * ζ ^ i := fun t ht ζ h => by
    rw [ev_eq]; simp only [hc]
    rw [Fin.sum_univ_eq_sum_range fun i => (signs t i : ℂ) * ζ ^ i]
    exact (sum_subset (range_mono ht) fun i _ hi => by simp [signs, show ¬ i < t by simpa using hi]).symm
  have s : Spec (chal 24) (11.1 : ℚ) := fun ζ h => by
    have : ev ζ h (chal 24) = (RS ζ 4).1 + ζ ^ 16 * (RS ζ 3).1 := by
      rw [he _ (by norm_num)]; simp [sum_range_succ, signs, RS]; ring
    have h1 := RS_le (norm_root h) 4 (b := 6) (by norm_num) (by norm_num)
    have h2 := RS_le (norm_root h) 3 (b := 4) (by norm_num) (by norm_num)
    refine this ▸ (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_root h]; norm_num; linarith
  have l : Spec (chal 62) (18.1 : ℚ) := fun ζ h => by
    have : ev ζ h (chal 62) = (RS ζ 6).1 + (-1 * ζ ^ 62 + 1 * ζ ^ 63) := by
      rw [he _ (by norm_num)]; simp [sum_range_succ, signs, RS]; ring
    have h1 := RS_le (norm_root h) 6 (b := 12) (by norm_num) (by norm_num)
    refine this ▸ (norm_add_le _ _).trans ((add_le_add h1 (norm_add_le _ _)).trans ?_)
    simp [norm_root h]; norm_num
  have t : ∀ t ∈ [24, 62], (∀ i : Fin 256, |signs t i| ≤ 1) ∧ #{i : Fin 256 | signs t i ≠ 0} = t := by decide +kernel
  have t1 := t 24 (by simp); have t2 := t 62 (by simp)
  simp only [← hc] at t1 t2
  simp only [sets, List.mem_cons, List.not_mem_nil, or_false]
  rintro P (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨t1.1, t1.2, s⟩, ⟨t1.1, t1.2, s⟩, ⟨t1.1, t1.2, s⟩, ⟨t2.1, t2.2, l⟩, ⟨t2.1, t2.2, l⟩, ⟨t2.1, t2.2, l⟩]

theorem Params.Chal.x_mul {P : Params} {c : R} (h : P.Chal c) : P.Chal (x * c) := by
  refine ⟨fun i => ?_, ?_, fun ζ hζ => ?_⟩
  · rw [← sub_add_cancel i 1, coef_x_mul]; exact h.ternary _
  · rw [← h.weight]; symm
    exact card_equiv (Equiv.addRight 1) fun i => by simp [← abs_pos, coef_x_mul]
  · simpa [ev, norm_root hζ] using h.spec ζ hζ

/-- The rotations of that challenge are 512 challenges. -/
theorem many_chal {P : Params} (hP : P ∈ sets) : ∃ 𝓒 : Finset R, #𝓒 = 512 ∧ ∀ c ∈ 𝓒, P.Chal c := by
  classical
  have h := chal_ok P hP
  have h0 : chal P.tc ≠ 0 := fun e => by
    have := h.weight; have := (sets_check P hP).1.2.2.2.2.1; simp [e, coef] at *; omega
  refine ⟨(range 512).image (x ^ · * chal P.tc), ?_, fun c hc => ?_⟩
  · rw [card_image_of_injOn, card_range]
    intro i hi j hj e
    have := congrArg (ev _ (root_pow 0)) (mul_right_cancel₀ h0 e)
    exact ω_prim.pow_inj (by simpa using hi) (by simpa using hj) (by simpa [ev] using this)
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hc
    clear hc
    induction i with
    | zero => simpa using h
    | succ i ih => rw [pow_succ', mul_assoc]; exact ih.x_mul

/-! ## What the verifier accepts -/
theorem two_lt : #{x : Fin 2 | 0 < x} = 1 ∧ #{x : Fin 2 | 1 < x} = 0 := by decide
theorem rms_zero {ι : Type} [Fintype ι] : rms (0 : ι → R) = 0 := by simp [rms, len, nsq, coef]
theorem len_one : len ![(1 : R)] = 1 := by simp [len, nsq_one]
theorem rms_one : rms ![(1 : R)] ≤ 1 := by
  rw [rms, len_one]; exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by norm_num)) (by positivity)

/-- the bounds of (V1) to (V3) for each set, rounded down, as sets.py prints them -/
def printed : List (Fin 11 → ℚ) := [
  ![10499.66, 1786.62, 2482.75, 10969.20, 0.00, 122106.60, 95.47, 159.93, 49.77, 8.21, 29.87],
  ![10499.66, 1786.62, 2482.75, 21938.40, 139615.15, 343200.42, 95.47, 159.93, 49.77, 8.21, 29.87],
  ![10499.66, 1786.62, 2482.75, 42483.53, 301603.20, 1222951.28, 95.47, 159.93, 49.77, 8.21, 29.87],
  ![36902.13, 4758.48, 6412.38, 29792.96, 0.00, 509567.79, 226.54, 337.36, 99.07, 11.96, 31.08],
  ![36902.13, 4758.48, 6412.38, 59585.92, 632004.14, 1494268.97, 226.54, 337.36, 99.07, 11.96, 31.08],
  ![36902.13, 4758.48, 6412.38, 115387.64, 1365284.98, 5474656.94, 226.54, 337.36, 99.07, 11.96, 31.08]]

variable {P : Params} (M : Mat P.q₁ P.μ₁ P.l₁) (M' : Mat P.q₂ P.μ₂ P.l₂)

theorem printed_le {T} (h : (P, T) ∈ sets.zip printed) : ∀ i, (T i : ℝ) ≤ ![1.2 * P.γf * P.σ, 1.05 * P.σ, 1.05 * P.σe,
    1.2 * P.γκ * P.σ, 1.2 * P.γx * P.σ, 1.2 * P.wx, 1.11 * P.σo, 1.10 * P.σε, 1.32 * √2 * P.τx, 1.11 * √2 * P.τ',
    1.10 * P.σY] i := by
  have c := sets_check P (List.of_mem_zip h).1
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := squares c
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩, -⟩ := c
  have g2 : (0 : ℝ) < P.g₀ - 2 := sub_pos.2 (by exact_mod_cast h1)
  have k := (show ∀ z ∈ sets.zip printed, ∀ i, z.2 i ^ 2 ≤ ![1.2 ^ 2 * z.1.f2, 1.05 ^ 2 * z.1.σ2, 1.05 ^ 2 * z.1.σe2,
    1.2 ^ 2 * z.1.κ2, 1.2 ^ 2 * z.1.x2, 1.2 ^ 2 * z.1.w2, 1.11 ^ 2 * z.1.o2, 1.1 ^ 2 * z.1.σε2, 1.32 ^ 2 * (2 * z.1.τx2),
    1.11 ^ 2 * (2 * z.1.τ2), 1.1 ^ 2 * z.1.σY2] i by decide +kernel) _ h
  intro i
  have k := (Rat.cast_le (K := ℝ)).2 (k i)
  rw [Rat.cast_pow] at k
  fin_cases i <;> refine le_of_sq_le_sq (k.trans (le_of_eq ?_)) ?_ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> first
    | (simp only [Params.γf, Params.γκ, Params.γx, Params.σ, Params.σe, Params.σo, Params.σε, Params.σY, Params.T₀, Params.wx,
        Params.τx, Params.τ', Params.gl]; positivity)
    | (push_cast; simp only [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, mul_pow,
        Real.sq_sqrt (zero_le_two (α := ℝ))] <;> ring)

/-- Every response within the printed bounds passes (V1) and (V2), for the W and W_j that it determines. -/
theorem answerable_printed {T} (h : (P, T) ∈ sets.zip printed) {n} (c : R) (C) (cs) {zf zκ zr ze} {zx : Fin (n + 1) → R}
    {zρ : Fin (n + 1) → _} {zε : Fin (n + 1) → _} (hs : ∑ j, zx j = zf + P.g * zκ)
    (h1 : rms ![zf] ≤ T 0 ∧ rms zr ≤ T 1 ∧ rms ze ≤ T 2 ∧ rms ![zκ] ≤ T 3)
    (h2 : ∀ j, rms ![zx j] ≤ T (if j = Fin.last n then 5 else 4) ∧ rms (zρ j) ≤ T 6 ∧ rms (zε j) ≤ T 7) :
    Answerable P M M' ⟨C, com M zf zr ze - red P.q₁ c • C, cs, fun j => com M' (zx j) (zρ j) (zε j) - red P.q₂ c • cs j⟩ c := by
  have k := printed_le h
  refine ⟨zf, zκ, zr, ze, zx, zρ, zε, by simp, hs, h1.1.trans (k 0), h1.2.1.trans (k 1), h1.2.2.1.trans (k 2),
    h1.2.2.2.trans (k 3), fun j => ⟨by simp, (h2 j).1.trans ?_, (h2 j).2.1.trans (k 6), (h2 j).2.2.trans (k 7)⟩⟩
  split_ifs; exacts [k 5, k 4]

/-- Every opening within the printed bounds passes (V3). -/
theorem tested_printed {T} (h : (P, T) ∈ sets.zip printed) {X S Y} (h1 : rms ![X] ≤ T 8 ∧ rms S ≤ T 9 ∧ rms Y ≤ T 10) :
    Tested P M' (com M' X S Y) X :=
  ⟨S, Y, rfl, h1.1.trans (printed_le h 8), h1.2.1.trans (printed_le h 9), h1.2.2.trans (printed_le h 10)⟩

/-- the integer bounds on the squared norms in (V1) to (V3), as balance.cpp prints them -/
def integers : List (Fin 11 → ℕ) := [
  ![28222218374, 4902943642, 17358003017, 30802791890, 0, 3816965620865, 16336458, 65484123, 634235, 120822, 2284136],
  ![28222218374, 4902943642, 17358003017, 123211167560, 4990052286207, 30153352686963, 16336458, 65484123, 634235, 120822, 2284136],
  ![28222218374, 4902943642, 17358003017, 462041878352, 23286910668970, 382876122621325, 16336458, 65484123, 634235, 120822, 2284136],
  ![348612488186, 46373143237, 168422303196, 227230853147, 0, 66472790754100, 118251710, 407908293, 2512963, 329750, 3464223],
  ![348612488186, 46373143237, 168422303196, 908923412589, 102253883916362, 571606977300932, 118251710, 407908293, 2512963, 329750, 3464223],
  ![348612488186, 46373143237, 168422303196, 3408462797212, 477184791609692, 7672798369012602, 131390789, 378771987, 2512963, 366389, 3216779]]

/-- the bounds of (V1) to (V3) on root mean squares, and the number of ring elements under each -/
noncomputable def Params.limit (P : Params) : Fin 11 → ℝ := ![1.2 * P.γf * P.σ, 1.05 * P.σ, 1.05 * P.σe, 1.2 * P.γκ * P.σ,
  1.2 * P.γx * P.σ, 1.2 * P.wx, 1.11 * P.σo, 1.10 * P.σε, 1.32 * √2 * P.τx, 1.11 * √2 * P.τ', 1.10 * P.σY]
def Params.dim (P : Params) : Fin 11 → ℕ := ![1, P.l₁, P.μ₁, 1, 1, 1, P.l₂, P.μ₂, 1, P.l₂, P.μ₂]
def Params.limit2 (P : Params) : Fin 11 → ℚ := ![1.2 ^ 2 * P.f2, 1.05 ^ 2 * P.σ2, 1.05 ^ 2 * P.σe2, 1.2 ^ 2 * P.κ2, 1.2 ^ 2 * P.x2,
  1.2 ^ 2 * P.w2, 1.11 ^ 2 * P.o2, 1.1 ^ 2 * P.σε2, 1.32 ^ 2 * (2 * P.τx2), 1.11 ^ 2 * (2 * P.τ2), 1.1 ^ 2 * P.σY2]

theorem limit_sq (hP : P ∈ sets) (i) : 0 ≤ P.limit i ∧ P.limit i ^ 2 = P.limit2 i := by
  have c := sets_check P hP
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := squares c
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩, -⟩ := c
  have g2 : (0 : ℝ) < P.g₀ - 2 := sub_pos.2 (by exact_mod_cast h1)
  fin_cases i <;> refine ⟨?_, ?_⟩ <;>
    simp only [Params.limit, Params.limit2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> first
    | (simp only [Params.γf, Params.γκ, Params.γx, Params.σ, Params.σe, Params.σo, Params.σε, Params.σY, Params.T₀, Params.wx,
        Params.τx, Params.τ', Params.gl]; positivity)
    | (push_cast; simp only [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, mul_pow,
        Real.sq_sqrt (zero_le_two (α := ℝ))] <;> ring)

/-- A vector passes an integer test of the prototype exactly if it is within the bound of (V1) to (V3). -/
theorem integer_tests {b} (h : (P, b) ∈ sets.zip integers) (i) (v : Fin (P.dim i) → R) :
    ∑ j, nsq (v j) ≤ b i ↔ rms v ≤ P.limit i := by
  obtain ⟨k0, k1, k2⟩ := (show ∀ z ∈ sets.zip integers, ∀ i, 0 < z.1.dim i ∧ (z.2 i : ℚ) ≤ z.1.limit2 i * (256 * z.1.dim i) ∧
    z.1.limit2 i * (256 * z.1.dim i) < z.2 i + 1 by decide +kernel) _ h i
  obtain ⟨l0, l2⟩ := limit_sq (List.of_mem_zip h).1 i
  have d0 : (0 : ℝ) < 256 * P.dim i := by positivity
  have k1 : (b i : ℝ) ≤ P.limit2 i * (256 * P.dim i) := by exact_mod_cast k1
  have k2 : (P.limit2 i : ℝ) * (256 * P.dim i) < b i + 1 := by exact_mod_cast k2
  rw [rms, len, Fintype.card_fin, div_le_iff₀ (Real.sqrt_pos.2 d0), Real.sqrt_le_left (by positivity), mul_pow, l2, Real.sq_sqrt d0.le]
  refine ⟨fun s => le_trans (by exact_mod_cast s) k1, fun s => Int.lt_add_one_iff.1 ?_⟩
  exact_mod_cast s.trans_lt k2

theorem mem_printed (hP : P ∈ sets) : ∃ T, (P, T) ∈ sets.zip printed ∧ P.Γ * (P.βf / 16) ≤ T 0 ∧ P.Γ * 2 ≤ T 1 ∧
    P.Γ * 158 ≤ T 2 ∧ P.Γ * (P.βf / 16) ≤ T 5 ∧ P.βf / 16 + P.βf / 16 ≤ T 8 ∧ 1 ≤ T 8 ∧ 0 ≤ P.βf ∧ ∀ i, 0 ≤ T i := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ sets.zip printed, z.1 = P := by
    rwa [← List.map_fst_zip (l₁ := sets) (l₂ := printed) (by decide), List.mem_map] at hP
  exact ⟨z.2, hz, by clear hP; revert z; decide +kernel⟩

/-- the share of f for the partner in place p: all of it goes to the last one -/
noncomputable def share {n : ℕ} (f : R) (p : Fin (n + 1)) : R := if p = Fin.last n then f else 0

/-- The close of n + 2 parties with values v, whose early commitments have randomness r and noise e. Masks are zero. -/
noncomputable def honestClose {n : ℕ} (v : Fin (n + 2) → ℤ) (r : Fin (n + 2) → Fin P.l₁ → R) (e : Fin (n + 2) → Fin P.μ₁ → R) :
    Close P :=
  let f := fun i => rep P.g₀ P.a (v i)
  ⟨n, fun i => ⟨com M (f i) (r i) (e i), 0, fun p => com M' (share (f i) p) 0 0, 0⟩,
    fun i j => share (f i) (pos i j) + share (f j) (pos j i), ∑ i, v i, v⟩

/-- For every roster of at most K parties and all values in range, this close is accepted at all challenges. -/
theorem honest (hP : P ∈ sets) {n : ℕ} (hn : n + 2 ≤ P.K) {v : Fin (n + 2) → ℤ} (hv : ∀ i, |v i| ≤ 2 ^ 51) {r e}
    (hr : ∀ i, rms (r i) ≤ 2 ∧ rms (e i) ≤ 158) (c) (hc : ∀ i, P.Chal (c i)) :
    Accepts P M M' (honestClose M M' v r e) c := by
  obtain ⟨T, hT, t⟩ := mem_printed hP
  simp only [← Rat.cast_le (K := ℝ)] at t; push_cast at t
  obtain ⟨t0, t1, t2, t5, t8, -, hβ, t⟩ := t
  have z : rms ![(0 : R)] = 0 := by rw [show ![(0 : R)] = 0 by simp, rms_zero]
  have hf : ∀ i, rms ![rep P.g₀ P.a (v i)] ≤ P.βf / 16 := fun i => by rw [rms_single]; gcongr; exact (bound_F hP (hv i)).2
  have hs : ∀ i (p : Fin (n + 1)), rms ![share (rep P.g₀ P.a (v i)) p] ≤ P.βf / 16 := fun i p => by
    unfold share; split_ifs; exacts [hf i, by rw [z]; positivity]
  refine ⟨hn, fun i => ⟨hv i, _, _, _, (bound_F hP (hv i)).1, (bound_F hP (hv i)).2, (hr i).1, (hr i).2, rfl⟩, fun i => ?_,
    fun i j _ => ?_, ?_, ?_⟩
  · have := answerable_printed M M' hT (c i) (com M (rep P.g₀ P.a (v i)) (r i) (e i))
      (fun p => com M' (share (rep P.g₀ P.a (v i)) p) 0 0) (zf := c i * rep P.g₀ P.a (v i)) (zκ := 0) (zr := c i • r i)
      (ze := c i • e i) (zx := fun p : Fin (n + 1) => c i * share (rep P.g₀ P.a (v i)) p) (zρ := fun _ => c i • 0) (zε := fun _ => c i • 0)
      (by simp [share]) ⟨(one_mul' (hc i).spec (hf i)).trans t0, (rms_smul (hc i).spec (hr i).1).trans t1,
        (rms_smul (hc i).spec (hr i).2).trans t2, z ▸ t 3⟩ fun p => ⟨?_, by simpa [rms_zero] using t 6, by simpa [rms_zero] using t 7⟩
    · simp only [com_smul, sub_self] at this; exact this
    · unfold share; split_ifs; exacts [(one_mul' (hc i).spec (hf i)).trans t5, by simpa [z] using t 4]
  · have := tested_printed M' hT (X := share (rep P.g₀ P.a (v i)) (pos i j) - (0 - share (rep P.g₀ P.a (v j)) (pos j i)))
      (S := 0) (Y := 0) ⟨(one_sub (hs _ _) (one_sub z.le (hs _ _))).trans (by linarith), by simpa [rms_zero] using t 9,
        by simpa [rms_zero] using t 10⟩
    convert this using 1
    · funext k; simp [honestClose, com]; ring
    · simp [honestClose]
  · have h2 : |∑ i, v i| ≤ (n + 2 : ℕ) * 2 ^ 51 :=
      (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul univ _ _ fun i _ => hv i)
    have h3 : ((n + 2 : ℕ) : ℤ) ≤ 16 := by exact_mod_cast hn.trans (sets_check P hP).1.2.2.2.2.2.2.2.2.2.2
    show |∑ i, v i| < _
    omega
  · simp only [honestClose, map_add]
    refine (EdgesGiveSums.pair_sum univ fun i j : Fin (n + 2) => P.φ (share (rep P.g₀ P.a (v i)) (pos i j))).trans ?_
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_pos i fun p => P.φ (share (rep P.g₀ P.a (v i)) p), ← map_sum, ← (bound_F hP (hv i)).1]
    simp [share]

/-- Two parties with value 0 claim V = 1. The first builds its input for the challenge c. -/
noncomputable abbrev cheat (c : R) : Close P :=
  let f : Fin 2 → Fin P.μ₂ → Rq P.q₂ := ![com M' 1 0 0, 0]
  ⟨0, fun i => ⟨0, 0, fun _ => f i, fun _ => -(red P.q₂ c • f i)⟩, fun _ _ => 1, 1, fun _ => 0⟩

/-- The wrong total passes if the first party has the challenge that it expected. -/
theorem known_challenge (hP : P ∈ sets) (c : Fin 2 → R) : Accepts P M M' (cheat M' (c 0)) c := by
  obtain ⟨T, hT, t⟩ := mem_printed hP
  simp only [← Rat.cast_le (K := ℝ)] at t; push_cast at t
  obtain ⟨-, -, -, -, -, t8, hβ, t⟩ := t
  have z : rms ![(0 : R)] = 0 := by rw [show ![(0 : R)] = 0 by simp, rms_zero]
  have c0 : ∀ {q μ l} (M : Mat q μ l), com M 0 0 0 = 0 := fun M => by funext i; simp [com]
  refine ⟨(sets_check P hP).1.2.2.2.2.2.2.2.2.2.1, fun i => ⟨by simp [cheat], 0, 0, 0, by simp [cheat],
    by simpa [len, nsq, coef] using hβ, by simp [rms_zero], by simp [rms_zero], c0 M⟩, fun i => ?_, fun i j h => ?_,
    by norm_num [cheat], by simp [cheat, Fin.sum_univ_succ, sum_filter, two_lt]⟩
  · have := answerable_printed M M' hT (c i) 0 ((cheat M' (c 0)).I i).c (zf := 0) (zκ := 0) (zr := 0) (ze := 0) (zx := fun _ => 0)
      (zρ := fun _ => 0) (zε := fun _ => 0) (by simp) ⟨z ▸ t _, rms_zero.le.trans (t _), rms_zero.le.trans (t _), z ▸ t _⟩
      fun _ => ⟨z.le.trans (t _), rms_zero.le.trans (t _), rms_zero.le.trans (t _)⟩
    convert this using 1
    fin_cases i <;> simp [cheat, c0]
  · obtain ⟨rfl, rfl⟩ := (show ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 by decide) i j h
    simpa [cheat] using tested_printed M' hT (X := 1) (S := 0) (Y := 0)
      ⟨rms_one.trans t8, rms_zero.le.trans (t _), rms_zero.le.trans (t _)⟩

/-- So an adversary with no query wins the game of `balance` with probability at least 1/|𝓒|. -/
theorem guess (hP : P ∈ sets) (𝓒 : Finset R) [Nonempty 𝓒] :
    ∃ A : Mat P.q₂ P.μ₂ P.l₂ → Σ s : Close P, Fin (s.n + 2) → Input P 0,
      1 / (#𝓒 : ℝ) ≤ prob fun w : (Mat P.q₁ P.μ₁ P.l₁ × Mat P.q₂ P.μ₂ P.l₂) × (Input P 0 → 𝓒) =>
        Wins P w.1.1 w.1.2 (fun I => ⟨0, I⟩) w.2 (A w.1.2) := by
  classical
  have fin : ∀ q : ℕ, q.Prime → Finite (Rq q) := fun q hq =>
    Nat.finite_of_card_ne_zero (by rw [card_Rq hq.ne_zero]; have := hq.pos; positivity)
  have := fin _ (q_prime P hP).1
  have := fin _ (q_prime P hP).2
  have : Finite (Input P 0) := Finite.of_injective (fun I => (I.C, I.W, I.c, I.Wj)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by
    simpa using e
  have := Fintype.ofFinite (Input P 0)
  obtain ⟨c⟩ := ‹Nonempty 𝓒›
  refine ⟨fun M' => ⟨cheat M' c, (cheat M' c).I⟩, le_prob_snd fun w => ?_⟩
  rw [← Fintype.card_coe, ← prob_at (X := Input P 0) ((cheat w.2 c).I 0) c]
  refine prob_mono fun H h => ⟨fun _ => rfl, ?_, by simp [cheat]⟩
  have := known_challenge w.1 w.2 hP fun i => H ((cheat w.2 c).I i)
  rwa [h] at this

/-! ## Closed instances, for both sets at each K -/
theorem exists_of_prob_lt {Ω : Type} [Finite Ω] [Nonempty Ω] {E : Ω → Prop} (h : prob (fun w => ¬ E w) < 1) : ∃ w, E w := by
  by_contra n
  rw [prob, Nat.card_congr (Equiv.subtypeUnivEquiv fun w e => n ⟨w, e⟩), div_self (by exact_mod_cast Nat.card_pos.ne')] at h
  exact lt_irrefl _ h

theorem chal_met (k : Fin sets.length) : sets[k].Chal (chal sets[k].tc) := chal_ok _ (List.getElem_mem _)

/-- Two parties with values 10 and -7 close honestly to 3, for all matrices. -/
theorem honest_met (k : Fin sets.length) (M : Mat sets[k].q₁ sets[k].μ₁ sets[k].l₁)
    (M' : Mat sets[k].q₂ sets[k].μ₂ sets[k].l₂) :
    Accepts sets[k] M M' (honestClose M M' (n := 0) ![10, -7] 0 0) fun _ => chal sets[k].tc :=
  have hP : sets[k] ∈ sets := List.getElem_mem _
  honest M M' hP (sets_check _ hP).1.2.2.2.2.2.2.2.2.2.1 (by decide) (fun _ => by simp [rms_zero]) _ fun _ => chal_met k

/-- The hypotheses of `balance_core` hold together. -/
theorem core_met (k : Fin sets.length) : let P := sets[k]
    ∃ (M : Mat P.q₁ P.μ₁ P.l₁) (M' : Mat P.q₂ P.μ₂ P.l₂) (s : Close P) (c : Fin (s.n + 2) → R), P ∈ sets ∧
      Binds M P.u₁ P.s₁ P.e₁ ∧ Binds M' P.u₂ P.s₂ P.e₂ ∧ (∀ i, P.Chal (c i)) ∧ Accepts P M M' s c ∧ s.V ≠ ∑ i, s.v i := by
  intro P
  have hP : P ∈ sets := List.getElem_mem _
  have fin : ∀ q : ℕ, q.Prime → Finite (Rq q) := fun q hq =>
    Nat.finite_of_card_ne_zero (by rw [card_Rq hq.ne_zero]; have := hq.pos; positivity)
  have := fin _ (q_prime P hP).1
  have := fin _ (q_prime P hP).2
  obtain ⟨M, hM⟩ := exists_of_prob_lt ((binds_sets hP).1.trans_lt (by norm_num))
  obtain ⟨M', hM'⟩ := exists_of_prob_lt ((binds_sets hP).2.trans_lt (by norm_num))
  exact ⟨M, M', cheat M' (chal P.tc), fun _ => chal P.tc, hP, hM, hM', fun _ => chal_met k,
    known_challenge M M' hP fun _ => chal P.tc, by simp [cheat]⟩

/-- The hypotheses of `balance` hold together. With 512 challenges, the adversary that guesses wins with probability
between 1/512 and the bound. -/
theorem balance_met (k : Fin sets.length) : let P := sets[k]
    ∃ 𝓒 : Finset R, #𝓒 = 512 ∧ (∀ c ∈ 𝓒, P.Chal c) ∧ Finite (Input P 0) ∧
      ∃ A : Mat P.q₁ P.μ₁ P.l₁ → Mat P.q₂ P.μ₂ P.l₂ → Alg (Input P 0) 𝓒 (Σ s : Close P, Fin (s.n + 2) → Input P 0) 0,
        let p := prob fun w : (Mat P.q₁ P.μ₁ P.l₁ × Mat P.q₂ P.μ₂ P.l₂) × (Input P 0 → 𝓒) =>
          Wins P w.1.1 w.1.2 (fun I => ⟨0, I⟩) w.2 ((A w.1.1 w.1.2).run w.2)
        1 / 512 ≤ p ∧ p ≤ 2 / 2 ^ 149 + P.K / 512 := by
  intro P
  have hP : P ∈ sets := List.getElem_mem _
  have fin : ∀ q : ℕ, q.Prime → Finite (Rq q) := fun q hq =>
    Nat.finite_of_card_ne_zero (by rw [card_Rq hq.ne_zero]; have := hq.pos; positivity)
  have := fin _ (q_prime P hP).1
  have := fin _ (q_prime P hP).2
  have f : Finite (Input P 0) := Finite.of_injective (fun I => (I.C, I.W, I.c, I.Wj)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by
    simpa using e
  obtain ⟨𝓒, h, h𝓒⟩ := many_chal hP
  have : Nonempty 𝓒 := (card_pos.1 (by omega)).to_subtype
  obtain ⟨A, hA⟩ := guess hP 𝓒
  have b := balance hP 𝓒 h𝓒 (fun I => ⟨0, I⟩) fun _ M' => Alg.out (n := 0) (A M')
  rw [h] at hA b
  exact ⟨𝓒, h, h𝓒, f, fun _ M' => .out (A M'), hA, b.trans (le_of_eq (by norm_num))⟩
end OneMessageBalance
#print axioms OneMessageBalance.third_quantity
#print axioms OneMessageBalance.no_short_opening
#print axioms OneMessageBalance.many_chal
#print axioms OneMessageBalance.answerable_printed
#print axioms OneMessageBalance.tested_printed
#print axioms OneMessageBalance.integer_tests
#print axioms OneMessageBalance.honest
#print axioms OneMessageBalance.known_challenge
#print axioms OneMessageBalance.guess
#print axioms OneMessageBalance.chal_met
#print axioms OneMessageBalance.honest_met
#print axioms OneMessageBalance.core_met
#print axioms OneMessageBalance.balance_met
