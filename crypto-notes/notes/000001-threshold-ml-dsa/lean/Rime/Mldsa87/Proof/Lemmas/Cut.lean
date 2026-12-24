import Rime.Mldsa87.Proof.Lemmas.Open
open Rime.Lemmas.Hybrids
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Function
open scoped ENNReal
open Rime.Lemmas.Hybrids (cond)
open Rime.Lemmas.GaussianHints (Within)
open Rime.Lemmas.OneRound.Tok (unif bias mix mix_apply)
open Rime.Constants (bind_pair_apply map_inj_apply)
variable {α β : Type}

theorem mix_bind (p : ℝ) (μ ν : PMF α) (g : α → PMF β) : (mix p μ ν).bind g = mix p (μ.bind g) (ν.bind g) :=
  Tokens.mix_bind p μ ν g
theorem firstOf_fails {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (π : PMF α) (k : ℕ) : firstOf (fails a π) k = fails (a ^ k) π := by
  induction k with
  | zero => exact option_ext fun x => by rw [fails_some (by simp) (by simp)]; simp [firstOf]
  | succ k ih =>
    have p0 := pow_nonneg h0 k
    have p1 : a ^ k ≤ 1 := pow_le_one₀ h0 h1
    have e : firstOf (fails a π) (k + 1) = mix a (fails (a ^ k) π) (π.map some) := by
      rw [firstOf, ih]
      conv_lhs => rw [fails, mix_bind, PMF.pure_bind, PMF.bind_map]
      rfl
    refine option_ext fun x => ?_
    rw [e, mix_apply h0 h1, fails_some p0 p1, fails_some (pow_nonneg h0 _) (pow_le_one₀ h0 h1),
      map_inj_apply (Option.some_injective _), ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul h0,
      ← ENNReal.ofReal_add (mul_nonneg h0 (by linarith)) (by linarith)]
    congr 2; ring

theorem tries_le {s s' l : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (h0' : 0 ≤ s') (h1' : s' ≤ 1) (hl : 1 ≤ l) (h : s ≤ l * s') (k : ℕ) :
    1 - (1 - s) ^ k ≤ l * (1 - (1 - s') ^ k) := by
  have g (x : ℝ) : 1 - (1 - x) ^ k = x * ∑ i ∈ Finset.range k, (1 - x) ^ i := by
    have := mul_neg_geom_sum (1 - x) k
    rw [← this]; ring
  rcases le_total s s' with c | c
  · have a : (1 - s') ^ k ≤ (1 - s) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have b : (1 - s') ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  · rw [g, g, ← mul_assoc]
    exact mul_le_mul h (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) (by linarith) i)
      (Finset.sum_nonneg fun i _ => pow_nonneg (by linarith) i) (h0.trans h)

theorem near_rate {s s₀ ep : ℝ} (s0 : 0 ≤ s₀) (up : s ≤ Real.exp ep * s₀) (lo : s₀ ≤ Real.exp ep * s)
    (hs : s₀ ≤ 15 / 16) (he : 0 ≤ ep) (ep1 : ep ≤ 1 / 32) :
    1 - s ≤ (1 - s₀) * (1 + 16 * ep) ∧ (1 - s₀) * (1 - 16 * ep) ≤ 1 - s := by
  have l1 : 0 ≤ Real.exp ep - 1 := sub_nonneg.2 (Real.one_le_exp he)
  have ex : Real.exp ep - 1 ≤ 33 / 32 * ep := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ep) (by rw [abs_of_nonneg he]; linarith))).2
    nlinarith
  have gap : s₀ * (Real.exp ep - 1) ≤ 16 * ep * (1 - s₀) := by
    have a := mul_le_mul_of_nonneg_left ex s0
    have b := mul_le_mul_of_nonneg_left hs he
    nlinarith
  have : s₀ - s ≤ s₀ * (Real.exp ep - 1) := by
    rcases le_total s₀ s with h | h
    · linarith [mul_nonneg s0 l1]
    · linarith [mul_le_mul_of_nonneg_right h l1]
  constructor <;> linarith
theorem fail_rate {q q₀ r φ t x E : ℝ} (r0 : 0 ≤ r) (φ0 : 0 ≤ φ) (rq : r * q₀ ≤ φ) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2)
    (x1 : 1 ≤ x) (c1 : q ≤ q₀ * x) (c2 : q₀ * (1 - t) ≤ q) (e1 : x ≤ E) (e4 : 1 + 4 * t ≤ E) :
    φ + r * (q - q₀) ≤ E * φ ∧ φ ≤ E * (φ + r * (q - q₀)) := by
  constructor
  · have a := mul_le_mul_of_nonneg_left c1 r0
    have b := mul_le_mul_of_nonneg_right rq (sub_nonneg.2 x1)
    have c := mul_le_mul_of_nonneg_right e1 φ0
    linarith
  · have m : φ * (1 - t) ≤ φ + r * (q - q₀) := by
      linarith [mul_le_mul_of_nonneg_left c2 r0, mul_le_mul_of_nonneg_right rq t0]
    calc φ ≤ (1 + 4 * t) * (φ * (1 - t)) := by
          linarith [mul_nonneg φ0 (mul_nonneg t0 (by linarith : 0 ≤ 3 - 4 * t))]
      _ ≤ E * (φ + r * (q - q₀)) := mul_le_mul e4 m (mul_nonneg φ0 (by linarith)) (by linarith)

theorem cut_numbers {s s₀ φ ep : ℝ} {k : ℕ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (up : s ≤ Real.exp ep * s₀)
    (lo : s₀ ≤ Real.exp ep * s) (hs : s₀ ≤ 15 / 16) (hq : (1 - s₀) ^ k ≤ φ) (hφ : φ ≤ 1 / 2) (he : 0 ≤ ep)
    (hk : 32 * k * ep ≤ 1) :
    let q := (1 - s) ^ k; let c := 1 - (1 - φ) / (1 - (1 - s₀) ^ k); let E := Real.exp (ep * (1 + 64 * k))
    0 ≤ φ ∧ 0 ≤ c ∧ c ≤ 1 ∧ Real.exp ep * Real.exp ep ≤ E ∧ (1 - q) * (1 - c) ≤ Real.exp ep * (1 - φ) ∧
      1 - φ ≤ Real.exp ep * ((1 - q) * (1 - c)) ∧ q + (1 - q) * c ≤ E * φ ∧ φ ≤ E * (q + (1 - q) * c) := by
  intro q c E
  have l1 : 1 ≤ Real.exp ep := Real.one_le_exp he
  have s0 : 0 ≤ s₀ := by
    by_contra h
    have := mul_neg_of_pos_of_neg (Real.exp_pos ep) (not_le.1 h)
    linarith
  have k1 : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · norm_num at hq; linarith
    · exact_mod_cast h
  set q₀ := (1 - s₀) ^ k with hq₀
  have q0 : 0 ≤ q₀ := pow_nonneg (by linarith) k
  have d0 : 0 < 1 - q₀ := by linarith
  set r := (1 - φ) / (1 - q₀) with hr
  have r0 : 0 ≤ r := div_nonneg (by linarith) d0.le
  have r1 : r ≤ 1 := (div_le_one d0).2 (by linarith)
  have rd : r * (1 - q₀) = 1 - φ := div_mul_cancel₀ _ d0.ne'
  have hc : 1 - c = r := by simp only [c]; ring
  have a1 : 1 - q ≤ Real.exp ep * (1 - q₀) := tries_le h0 h1 s0 (by linarith) l1 up k
  have a2 : 1 - q₀ ≤ Real.exp ep * (1 - q) := tries_le s0 (by linarith) h0 h1 l1 lo k
  have ke : ep ≤ k * ep := le_mul_of_one_le_left he k1
  have ep1 : ep ≤ 1 / 32 := by linarith
  obtain ⟨b1, b2⟩ := near_rate s0 up lo hs he ep1
  set t := 16 * k * ep with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 / 2 := by linarith
  have c1 : q ≤ q₀ * Real.exp t := by
    calc q ≤ ((1 - s₀) * (1 + 16 * ep)) ^ k := pow_le_pow_left₀ (by linarith) b1 k
      _ = q₀ * (1 + 16 * ep) ^ k := mul_pow _ _ _
      _ ≤ q₀ * Real.exp (16 * ep) ^ k := by
        gcongr; linarith [Real.add_one_le_exp (16 * ep)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring
  have c2 : q₀ * (1 - t) ≤ q := by
    calc q₀ * (1 - t) ≤ q₀ * (1 - 16 * ep) ^ k := by
          have := one_add_mul_le_pow (a := -(16 * ep)) (by linarith) k
          refine mul_le_mul_of_nonneg_left ?_ q0
          rw [sub_eq_add_neg 1 (16 * ep)]; linarith
      _ = ((1 - s₀) * (1 - 16 * ep)) ^ k := (mul_pow _ _ _).symm
      _ ≤ q := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) b2 k
  have hB : q + (1 - q) * c = φ + r * (q - q₀) := by
    have : c = 1 - r := by linarith
    rw [this]; linarith
  have et : 1 ≤ Real.exp t := Real.one_le_exp t0
  have e1 : Real.exp t ≤ E := Real.exp_le_exp.2 (by linarith)
  have e4 : 1 + 4 * t ≤ E := (by linarith [Real.add_one_le_exp (4 * t)] : 1 + 4 * t ≤ Real.exp (4 * t)).trans
    (Real.exp_le_exp.2 (by linarith))
  have φ0 : 0 ≤ φ := q0.trans hq
  have rq : r * q₀ ≤ φ := (mul_le_of_le_one_left q0 r1).trans hq
  have last := fail_rate r0 φ0 rq t0 t1 et c1 c2 e1 e4
  refine ⟨φ0, by linarith, by linarith, ?_, ?_, ?_, hB ▸ last.1, hB ▸ last.2⟩
  · rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  · rw [hc, ← rd]; linarith [mul_le_mul_of_nonneg_right a1 r0]
  · rw [hc, ← rd]; linarith [mul_le_mul_of_nonneg_right a2 r0]

theorem cuts : Cuts := by
  intro U Ω _ _ t π ν s s₀ φ ep k h0 ht hν up lo hs hq hφ he hk
  have h1 : s ≤ 1 := by
    rw [← ENNReal.ofReal_le_one]
    calc ENNReal.ofReal s = ∑' x, t (some x) := by simp only [ht, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      _ ≤ ∑' o, t o := ENNReal.tsum_comp_le_tsum_of_injective (Option.some_injective _) t
      _ = 1 := t.tsum_coe
  obtain ⟨φ0, c0, c1, hE, a1, a2, b1, b2⟩ := cut_numbers h0 h1 up lo hs hq hφ he hk
  have φ1 : φ ≤ 1 := by linarith
  have q0 : 0 ≤ (1 - s) ^ k := pow_nonneg (by linarith) k
  have q1 : (1 - s) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have et : t = fails (1 - s) π := option_ext fun x => by rw [ht, fails_some (by linarith) (by linarith), sub_sub_cancel]
  set q := (1 - s) ^ k
  set c := 1 - (1 - φ) / (1 - (1 - s₀) ^ k)
  have ec : cut t ν s₀ φ k = mix q (ν.map (·, none)) (mix c (ν.map (·, none)) (π.map fun x => (x.1, some x.2))) := by
    rw [cut, et, firstOf_fails (by linarith) (by linarith), fails, mix_bind, PMF.pure_bind, PMF.bind_map]
    congr 1
    · exact (congrArg _ (funext fun b => by cases b <;> rfl)).trans (PMF.bind_const _ _)
    · simp only [Function.comp_def]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun b => ?_)
      cases b
      · rfl
      · exact PMF.bind_const _ _
  have eg : (ν.bind fun u => mix φ (PMF.pure (u, none)) ((Hybrids.cond π (·.1 = u)).map fun x => (u, some x.2))) =
      ν.bind fun u => (fails φ ((Hybrids.cond π (·.1 = u)).map Prod.snd)).map (u, ·) := by
    refine congrArg _ (funext fun u => ?_)
    rw [fails, mix_map, PMF.pure_map, PMF.map_comp, PMF.map_comp]; rfl
  have i1 : Injective fun u : U => (u, (none : Option Ω)) := fun _ _ h => congrArg Prod.fst h
  have i2 : Injective fun x : U × Ω => (x.1, some x.2) := fun _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (Option.some.inj (Prod.mk.inj h).2)
  have lift {a b : ℝ} (h : a ≤ b) : ENNReal.ofReal a ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal h
  rintro ⟨u, o⟩
  rw [ec, eg, bind_pair_apply, mix_apply q0 q1, mix_apply c0 c1]
  cases o with
  | none =>
    have z : (π.map fun x => (x.1, some x.2)) (u, none) = 0 := by rw [PMF.map_apply]; simp
    rw [map_inj_apply i1, z, mul_zero, add_zero, fails_none φ0 φ1, ← mul_assoc, ← add_mul,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add q0 (mul_nonneg (by linarith) c0), mul_comm (ν u), expo,
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ⟨by gcongr, by gcongr⟩
  | some r =>
    have z : (ν.map fun u => (u, (none : Option Ω))) (u, some r) = 0 := by rw [PMF.map_apply]; simp
    have hZ : π.map Prod.fst u = share π (·.1 = u) := by
      rw [PMF.map_apply]; exact tsum_congr fun x => by simp only [eq_comm]
    have hm := hν u
    have ha : π (u, r) ≤ share π (·.1 = u) := by simpa using le_share π (·.1 = u) (u, r)
    rw [hZ] at hm
    rw [z, mul_zero, mul_zero, zero_add, zero_add, map_inj_apply i2 π (u, r), fails_some φ0 φ1, ← mul_assoc,
      ← ENNReal.ofReal_mul (by linarith)]
    set Z := share π (·.1 = u)
    by_cases h : Z = 0
    · have n0 : ν u = 0 := le_antisymm (by simpa [h] using hm.2) zero_le
      have p0 : π (u, r) = 0 := le_antisymm (ha.trans h.le) zero_le
      simp [n0, p0]
    · have hc : Z⁻¹ * Z = 1 := ENNReal.inv_mul_cancel h (ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one _ _))
      have v : (Hybrids.cond π (·.1 = u)).map Prod.snd r = π (u, r) * Z⁻¹ := by
        rw [PMF.map_apply, tsum_eq_single (u, r)]
        · simp [cond_apply h, Z]
        · rintro ⟨u', r'⟩ hx
          by_cases e : u' = u
          · subst e; exact if_neg fun e' => hx (by simp [show r = r' from e'])
          · simp [cond_apply h, e]
      have two : expo ep * expo ep ≤ expo (ep * (1 + 64 * k)) := by
        rw [expo, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; exact lift hE
      have a1' : ENNReal.ofReal ((1 - q) * (1 - c)) ≤ expo ep * ENNReal.ofReal (1 - φ) := by
        rw [expo, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; exact lift a1
      have a2' : ENNReal.ofReal (1 - φ) ≤ expo ep * ENNReal.ofReal ((1 - q) * (1 - c)) := by
        rw [expo, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; exact lift a2
      rw [v]
      constructor
      · calc _ = ENNReal.ofReal ((1 - q) * (1 - c)) * (π (u, r) * Z⁻¹) * Z := by
              rw [mul_assoc, mul_assoc, hc, mul_one]
          _ ≤ expo ep * ENNReal.ofReal (1 - φ) * (π (u, r) * Z⁻¹) * (expo ep * ν u) := by gcongr; exact hm.1
          _ = expo ep * expo ep * (ν u * (ENNReal.ofReal (1 - φ) * (π (u, r) * Z⁻¹))) := by ring
          _ ≤ _ := by gcongr
      · calc _ ≤ expo ep * Z * (expo ep * ENNReal.ofReal ((1 - q) * (1 - c)) * (π (u, r) * Z⁻¹)) := by
              gcongr; exact hm.2
          _ = expo ep * expo ep * (ENNReal.ofReal ((1 - q) * (1 - c)) * π (u, r)) * (Z⁻¹ * Z) := by ring
          _ ≤ _ := by rw [hc, mul_one]; gcongr
end Rime.Lemmas.OneRound.Lat
