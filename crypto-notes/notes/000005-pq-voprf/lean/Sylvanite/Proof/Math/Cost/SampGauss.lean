import Sylvanite.Proof.Math.Cost.Samp
import Sylvanite.Proof.Math.Cost.SampGaussNum
import Sylvanite.Proof.Math.Protocol.Final
/-! The rejection sampler dominates the Gaussian of the key-proof simulator. -/
open ENNReal PMF
namespace Sylvanite.Cost
open Sampler Privacy Spec.Sample
open Sample (Dom iid)
variable {α : Type}

/-! ### Words read -/

theorem reads_gaussTry (c b) : Reads (gaussTry c b) (c.length + 1) :=
  .word _ _ fun _ => (reads_words _).bind (m := 0) fun _ => .pure _ _

theorem reads_retry {p : Sampler (Option α)} {n} (h : Reads p n) (t) : Reads (retry p t) (t * n) := by
  induction t with
  | zero => exact .pure _ _
  | succ t ih =>
    exact (h.bind (m := t * n) fun o => by cases o; exacts [ih, .pure _ _]).mono
      (by rw [Nat.succ_mul]; omega)

theorem reads_rep {p : Sampler α} {n} (h : Reads p n) (t) : Reads (rep p t) (t * n) := by
  induction t with
  | zero => exact .pure _ _
  | succ t ih =>
    exact (h.bind (m := t * n + 0) fun _ => ih.bind fun _ => .pure _ _).mono
      (by rw [Nat.succ_mul]; omega)

theorem reads_gauss1 (c b) : Reads (gauss1 c b) (gaussTries * (c.length + 1)) :=
  ((reads_retry (reads_gaussTry c b) _).bind (m := 0) fun _ => .pure _ _).mono (Nat.add_zero _).le

theorem reads_gaussZ (q J c b) : Reads (gaussZ q J c b) (J * (gaussTries * (c.length + 1))) :=
  ((reads_rep (reads_gauss1 c b) _).bind (m := 0) fun _ => .pure _ _).mono (Nat.add_zero _).le

/-! ### Repeated tries -/

theorem retry_some (p : Sampler (Option α)) (t) (a : α) :
    (retry p t).dist (some a) = p.dist (some a) * ∑ i ∈ Finset.range t, p.dist none ^ i := by
  classical
  induction t with
  | zero => simp [retry]
  | succ t ih =>
    rw [retry, dist_bind, bind_apply, ENNReal.tsum_eq_add_tsum_ite none, tsum_eq_single (some a)]
    · simp only [ih, Finset.sum_range_succ', pow_succ, ← Finset.sum_mul]
      simp; ring
    · rintro (_ | b) h
      · simp
      · have : a ≠ b := by rintro rfl; exact h rfl
        simp [this]

theorem geom {n a : ℝ≥0∞} (h : n + a = 1) (t : ℕ) :
    (∑ i ∈ Finset.range t, n ^ i) * a + n ^ t = 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, add_mul, add_assoc, pow_succ, ← mul_add, add_comm a, h,
      mul_one, ih]

theorem total (p : PMF (Option α)) : p none + ∑' x, p (some x) = 1 := by
  classical
  rw [← p.tsum_coe, ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  refine ((Function.Injective.tsum_eq (Option.some_injective α) ?_).symm.trans (by simp)).symm
  rintro (_ | x) h <;> simp at h ⊢

/-- A try that gives each value of the box about `κ` times its mass under `D`. -/
theorem dom_retry {p : Sampler (Option α)} {D : PMF α} {box : α → Prop} {κ ε ν τ c : ℝ≥0∞} {t : ℕ}
    (d : α) (lo : ∀ x, box x → κ * D x ≤ p.dist (some x))
    (hi : ∑' x, p.dist (some x) ≤ κ * (1 + ε)) (hn : p.dist none ^ t ≤ ν)
    (tail : Pr D (¬ box ·) ≤ τ) (hε : ε ≠ ∞) (hc : 1 + ε + c * ν ≤ c) (hc' : c ≠ ∞) :
    Dom c τ D ((retry p t).bind fun o => .pure (o.getD d)).dist := by
  classical
  rw [dist_map]
  set g := ∑ i ∈ Finset.range t, p.dist none ^ i
  have h1 : 1 ≤ κ * g * (1 + ε) + ν :=
    calc _ = _ := (geom (total p.dist) t).symm
      _ ≤ g * (κ * (1 + ε)) + ν := by gcongr
      _ = _ := by ring
  have hν : c * ν ≠ ∞ := ne_top_of_le_ne_top hc' (le_add_self.trans hc)
  have h2 : 1 ≤ c * (κ * g) := by
    have : 1 * (1 + ε) + c * ν ≤ c * (κ * g) * (1 + ε) + c * ν :=
      calc _ ≤ c * 1 := by simpa using hc
        _ ≤ c * (κ * g * (1 + ε) + ν) := by gcongr
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_left (by simp) (by simp [hε])).1
      ((ENNReal.add_le_add_iff_right hν).1 this)
  have key : ∀ x, box x → D x ≤ c * (retry p t).dist.map (·.getD d) x := fun x hx =>
    calc D x ≤ c * (κ * g) * D x := le_mul_of_one_le_left' h2
      _ = c * (κ * D x * g) := by ring
      _ ≤ c * (retry p t).dist (some x) := by rw [retry_some]; gcongr; exact lo x hx
      _ ≤ _ := by
        gcongr
        rw [map_apply]
        exact le_trans (by simp) (ENNReal.le_tsum (some x))
  intro E
  refine le_trans ?_ (add_le_add le_rfl tail)
  rw [Pr_eq_tsum, Pr_eq_tsum, Pr_eq_tsum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have := key x
  generalize (retry p t).dist.map (·.getD d) = r at this ⊢
  by_cases hx : box x <;> by_cases hE : E x <;> simp [hx, hE, this]

theorem dist_rep (p : Sampler α) (n) : (rep p n).dist = iid p.dist n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep, dist_bind, Sample.iid_succ, ih]; rfl

theorem dom_iid {c e : ℝ≥0∞} {p q : PMF α} (h : Dom c e p q) (hc : 1 ≤ c) (n : ℕ) :
    Dom (c ^ n) (n * c ^ n * e) (iid p n) (iid q n) := by
  induction n with
  | zero => simpa using Dom.refl _
  | succ n ih =>
    rw [Sample.iid_succ, Sample.iid_succ]
    refine (h.bind fun a => ih.map (a :: ·)).mono (by rw [pow_succ']) ?_
    calc _ = (n + 1) * c ^ n * e := by ring
      _ ≤ _ := by push_cast; gcongr; omega

/-! ### One try -/

theorem pr_word_lt {c : ℕ} (h : c < 2 ^ 64) :
    Pr (uniformOfFintype Word) (fun w => w.toNat < c) = ENNReal.ofReal (c / 2 ^ 64) := by
  classical
  have e : (fun w : Word => w.toNat < c) = fun w => low 64 w < c := by
    funext w; rw [low, Nat.mod_eq_of_lt w.isLt]
  rw [e, ← Pr_map _ (low 64) (· < c), Pr_eq_tsum]
  refine (tsum_eq_sum (s := Finset.range c) fun x hx => if_neg (by simpa using hx)).trans ?_
  refine (Finset.sum_congr rfl fun x hx => (if_pos (Finset.mem_range.1 hx)).trans
      ((map_low_apply le_rfl x).trans (if_pos ((Finset.mem_range.1 hx).trans h)))).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]

theorem pr_pass {c : List ℕ} (h : ∀ x ∈ c, x < 2 ^ 64) (y : ℕ) :
    Pr (words c.length).dist (fun ws => pass c y ws = true) = ENNReal.ofReal (acc c y) := by
  classical
  induction c generalizing y with
  | nil => simp [pass, acc, Pr_true]
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    simp only [List.length_cons, words, Sampler.dist, dist_map, Pr_bind, Pr_map, pass, acc]
    have : ∀ w : Word, Pr (words cs.length).dist
        (fun ws => ((decide (y % 2 = 0) || decide (w.toNat < c)) && pass cs (y / 2) ws) = true) =
        (if y % 2 = 0 ∨ w.toNat < c then 1 else 0) * ENNReal.ofReal (acc cs (y / 2)) := fun w => by
      by_cases e : y % 2 = 0 ∨ w.toNat < c
      · simp [e, ← ih h2]
      · simp [not_or.1 e, Pr_false]
    simp only [this, ← mul_assoc, ENNReal.tsum_mul_right]
    rw [ENNReal.ofReal_mul (by split_ifs <;> positivity)]
    congr 1
    have := pr_word_lt h1
    generalize uniformOfFintype Word = U at this ⊢
    split_ifs with e
    · simp only [e, true_or, if_true, mul_one, U.tsum_coe, ENNReal.ofReal_one]
    · rw [← this, Pr_eq_tsum]
      exact tsum_congr fun w => by simp only [e, false_or]; split_ifs <;> simp

def Box (b : ℕ) (x : ℤ) : Prop := -2 ^ (b - 1) ≤ x ∧ x < 2 ^ (b - 1)

open Classical in
theorem try_some {c : List ℕ} (h : ∀ x ∈ c, x < 2 ^ 64) {b : ℕ} (b1 : 1 ≤ b) (b2 : b ≤ 64) (x : ℤ) :
    (gaussTry c b).dist (some x) =
      if Box b x then (2 ^ b)⁻¹ * ENNReal.ofReal (acc c (x.natAbs ^ 2)) else 0 := by
  let F : ℕ → PMF (Option ℤ) := fun v => (words c.length).dist.map fun ws =>
    if pass c (((v : ℤ) - 2 ^ (b - 1)).natAbs ^ 2) ws then some ((v : ℤ) - 2 ^ (b - 1)) else none
  have e : (gaussTry c b).dist = ((uniformOfFintype Word).map (low b)).bind F := by
    rw [gaussTry, Sampler.dist, bind_map]; congr 1; funext w; exact dist_map ..
  have hF : ∀ v, F v (some x) =
      if (v : ℤ) - 2 ^ (b - 1) = x then ENNReal.ofReal (acc c (x.natAbs ^ 2)) else 0 := fun v => by
    rw [← Pr_eq_apply, Pr_map]
    split_ifs with hv
    · rw [← pr_pass h, hv]; congr 1; funext ws; simp
    · rw [← Pr_false (words c.length).dist]; congr 1; funext ws; simp [hv]
  have h2 : (2 : ℤ) ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : ((2 ^ b : ℕ) : ℤ) = 2 ^ b := by push_cast; rfl
  rw [e, bind_apply]
  simp only [hF, map_low_apply b2]
  split_ifs with hx <;> rw [Box] at hx
  · rw [tsum_eq_single (x + 2 ^ (b - 1)).toNat]
    · rw [if_pos (by omega), if_pos (by omega)]
    · intro v hv; rw [if_neg (show ¬ _ = x by omega), mul_zero]
  · rw [ENNReal.tsum_eq_zero]; intro v
    split_ifs
    · omega
    all_goals simp

/-! ### The Gaussian -/

theorem ofReal_inv_pow (k : ℕ) : ENNReal.ofReal (1 / 2 ^ k) = 1 / 2 ^ k := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp

theorem ofReal_one_add (k : ℕ) : ENNReal.ofReal (1 + 1 / 2 ^ k) = 1 + 1 / 2 ^ k := by
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ofReal_inv_pow, ENNReal.ofReal_one]

section
variable {s : ℝ} (hs : 0 < s)
include hs

omit hs in
theorem rho_eq (x : ℤ) : rho (((x : ℝ) - 0) ^ 2 / s ^ 2) =
    ENNReal.ofReal (Real.exp (-Real.pi / s ^ 2) ^ x.natAbs ^ 2) := by
  rw [rho, ← Real.exp_nat_mul]; congr 2
  push_cast; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; ring

theorem dGauss_shift (x h : ℤ) (hx : 0 ≤ (x - h) * h) :
    dGauss s 0 x ≤ rho (((h : ℝ) - 0) ^ 2 / s ^ 2) * dGauss s 0 (x - h) := by
  rw [dGauss_apply hs, dGauss_apply hs, ← mul_assoc, ← rho_add]
  gcongr
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have : (0 : ℝ) ≤ (x - h) * h := by exact_mod_cast hx
  have := Real.pi_pos
  rw [← add_div, neg_mul, neg_mul, neg_le_neg_iff]
  gcongr
  push_cast; nlinarith

theorem tail_le (b : ℕ) : Pr (dGauss s 0) (¬ Box b ·) ≤
    2 * ENNReal.ofReal (Real.exp (-Real.pi / s ^ 2) ^ (2 ^ (b - 1)) ^ 2) := by
  classical
  set h : ℤ := 2 ^ (b - 1) with hh
  have h0 : 0 < h := by positivity
  have e : ∀ k : ℤ, k.natAbs = 2 ^ (b - 1) → ∑' x, rho (((k : ℝ) - 0) ^ 2 / s ^ 2) * dGauss s 0 (x - k)
      = ENNReal.ofReal (Real.exp (-Real.pi / s ^ 2) ^ (2 ^ (b - 1)) ^ 2) := fun k hk => by
    rw [ENNReal.tsum_mul_left, rho_eq, hk]
    have := (Equiv.subRight k).tsum_eq fun x => dGauss s 0 x
    simp only [Equiv.subRight_apply] at this
    rw [this, PMF.tsum_coe, mul_one]
  have n : h.natAbs = 2 ^ (b - 1) := by simp [hh, Int.natAbs_pow]
  rw [Pr_eq_tsum, two_mul]
  nth_rewrite 1 [← e h n]
  rw [← e (-h) (by rwa [Int.natAbs_neg]), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split_ifs with hx
  · exact zero_le
  · simp only [Box, ← hh, not_and_or, not_le, not_lt] at hx
    rcases hx with hx | hx
    · exact le_add_left (dGauss_shift hs x (-h) (by nlinarith))
    · exact le_add_right (dGauss_shift hs x h (by nlinarith))
end

theorem count_box {b : ℕ} (b1 : 1 ≤ b) (u : ℝ≥0∞) [DecidablePred (Box b)] :
    ∑' x : ℤ, (if Box b x then u else 0) = 2 ^ b * u := by
  rw [tsum_eq_sum (s := Finset.Ico (-2 ^ (b - 1)) (2 ^ (b - 1)))
    fun x hx => if_neg (by simpa [Box] using hx),
    Finset.sum_congr rfl fun x hx => if_pos (by simpa [Box] using hx), Finset.sum_const, Int.card_Ico]
  have h2 : (2 : ℤ) ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : ((2 ^ b : ℕ) : ℤ) = 2 ^ b := by push_cast; rfl
  rw [show (2 ^ (b - 1) - -2 ^ (b - 1) : ℤ) = (2 ^ b : ℕ) by omega, Int.toNat_natCast]; simp

variable {lad : Ladder} {b lo hi : ℕ} {c : List ℕ}

/-- **One coordinate.** -/
theorem gauss1_dom (hl : lad.ok = true) (h : GaussOk lad.W.toNat b c lo hi = true) :
    Dom (1 + 1 / 2 ^ 30) (1 / 2 ^ num(level + 37)) (dGauss (Sample.width lad) 0) (gauss1 c b).dist := by
  classical
  have hs := Sample.width_pos hl
  have hW := Sample.W_pos (Sample.okFrom_of_ok hl)
  have eW : ((lad.W.toNat : ℕ) : ℝ) = lad.W := by exact_mod_cast Int.toNat_of_nonneg hW.le
  have hW' : (1 : ℝ) ≤ lad.W := by exact_mod_cast hW
  have hs2 := (Sample.width_sq_bounds hl).1
  have hβ : Real.exp (-Real.pi / Sample.width lad ^ 2) ^ lad.W.toNat = 2045 / 2048 := by
    rw [← Real.exp_nat_mul, ← pow_one (2045 / 2048 : ℝ), ← Sample.exp_s0, eW, Sample.width, mul_pow,
      Real.sq_sqrt (by linarith)]
    congr 1; field_simp; simp
  obtain ⟨⟨b1, b2, -, bx, hc⟩, tl, ac⟩ := GaussOk.spec h (Real.exp_pos _).le hβ
  set s := Sample.width lad
  set Z := ∑' n : ℤ, rho (((n : ℝ) - 0) ^ 2 / s ^ 2)
  have Z0 : Z ≠ 0 := tsum_rho_ne_zero _
  have Zt : Z ≠ ∞ := tsum_rho_ne_top hs 0
  have s4 : 4 ≤ s := by nlinarith
  have hb : (2 : ℝ) ^ b ≤ 31 * s := by
    have := (Nat.cast_le (α := ℝ)).2 bx
    push_cast at this; rw [eW] at this
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, mul_comm b, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; nlinarith
  have hκ : ENNReal.ofReal (1 / 62) ≤ (2 ^ b)⁻¹ * Z := by
    have e1 := eps1_le_two_pow (η := 4) (k := 4) (by norm_num) le_rfl (by norm_num)
    refine le_trans ?_ (mul_le_mul' le_rfl (tsum_rho_one_dim (η := 4) (by norm_num) s4 0).1)
    rw [← one_div, ← ofReal_inv_pow, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have sq : ∀ x, Box b x → x.natAbs ^ 2 ≤ (2 ^ (b - 1)) ^ 2 := fun x hx => by
    have h3 : ((2 ^ (b - 1) : ℕ) : ℤ) = 2 ^ (b - 1) := by push_cast; rfl
    have := hx.1; have := hx.2
    gcongr; omega
  have lo' : ∀ x, Box b x → (2 ^ b)⁻¹ * Z * dGauss s 0 x ≤ (gaussTry c b).dist (some x) :=
    fun x hx => by
      rw [try_some hc b1 (by omega), if_pos hx, dGauss_apply hs, mul_assoc, mul_left_comm Z,
        ENNReal.mul_inv_cancel Z0 Zt, mul_one, rho_eq]
      gcongr; exact (ac _ (sq x hx)).1
  have tail : Pr (dGauss s 0) (¬ Box b ·) ≤ ENNReal.ofReal (1 / 2 ^ num(level + 37)) := by
    refine (tail_le hs b).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [← ofReal_inv_pow num(level + 37)]
  refine dom_retry (ε := 1 / 2 ^ 32) (ν := 1 / 2 ^ 32) 0 lo' ?_ ?_ tail (by simp) ?_ (by simp)
  · calc _ ≤ ∑' x : ℤ, ((2 ^ b)⁻¹ * rho (((x : ℝ) - 0) ^ 2 / s ^ 2) +
          if Box b x then (2 ^ b)⁻¹ * ENNReal.ofReal (1 / 2 ^ 56) else 0) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [try_some hc b1 (by omega)]
          split_ifs with hx
          · rw [← mul_add, rho_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            gcongr; exact (ac _ (sq x hx)).2
          · exact zero_le
      _ ≤ _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, count_box b1, ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, mul_add, mul_one]
          refine add_le_add le_rfl (le_trans ?_ (mul_le_mul' hκ le_rfl))
          rw [← ofReal_inv_pow, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have box : ENNReal.ofReal (62 / 64) ≤ Pr (dGauss s 0) (Box b) := by
      refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (1 / 2 ^ num(level + 37))) ofReal_ne_top).1 ?_
      refine le_trans ?_ ((Pr_add_not _ (Box b)).ge.trans (add_le_add le_rfl tail))
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_one.2 (by norm_num)
    have a : ENNReal.ofReal (1 / 64) ≤ ∑' x, (gaussTry c b).dist (some x) :=
      calc _ = ENNReal.ofReal (1 / 62) * ENNReal.ofReal (62 / 64) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ (2 ^ b)⁻¹ * Z * Pr (dGauss s 0) (Box b) := mul_le_mul' hκ box
        _ ≤ _ := by
            rw [Pr_eq_tsum, ← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun x => ?_
            split_ifs with hx
            exacts [lo' x hx, by simp]
    have n : (gaussTry c b).dist none ≤ ENNReal.ofReal (63 / 64) := by
      refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (1 / 64)) ofReal_ne_top).1 ?_
      refine ((add_le_add le_rfl a).trans (total _).le).trans ?_
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    refine (pow_le_pow_left' n _).trans ?_
    rw [← ENNReal.ofReal_pow (by norm_num), ← ofReal_inv_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show gaussTries = 64 * 32 from rfl, pow_mul, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  · rw [← ofReal_one_add, ← ofReal_one_add, ← ofReal_inv_pow,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **The vector**, for at most 512 coordinates. -/
theorem gaussZ_dom (hl : lad.ok = true) (h : GaussOk lad.W.toNat b c lo hi = true) (q : ℕ) {J : ℕ}
    (hJ : J ≤ 512) :
    Dom (1 + 1 / 2 ^ 20) (1 / 2 ^ num(level + 27))
      ((Math.Renyi.mask (Fin J) (Sample.width lad)).map fun z (i : Fin J) => (z i : ZMod q))
      (gaussZ q J c b).dist := by
  have d := ((dom_iid (gauss1_dom hl h) le_self_add J).map (Sample.toFn J)).map
    fun z (i : Fin J) => (z i : ZMod q)
  rw [iid, ← List.ofFn_const, Sample.seqL_map_toFn, ← dist_rep, PMF.map_comp] at d
  rw [Math.Renyi.mask, dGaussVec_eq_piPMF fun _ => Sample.width_pos hl, gaussZ, dist_map]
  have p : (1 + 1 / 2 ^ 30 : ℝ≥0∞) ^ J ≤ 1 + 1 / 2 ^ 20 := by
    refine (pow_le_pow_right₀ le_self_add hJ).trans ?_
    rw [← ofReal_one_add, ← ofReal_one_add, ← ENNReal.ofReal_pow (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((1 + 1 / 2 ^ 30 : ℚ)) ^ 512 ≤ 1 + 1 / 2 ^ 20 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 this
    simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using this
  refine d.mono p ?_
  calc _ ≤ (2 ^ 9 * 2 * (1 / 2 ^ num(level + 37)) : ℝ≥0∞) := by
        gcongr
        · exact_mod_cast hJ
        · refine p.trans ?_
          rw [← one_add_one_eq_two]; gcongr; simp [one_le_pow₀]
    _ = _ := by
        rw [← ofReal_inv_pow, ← ofReal_inv_pow, ← pow_succ, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num

/-- A dominating law for `z` serves as well. -/
theorem _root_.Sylvanite.Suite.PkHides.of_dom {S : Suite} {X : S.pk.Sim} {Z Z' : PMF X.Z}
    {φ : ℝ≥0∞ → ℝ≥0∞} {k τ : ℝ≥0∞} (h : S.PkHides X Z φ) (hφ : Monotone φ) (d : Dom k τ Z Z') :
    S.PkHides X Z' fun p => φ (k * p + τ) := fun K f hf hk => by
  refine (h K f hf hk).trans (hφ ?_)
  rw [mul_comm, ← ex_mul_const]
  refine ex_le_add _ fun a _ => ?_
  rw [← ex_mul_const]
  exact ex_le_add _ fun ρ _ => (d.tsum_le (hf a ρ)).trans_eq (by rw [mul_comm]; rfl)

/-- The loss of the key proof's mask when `z` comes from the rejection sampler. -/
noncomputable def execLoss (cR : ℚ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  maskLoss cR ((1 + 1 / 2 ^ 20) * p + 1 / 2 ^ num(level + 27))

theorem execLoss_mono (cR : ℚ) : Monotone (execLoss cR) := fun _ _ h => by
  unfold execLoss maskLoss; gcongr

open Nizk in
theorem pkHides {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {cl : ClientCfg P K} {k : KeyCfg P} {a : ℕ} (hk : k.Ok num(level) a) {cR : ℚ}
    (h₀ : (C.full cl k).PkHides (KeyCfg.sim hk C.hashes) (C.simZ hk) (maskLoss cR))
    (hl : C.ladG.ok = true) (h : GaussOk C.ladG.W.toNat b c lo hi = true) (hJ : k.J ≤ 512) :
    (C.full cl k).PkHides (KeyCfg.sim hk C.hashes) (gaussZ P.q k.J c b).dist (execLoss cR) :=
  h₀.of_dom (fun _ _ h => by unfold maskLoss; gcongr) (gaussZ_dom hl h P.q hJ)

end Sylvanite.Cost
