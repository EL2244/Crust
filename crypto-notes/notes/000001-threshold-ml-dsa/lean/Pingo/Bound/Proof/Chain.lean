import Pingo.Bound.Proof.Runs
import Pingo.Bound.Proof.Sums
import Glaze.Proof.Product
import Pingo.Masks.Main
/-! # Pingo: the hops add up to the bound

Six hops are read from their forms, and the rest is arithmetic. -/
noncomputable section
namespace Pingo.Bound.Proof
open Common Classical Real
open Glaze (Run win)
open Glaze.Terms (bits es)
open Glaze.Proof
open Pingo.Scores (cutFactor)
open Pingo.Coin (eps)
open scoped ENNReal

lemma win_nonneg (G : PMF Prop) : 0 ≤ win G := ENNReal.toReal_nonneg

lemma inv_range {a : ℝ} (ha : 1 < a) : 0 ≤ 1 - 1 / a ∧ 1 - 1 / a ≤ 1 := by
  have a0 : 0 < a := by linarith
  have : 1 / a ≤ 1 := by rw [div_le_one a0]; linarith
  have : 0 ≤ 1 / a := by positivity
  constructor <;> linarith

lemma between_pow {G p p' G' : PMF Prop} (b : Between G p p' G') {K θ : ℝ} (K0 : 0 ≤ K) (θ0 : 0 ≤ θ)
    (h : win p ≤ K * win p' ^ θ) : win G ≤ K * win G' ^ θ :=
  b.1.trans (h.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (win_nonneg _) b.2 θ0) K0))

lemma swap_le (w : Swap) {price : w.Q → w.σ → ℝ} {a L K : ℝ} (ha : 1 < a)
    (h : ∀ x s, renyi a (w.g x s) (w.g' x s) ≤ .ofReal (exp (price x s))) (c : Spends w.g price w.prog w.start L)
    (hK : L / a ≤ K) : win w.first ≤ exp K * win w.second ^ (1 - 1 / a) := by
  have r := (renyi_map ha _ _ Prod.fst).trans (Masks.sureTotal _ _ _ _ _ _ _ _ _ _ ha (moments_of_spends h w.prog w.start L c)).1
  refine (toReal_apply_le_renyi ha (exp_pos _).le r True).trans ?_
  rw [← exp_mul, mul_one_div]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hK) (rpow_nonneg (win_nonneg _) _)

variable {t : Terms} {G G' : PMF Prop}

lemma masked_le (ht : t.InRange) (h : Masked t G G') :
    win G ≤ exp (t.α₁ * t.c₀ + bits 9) * win G' ^ (1 - 1 / t.α₁) := by
  obtain ⟨w, shift, n, b, hn, calls, total, mom⟩ := h
  have a1 : 1 < t.α₁ := by linarith [ht.α₁.1]
  have a0 : 0 < t.α₁ := by linarith
  have p := bits_pos 86.9
  have J0 := ht.J
  have c := spends_add _ _ _ _ (spends_of_calls (g := w.g) (c := t.α₁ * bits 86.9) (by positivity) w.prog w.start n calls)
    (spends_mul (c := 0.51 * t.α₁ ^ 2 * t.J) (by positivity) _ _ _ total)
  refine between_pow b (exp_pos _).le (inv_range a1).1 (swap_le w a1 (by simpa using mom) c ?_)
  have e : n * bits 86.9 ≤ bits 9 := (mul_le_mul_of_nonneg_right hn p.le).trans edge_le
  rw [div_le_iff₀ a0, Terms.c₀]
  nlinarith [mul_le_mul_of_nonneg_right e a0.le]

lemma vectors_cast (a f : ℕ) : ((a * (a - 1) + f + 1 : ℕ) : ℝ) = (a : ℝ) ^ 2 - a + f + 1 := by
  cases a with
  | zero => simp
  | succ a => simp; ring

lemma Λs_nonneg (h : 0 ≤ t.ΛK) : 0 ≤ t.Λs := by
  have := bits_pos 81.6
  have := bits_pos 105.1
  rw [Terms.Λs, Terms.Λfix, ← vectors_cast]
  positivity

lemma sampled_le (ht : t.InRange) (h : Sampled t G G') : win G ≤ exp t.Λs * win G' ^ (1 - bits 14) := by
  obtain ⟨w, fix, key, vector, b, c1, c2, calls, mom⟩ := h
  have p := bits_pos 105.1
  have c := spends_mul (c := 2 ^ 14 - 1) (by norm_num) _ _ _ (spends_add _ _ _ _ (spends_add _ _ _ _ c1 c2)
    (spends_of_calls (g := w.g) (c := 1280 * bits 105.1) (by positivity) w.prog w.start _ calls))
  rw [bits_lit 14]
  refine between_pow b (exp_pos _).le (by norm_num) (swap_le w (by norm_num) mom c ?_)
  have L0 := Λs_nonneg ht.key.2
  have e : t.Λfix + t.ΛK + ((t.Qs * (t.active * (t.active - 1) + t.f + 1) : ℕ) : ℝ) * (1280 * bits 105.1) = t.Λs := by
    rw [Nat.cast_mul, vectors_cast, Terms.Λs]; ring
  rw [e]
  linarith

lemma tilted_le (ht : t.InRange) (h : Tilted t G G') : win G ≤ (t.Z * cutFactor ^ t.active * es ^ t.active) ^ t.Qa *
    exp (0.51 * t.Qs * t.α' * eps ^ 2) * win G' ^ (1 - 1 / t.α') := by
  obtain ⟨r, Ξ, b, steps, rel⟩ := h
  obtain ⟨a2, a28⟩ := ht.α'
  have k1 : 1 ≤ t.Z * cutFactor ^ t.active * es ^ t.active := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ht.Z.1 (one_le_pow₀ one_le_cut)) (one_le_pow₀ one_le_es)
  have a0 : 0 < t.α' := by linarith
  refine between_pow b (by positivity) (inv_range (by linarith)).1 ?_
  have p := product r _ (.ofReal (exp (0.51 * t.α' ^ 2 * eps ^ 2))) _ t.α' t.Qa t.Qs (by linarith)
    (ENNReal.one_le_ofReal.2 k1) (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))) steps fun x s => by
      by_cases m : r.releases x
      · obtain ⟨m1, near, m2⟩ := rel x s m
        have := moment_mean (h := 0) a2 a28 eps_pos.le eps_le (by norm_num) _ _ (fun _ => 0) m1 near m2 (by simp) (by simp)
        simp only [m, if_true]
        simp only [add_zero, mul_one, Glaze.releasePrice, Nat.cast_zero, mul_zero, zero_mul] at this
        exact this.trans (le_of_eq (by congr 2; ring))
      · simp [m]
  have t1 : 0 ≤ 1 - t.α'⁻¹ := by have := inv_le_one_of_one_le₀ (show 1 ≤ t.α' by linarith); linarith
  have fin : r.second True ^ (1 - t.α'⁻¹) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg t1 (PMF.apply_ne_top _ _)
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (exp_pos _).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)] at p
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) p
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow, ← exp_nat_mul, ← exp_mul] at q
  have e : t.Qs * (0.51 * t.α' ^ 2 * eps ^ 2) * t.α'⁻¹ = 0.51 * t.Qs * t.α' * eps ^ 2 := by field_simp
  rw [e] at q
  rw [one_div]
  exact q

lemma scaled_le (h : Scaled t G G') : win G ≤ (es ^ (t.active + 2)) ^ t.Qa * win G' := by
  obtain ⟨r, b, steps⟩ := h
  have k1 : 1 ≤ es ^ (t.active + 2) := one_le_pow₀ one_le_es
  have p := scaled r (ENNReal.one_le_ofReal.2 k1) steps
  rw [← ENNReal.ofReal_pow (by linarith)] at p
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) p
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at q
  exact b.1.trans (q.trans (mul_le_mul_of_nonneg_left b.2 (by positivity)))

lemma flags_le {F : Flags} {n k : ℕ} {p : ℝ} (p0 : 0 ≤ p) (b : Between G F.free (F.capped k) G') (steps : F.Steps n)
    (rare : ∀ x s, F.rises x s ≤ .ofReal p) : win G ≤ n.choose k * p ^ k + win G' := by
  have c := counts F n k _ steps rare
  rw [← mean_ind, ← ENNReal.ofReal_pow p0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at c
  have s : mean F.law (fun a => ind a.1) ≤ mean F.law (fun a => ind (a.1 ∧ F.count a.2 < k)) + .ofReal (n.choose k * p ^ k) :=
    ((mean_ind_mono _ fun a _ h => (Nat.lt_or_ge (F.count a.2) k).imp (fun u => ⟨h, u⟩) id).trans
      (mean_ind_or_le _ (fun a => a.1 ∧ F.count a.2 < k) fun a => k ≤ F.count a.2)).trans (add_le_add_right c _)
  have u := toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) s
  have e1 : win F.free = (mean F.law fun a => ind a.1).toReal := by rw [win, ← mean_ind_true, Flags.free, mean_map]
  have e2 : win (F.capped k) = (mean F.law fun a => ind (a.1 ∧ F.count a.2 < k)).toReal := by
    rw [win, ← mean_ind_true, Flags.capped, mean_map]
  linarith [b.1, b.2]

lemma loop_le {p : ℝ≥0∞} (h : LoopFails p) : p ≤ .ofReal loopFails := by
  obtain ⟨Q, σ, α, R, g, round, s, go, hp⟩ := h
  have c : 0 ≤ 1 - stops := by linarith [stops_range.2, show (1 : ℝ) / 2 ^ 10 ≤ 1 by norm_num]
  exact hp.trans ((rounds Q σ α R g round _ _ s go).trans_eq (ENNReal.ofReal_pow c _).symm)

lemma outer_mono (a1 : 1 < t.α₁) {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) : t.outer x ≤ t.outer y := by
  have b := bits_lt_one (x := 14) (by norm_num)
  have i := (inv_range a1).1
  unfold Terms.outer
  gcongr

/-- Lemma 11. -/
lemma eight_le {G : KeyGames} (ht : t.InRange) (h : KeyHops t G) :
    win G.eight ≤ es ^ ((t.active + 2) * t.Qa) * (win G.nine + t.post) := by
  rw [pow_mul]
  have K1 : 1 ≤ (es ^ (t.active + 2)) ^ t.Qa := one_le_pow₀ (one_le_pow₀ one_le_es)
  obtain ⟨z1, z2⟩ := ht.Z
  have p0 : 0 ≤ (t.Z - 1) / t.Z := div_nonneg (by linarith) (by linarith)
  have p1 : t.Qa * ((t.Z - 1) / t.Z) ≤ 0.28 :=
    (mul_le_mul_of_nonneg_left (div_le_self (by linarith) z1) t.Qa.cast_nonneg).trans z2
  obtain ⟨F, b, steps, rare⟩ := h.heavy
  have heavy := (flags_le p0 b steps rare).trans (add_le_add_left ((choose_le _ p0 p1).trans heavy_lt.le) _)
  obtain ⟨F', b', steps', rare'⟩ := h.loops
  have loops := flags_le loopFails_range.1 b' steps' fun x s => loop_le (rare' x s)
  rw [Nat.choose_one_right, pow_one] at loops
  have l := mul_le_mul_of_nonneg_left loopFails_range.2.le (t.Qa.cast_nonneg (α := ℝ))
  have e : bits 368 = bits 369 + bits 369 := by
    rw [show (369 : ℝ) = (1 : ℕ) + 368 by norm_num, bits_add, bits_nat]; ring
  have f := mul_le_mul_of_nonneg_left (bits_anti (x := 369) (y := 570) (by norm_num)) (t.Qa.cast_nonneg (α := ℝ))
  have f0 : 0 ≤ t.Qa * bits 369 := mul_nonneg t.Qa.cast_nonneg (bits_pos _).le
  have s := (scaled_le h.simulate).trans
    (mul_le_mul_of_nonneg_left (show win G.mixed ≤ t.Qa * bits 369 + (bits 417 + win G.nine) by linarith) (by linarith))
  have := le_mul_of_one_le_left f0 K1
  rw [Terms.post, e]
  nlinarith [h.far]

theorem forms : Forms := by
  intro t G c ht h
  obtain ⟨⟨-, o2, o7⟩, -⟩ := otherGames t c
  have four := (gameFour.2.2 t c).2
  rw [Fin.sum_univ_five] at four
  refine ⟨fun i => by unfold KeyGames.wins; split <;> first | exact win_nonneg _ | exact le_rfl,
    h.foreign.trans (add_le_add_left o2 _), h.engine, ?_, masked_le ht h.masks, sampled_le ht h.samplers,
    h.fresh.trans (add_le_add_left o7 _), tilted_le ht h.tilt, eight_le ht h, h.embed, h.solve⟩
  have c0 : win (G.checked 0) ≤ t.change 0 + win (G.checked 1) := h.checks 0
  have c1 : win (G.checked 1) ≤ t.change 1 + win (G.checked 2) := h.checks 1
  have c2 : win (G.checked 2) ≤ t.change 2 + win (G.checked 3) := h.checks 2
  have c3 : win (G.checked 3) ≤ t.change 3 + win (G.checked 4) := h.checks 3
  have c4 : win (G.checked 4) ≤ t.change 4 + win (G.checked 5) := h.checks 4
  change win (G.checked 0) ≤ t.chk + win (G.checked 5)
  linarith

/-- From Game 6 to the end. -/
lemma six_le {p : ℕ → ℝ} (ht : t.InRange) (h : Costs t p) : p 6 ≤ t.core := by
  have nine : p 9 ≤ t.ηK * (t.advK + t.advST) :=
    h.embed.trans (mul_le_mul_of_nonneg_left (by linarith [h.solve]) ht.key.1)
  set K := es ^ ((t.active + 2) * t.Qa) with hK
  set y := t.post + t.ηK * (t.advK + t.advST) with hy
  have K1 : 1 ≤ K := one_le_pow₀ one_le_es
  have post0 : 0 ≤ t.post := add_nonneg (mul_nonneg t.Qa.cast_nonneg (bits_pos _).le) (bits_pos _).le
  have y0 : 0 ≤ y := by linarith [h.nonneg 9]
  obtain ⟨i0, i1⟩ := inv_range (show 1 < t.α' by linarith [ht.α'.1])
  have eight : p 8 ≤ K * y := h.programs.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have pw : p 8 ^ (1 - 1 / t.α') ≤ K * y ^ (1 - 1 / t.α') := by
    refine (rpow_le_rpow (h.nonneg _) eight i0).trans ?_
    rw [mul_rpow (by linarith) y0]
    gcongr
    exact (rpow_le_rpow_of_exponent_le K1 i1).trans_eq (rpow_one K)
  have z0 : 0 ≤ t.Z := by linarith [ht.Z.1]
  have c0 : 0 ≤ cutFactor := by linarith [one_le_cut]
  have e0 : 0 ≤ es := by linarith [one_le_es]
  have seven : p 7 ≤ t.factor * y ^ (1 - 1 / t.α') := by
    refine (h.tilt.trans (mul_le_mul_of_nonneg_left pw (by positivity))).trans (le_of_eq ?_)
    rw [hK, Terms.factor, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      show (2 * t.active + 2) * t.Qa = t.active * t.Qa + (t.active + 2) * t.Qa by ring, pow_add]
    ring
  unfold Terms.core
  linarith [h.fresh]

theorem nested : Nested := by
  intro t p ht h
  have a1 : 1 < t.α₁ := by linarith [ht.α₁.1]
  have four : p 4 ≤ t.outer t.core := by
    refine le_trans ?_ (outer_mono a1 (h.nonneg _) (six_le ht h))
    exact h.masks.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (h.nonneg _) h.samplers (inv_range a1).1) (exp_pos _).le)
  unfold Terms.perKey Terms.run
  linarith [h.foreign, h.engine, h.checks]

theorem chain : Chain := by
  intro t G c ht h
  have s := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
    show t.runK + win (G.key r).keyed ≤ t.perKey from nested t _ ht (forms t (G.key r) c ht (h.each r))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  unfold Terms.bound Terms.once
  linarith [h.digests, h.keys, (otherGames t c).1.1]

end Pingo.Bound.Proof
