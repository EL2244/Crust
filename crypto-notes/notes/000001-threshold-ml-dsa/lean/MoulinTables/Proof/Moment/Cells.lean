import MoulinTables.Proof.Moment.Poly

/-! # A run of the program covers its cells -/
noncomputable section
namespace MoulinTables.Moment
open Finset Real MeasureTheory Cells
open scoped ENNReal
set_option exponentiation.threshold 1000
namespace Cells

/-- The statement of a cover for one range of shifts. -/
def Bound (S : Setup) (I : Set ℝ) (s : Span) (k : ℕ) : Prop := ∀ μ, S.Near μ → ∀ δ : ℝ, (s.n₀ : ℝ) / s.d ≤ δ →
  δ ≤ s.n₁ / s.d → ∫⁻ t in I, S.peak μ δ t ≤ .ofReal (δ ^ 2 * k / 2 ^ 200)

/-- One more interval. -/
theorem Bound.step {S : Setup} {p q : ℝ} {w : ℕ} {s : Span} {k b : ℕ} (h : Bound S (Set.Ico p q) s k) (w0 : 0 < w)
    (hb : ∀ μ, S.Near μ → ∀ δ : ℝ, (s.n₀ : ℝ) / s.d ≤ δ → δ ≤ s.n₁ / s.d → ∀ m, q - S.gap / 2 ^ 14 ≤ m → m ≤ q + w / 2 ^ 14 →
      S.cost μ δ m * (w / 2 ^ 14) ≤ δ ^ 2 * b / 2 ^ 200) : Bound S (Set.Ico p (q + w / 2 ^ 14)) s (k + b) := by
  intro μ hμ δ h0 h1
  have w1 : (0 : ℝ) < w / 2 ^ 14 := by positivity
  have c : ∫⁻ t in Set.Ico q (q + w / 2 ^ 14), S.peak μ δ t ≤ .ofReal (δ ^ 2 * b / 2 ^ 200) := by
    refine (setLIntegral_mono' (g := fun _ => .ofReal (δ ^ 2 * b / 2 ^ 200 / (w / 2 ^ 14))) measurableSet_Ico fun t ht => ?_).trans ?_
    · refine iSup₂_le fun m hm => ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ w1]; exact hb μ hμ δ h0 h1 m (by linarith [hm.1, ht.1]) (by linarith [hm.2, ht.2])
    · rw [setLIntegral_const, Real.volume_Ico, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ w1.ne']
  refine (lintegral_mono_set Set.Ico_subset_Ico_union_Ico).trans ((lintegral_union_le _ _ _).trans ((add_le_add (h μ hμ δ h0 h1) c).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (by congr 1; push_cast; ring)

theorem prices_step {S : Setup} {I J : Set ℝ} {A : List ℤ} {E L u w env lo hi : ℕ} {x px : ℤ} : ∀ {l : List Span} {acc : List ℕ},
    List.Forall₂ (Bound S I) l acc → (∀ s ∈ l, ∀ k, Bound S I s k → Bound S J s (k + price A E L u w env lo hi x px s)) →
    List.Forall₂ (Bound S J) l (prices A E L u w env lo hi x px l acc)
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, f => .cons (f _ (by simp) _ h) (prices_step t fun s hs => f s (by simp [hs]))

theorem envelope_sound (he : ExpSound) {S : Setup} (ok : S.Ok) {y : ℤ} {k : ℕ → Bool} (h : S.envelope y k = true) :
    ∃ e : ℕ, k e = true ∧ U * exp (-(S.c * y / 2 ^ 28)) ≤ e := by
  simp only [Setup.envelope, force_eq, Bool.and_eq_true] at h
  have d0 : (0 : ℝ) < S.cd := by exact_mod_cast ok.2.2.1
  refine ⟨_, h.2, le_trans (le_of_eq ?_) ((he _ _ _ (Nat.mul_pos ok.2.2.1 (by positivity))).2 h.1)⟩
  have : (((-y).toNat : ℕ) : ℝ) - y.toNat = -y := by exact_mod_cast (by omega : (((-y).toNat : ℕ) : ℤ) - y.toNat = -y)
  congr 2
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Setup.c]
  rw [← mul_sub, this]; field_simp

/-- The cost at each point that a narrow cell serves. -/
theorem point_le (hp : PhiSound) {S : Setup} (ok : S.Ok) {j x : ℤ} {a : List ℤ} {E v env : ℕ} (ha : S.Models j a E) (v0 : 0 < v) {off : ℝ}
    (hoff : off = if 0 ≤ j then -(v : ℝ) - S.gap else v) (h1 : -(S.left : ℝ) ≤ x - v) (h2 : (x : ℝ) + v ≤ S.wide - S.left)
    (he : U * exp (-(S.c * (j * j + 2 * j * (x + off)) / 2 ^ 28)) ≤ env)
    (hd : ((lip₁ a * (v + S.gap) / 1024 + E + 2 : ℕ) : ℤ) < horner x (widen a) / (1024 ^ 11 : ℕ)) {s : Span} (hs : s ∈ S.spans) {μ} (hμ : S.Near μ) {δ m : ℝ}
    (d0 : (s.n₀ : ℝ) / s.d ≤ δ) (d1 : δ ≤ s.n₁ / s.d) (m0 : (j + x - v) / 2 ^ 14 - S.gap / 2 ^ 14 ≤ m) (m1 : m ≤ (j + x - v) / 2 ^ 14 + (2 * v : ℕ) / 2 ^ 14) :
    S.cost μ δ m * ((2 * v : ℕ) / 2 ^ 14) ≤ δ ^ 2 * price (widen a) E (lip₂ a) (v + S.gap) (2 * v) env
      (horner x (widen a) / (1024 ^ 11 : ℕ) - (lip₁ a * (v + S.gap) / 1024 + E + 2 : ℕ)).toNat
      (horner x (widen a) / (1024 ^ 11 : ℕ) + (lip₁ a * (v + S.gap) / 1024 + E + 2 : ℕ)).toNat x (horner x (widen a)) s / 2 ^ 200 := by
  have u0 := U_pos
  have v1 : (0 : ℝ) < v := by exact_mod_cast v0
  have g0 : (0 : ℝ) ≤ S.gap := Nat.cast_nonneg _
  have wd : (S.wide : ℝ) ≤ S.left + 1024 := by exact_mod_cast ok.2.2.2.2.1
  have c0 : 0 ≤ S.c := by unfold Setup.c; positivity
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := ok.2.2.2.2.2 s hs
  have s2' : (0 : ℝ) < s.d := by exact_mod_cast s2
  have s4 : (s.mid : ℝ) * s.d ≤ s.n₀ * 2 ^ 14 + s.rad * s.d := by exact_mod_cast s4
  have s5 : (s.n₁ : ℝ) * 2 ^ 14 ≤ (s.mid + s.rad) * s.d := by exact_mod_cast s5
  have s6 : (S.left : ℝ) + S.gap + s.mid + s.rad ≤ 1024 := by exact_mod_cast s6
  have r0 : (0 : ℝ) ≤ s.rad := Nat.cast_nonneg _
  have r1 : (0 : ℝ) ≤ s.mid := Nat.cast_nonneg _
  have δ0 : 0 ≤ δ := le_trans (by positivity) d0
  have e0 : s.mid - s.rad ≤ δ * 2 ^ 14 := le_of_mul_le_mul_right (by rw [div_le_iff₀ s2'] at d0; linarith) s2'
  have e1 : δ * 2 ^ 14 ≤ s.mid + s.rad := le_of_mul_le_mul_right (by rw [le_div_iff₀ s2'] at d1; linarith) s2'
  obtain ⟨e, rfl⟩ : ∃ e : ℝ, m = (j + e) / 2 ^ 14 := ⟨m * 2 ^ 14 - j, by ring⟩
  push_cast at m1
  have m0 : x - v - S.gap ≤ e := by linarith
  have m1 : e ≤ x + v := by linarith
  have b1 : |e| ≤ 1024 := abs_le.2 ⟨by linarith, by linarith⟩
  have b3 : |(x : ℝ)| ≤ 1024 := abs_le.2 ⟨by linarith, by linarith⟩
  have unit {y : ℝ} (h : |y| ≤ 1024) : |y / 1024| ≤ 1 := by rw [abs_div, div_le_one (by norm_num)]; simpa using h
  have q := abs_le.1 (ha.2 μ hμ _ (unit b1))
  rw [show (j : ℝ) / 2 ^ 14 + e / 1024 / 16 = (j + e) / 2 ^ 14 by ring] at q
  have hx : |e - x| ≤ (v + S.gap : ℕ) := by push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
  have L := ev_lip a (unit b1) (unit b3)
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1024)] at L
  have L := abs_le.1 (L.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx (by norm_num)) (Nat.cast_nonneg _)))
  have g := le_div_succ (lip₁ a * (v + S.gap)) 1024 (by norm_num)
  have f := floor_mem (horner x (widen a)) (d := 1024 ^ 11) (by positivity)
  rw [horner_twelve ha.1, show ((1024 ^ 11 : ℕ) : ℝ) = 1024 ^ 11 by norm_num, mul_div_cancel_left₀ _ (by positivity : (1024 : ℝ) ^ 11 ≠ 0)] at f
  generalize horner x (widen a) / (1024 ^ 11 : ℕ) = r at f hd ⊢
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at g
  generalize lip₁ a * (v + S.gap) / 1024 = G at g hd ⊢
  have lo : (((r - (G + E + 2 : ℕ)).toNat : ℕ) : ℝ) = r - (G + E + 2) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hi : (((r + (G + E + 2 : ℕ)).toNat : ℕ) : ℝ) = r + (G + E + 2) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [Nat.cast_add G, Nat.cast_one] at g
  refine price_ge hp hμ ha s1 s2 s3 d0 d1 (abs_le.2 ⟨by linarith, by linarith⟩) hx b1 (abs_le.2 ⟨by linarith, by linarith⟩) b3
    (abs_le.2 ⟨by linarith, by linarith⟩) (by omega) (by rw [lo]; linarith [f.1, f.2]) (by rw [hi]; linarith [f.1, f.2]) (le_trans ?_ he)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) u0.le
  have : (j : ℝ) * (x + off) ≤ j * e := by
    rw [hoff]; split_ifs with z
    · exact mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast z)
    · exact mul_le_mul_of_nonpos_left m1 (by exact_mod_cast (not_le.1 z).le)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ c0
  rw [div_pow, ← pow_mul]
  exact div_le_div_of_nonneg_right (by linarith [sq_nonneg e, (by ring : (j + e) ^ 2 = j * j + 2 * (j * e) + e ^ 2)]) (by positivity)

theorem narrow_sound (hp : PhiSound) {S : Setup} (ok : S.Ok) {j : ℤ} {a : List ℤ} {E v ratio : ℕ} (ha : S.Models j a E) (v0 : 0 < v) {p off : ℝ}
    (hoff : off = if 0 ≤ j then -(v : ℝ) - S.gap else v) (hr : U * exp (-(S.c * (2 * j * (2 * v)) / 2 ^ 28)) ≤ ratio) {k : List ℕ → Bool} :
    ∀ (n : ℕ) (x : ℤ) (env : ℕ) (acc : List ℕ), -(S.left : ℝ) ≤ x - v → x - v + n * (2 * v) ≤ (S.wide : ℝ) - S.left →
      U * exp (-(S.c * (j * j + 2 * j * (x + off)) / 2 ^ 28)) ≤ env → S.Covers (Set.Ico p ((j + x - v) / 2 ^ 14)) acc →
      narrow S.spans (widen a) E (lip₁ a) (lip₂ a) (v + S.gap) (2 * v) ratio n x env acc k = true →
      ∃ acc', k acc' = true ∧ S.Covers (Set.Ico p ((j + x - v + n * (2 * v)) / 2 ^ 14)) acc'
  | 0, x, env, acc, _, _, _, hc, h => ⟨acc, h, by simpa using hc⟩
  | n + 1, x, env, acc, h1, h2, he, hc, h => by
    simp only [narrow, forceI_eq, force_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, h⟩ := h
    have u0 := U_pos
    have v1 : (0 : ℝ) < v := by exact_mod_cast v0
    have nv : (0 : ℝ) ≤ n * (2 * v) := by positivity
    push_cast at h2
    refine Exists.imp (fun acc' c => ⟨c.1, ?_⟩) (narrow_sound hp ok ha v0 (p := p) hoff hr n _ _ _ (by push_cast; linarith) (by push_cast; linarith) ?_ ?_ h)
    · convert c.2 using 3; push_cast; ring
    · refine le_trans ?_ (Nat.shiftRight_eq_div_pow _ _ ▸ le_div_succ (env * ratio) (2 ^ 320) (by positivity))
      have := mul_le_mul he hr (by positivity) (Nat.cast_nonneg _)
      rw [le_div_iff₀ (by positivity), Nat.cast_mul env, show ((2 ^ 320 : ℕ) : ℝ) = U from one_cast]
      refine le_trans (le_of_eq ?_) this
      rw [mul_mul_mul_comm, ← exp_add, mul_right_comm]
      congr 2; push_cast; ring
    · rw [show ((j : ℝ) + (x + (2 * v : ℕ) : ℤ) - v) / 2 ^ 14 = (j + x - v) / 2 ^ 14 + (2 * v : ℕ) / 2 ^ 14 by push_cast; ring]
      refine prices_step hc fun s hs b hb => hb.step (by omega) fun μ hμ δ d0 d1 m m0 m1 => ?_
      exact point_le hp ok ha v0 hoff h1 (by linarith) he hd hs hμ d0 d1 m0 m1

theorem cell_sound (he : ExpSound) (hp : PhiSound) (hm : ModelSound) {S : Setup} (ok : S.Ok) {v : ℕ} (v0 : 0 < v) (hv : 2 * v ∣ S.wide) {t : ℤ} {p : ℝ}
    {acc : List ℕ} {k : List ℕ → Bool} (hc : S.Covers (Set.Ico p (t / 2 ^ 14)) acc) (h : S.cell v t acc k = true) :
    ∃ acc', k acc' = true ∧ S.Covers (Set.Ico p ((t + S.wide) / 2 ^ 14)) acc' := by
  rw [Setup.cell, forceI_eq] at h
  obtain ⟨a, E, h, ha⟩ := hm S _ _ ok h
  rw [force_eq, force_eq, forceL_eq] at h
  obtain ⟨env, h, e1⟩ := envelope_sound he ok h
  obtain ⟨ratio, h, e2⟩ := envelope_sound he ok h
  have w : ((S.wide / (2 * v) : ℕ) : ℝ) * (2 * v) = S.wide := by exact_mod_cast Nat.div_mul_cancel hv
  refine Exists.imp (fun acc' c => ⟨c.1, ?_⟩) (narrow_sound hp ok ha v0 (p := p) rfl (by simpa using e2) _ _ env acc (by push_cast; linarith)
    (by push_cast; linarith) (le_trans (le_of_eq ?_) e1) (by convert hc using 3; push_cast; ring) h)
  · convert c.2 using 3; push_cast; linarith
  · congr 5; split_ifs <;> push_cast <;> ring

theorem below_sound {S : Setup} {I : Set ℝ} : ∀ {l : List Span} {acc T : List ℕ}, List.Forall₂ (Bound S I) l acc → T.length = l.length →
    Setup.below acc T = true → List.Forall₂ (Bound S I) l T
  | _, _, [], .nil, _, _ => .nil
  | _, _, b :: T, .cons h t, e, c => by
    simp only [Setup.below, Bool.and_eq_true, decide_eq_true_eq] at c
    refine .cons (fun μ hμ δ d0 d1 => (h μ hμ δ d0 d1).trans (ENNReal.ofReal_le_ofReal ?_)) (below_sound t (by simpa using e) c.2)
    have := c.1
    gcongr

theorem run_sound (he : ExpSound) (hp : PhiSound) (hm : ModelSound) {S : Setup} (ok : S.Ok) {v : ℕ} (v0 : 0 < v) (hv : 2 * v ∣ S.wide) {p : ℝ} {T : List ℕ}
    (hT : T.length = S.spans.length) : ∀ (n : ℕ) (t : ℤ) (acc : List ℕ), S.Covers (Set.Ico p (t / 2 ^ 14)) acc → S.run v T n t acc = true →
      S.Covers (Set.Ico p ((t + n * S.wide) / 2 ^ 14)) T
  | 0, t, acc, hc, h => by rw [Nat.cast_zero, zero_mul, add_zero]; exact below_sound hc hT h
  | n + 1, t, acc, hc, h => by
    obtain ⟨acc', h, c⟩ := cell_sound he hp hm ok v0 hv hc h
    rw [forceI_eq] at h
    convert run_sound he hp hm ok v0 hv hT n _ acc' (by simpa using c) h using 3
    push_cast; ring
end Cells

theorem runSound (he : ExpSound) (hp : PhiSound) (hm : ModelSound) : RunSound := fun S _ n t _ ok v0 hv hT h =>
  run_sound he hp hm ok v0 hv hT n t _ (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ _ _ _ _ _ => by simp)) h

end MoulinTables.Moment
