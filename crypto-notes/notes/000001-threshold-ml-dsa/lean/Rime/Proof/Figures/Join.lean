import Rime.Proof.Figures.Cells
import Rime.Proof.Figures.Mean
import Rime.Proof.Figures.PlanMore
import Rime.Proof.Figures.Stock
open Common Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Constants
open Real Finset Shared.Games
open scoped ENNReal
open Rime.Lemmas.GaussianHints (mP gP dBar yOf)

structure Shared : Prop where
  (bad : FewBad) (flat : Flat) (rises : Rises) (samples : Samples) (nonces : Nonces) (checks : Checks) (picks : Picks)
  (uneven : FewUneven) (cells : Cells) (puts : Puts)
theorem vector_nonneg : 0 ≤ vector := by unfold vector; positivity
theorem common (S : Shared) {a f m : ℝ} (ha : 2 ≤ a) (hf : 0 ≤ f) (hm : 0 ≤ m) {t : Rounding} {hidden : ℕ} {dist : PieceDist} {W : Set ℕ}
    (hc : ∀ A (off : t.Off) y, chance (unif (Vec 6 Fq)) (fun w => ∃ j, (Rime.cells A hidden (t.sum off w)).w1 j = y) ≤ .ofReal cell)
    (hW : ∀ V ∈ W, 1183 ^ 2 ≤ V ∧ Used (32 * V, 1) (V, 1)) (hp : ∀ a b, dist = .gauss a b → Used (a, 256) (b, 256)) :
    Core.Figures.Common ⟨Good, EvenTable, a, ec, deltaA, deltaE, p0, cell, vector, vector, f, m⟩ t hidden dist W where
  order := ha
  e := ⟨one_le_ec, ec_le.trans (by norm_num)⟩
  half := by constructor <;> (simp only [p0]; norm_num)
  signs := ⟨by change 0 ≤ deltaA; unfold deltaA; positivity, by change 0 ≤ deltaE; unfold deltaE; positivity,
    by change 0 ≤ cell; unfold cell; positivity, vector_nonneg, vector_nonneg, hf, hm⟩
  good := S.bad
  even := S.uneven
  flat A hA V hV h h1 m := S.flat A h V m hA h1 (hW V hV).1
  rate g hg key C := (S.picks g hidden key C hg).2.1
  cell := hc
  nonce V hV := S.nonces V (hW V hV).2
  piece := by
    cases dist with
    | gauss a b =>
      have := (S.samples.1 _ _ (hp a b rfl)).2
      simp only [Nat.cast_ofNat] at this; exact this
    | uniform => exact stock_moment.trans (ENNReal.one_le_ofReal.2 (one_le_exp (mul_nonneg (by norm_num) vector_nonneg)))
theorem ofReal_one_add {x : ℝ} (h : 0 ≤ x) : (1 : ℝ≥0∞) + .ofReal x = .ofReal (1 + x) := by
  rw [ENNReal.ofReal_add zero_le_one h, ENNReal.ofReal_one]
theorem mP_nonneg {s : Shape} {D : ℕ} (h : s.Fine D) (hR : Rises) : 0 ≤ mP s.ω s.M s.bmax :=
  (hR s.ω 2 s.M _ _ h.ω_pos h.ω_lt le_rfl h.one_lt_M h.bmax_pos le_rfl).2.2.1
theorem y_nonneg {s : Shape} {D : ℕ} (h : s.Fine D) (hR : Rises) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ yOf eps s.ω s.M d s.bmax := by
  have := mP_nonneg h hR; have e := one_le_ec; rw [ec_eq] at e; have := eps_pos; have := h.one_lt_M
  unfold yOf dBar; positivity

theorem rows_small : ∀ ρ ∈ rows, 2 ≤ ρ.t ∧ ρ.t ≤ 5 ∧ ρ.L < q ∧ ∀ k < 6, 1 ≤ k → k ≤ min ρ.t (ρ.n - ρ.t + 1) → k ∣ ρ.L := by
  decide +kernel
theorem holdsMasked_of (S : Shared) (peel : Peel) (split : Split) (acc : Accepts) : HoldsMasked := by
  intro ρ hρ a ha
  have F := rows_fine ρ hρ; have sm := rows_small ρ hρ; have ok := (rowsOk S.puts).1 ρ hρ
  set s := ofRow ρ with hs
  have e1 := one_le_ec; have M1 := F.one_lt_M; have d0 := dMasked_le.1; have mp := mP_nonneg F S.rises
  have gp := (S.rises s.ω a s.M _ _ F.ω_pos F.ω_lt ha M1 F.bmax_pos le_rfl).2.2.2
  have en := Shape.env_nonneg F S.rises ha
  have top : 0 ≤ fR s a s.bmax := by unfold fR Lemmas.GaussianHints.fR; rw [← ec_eq]; positivity
  have hf : 0 ≤ fF s a := by
    unfold fF Lemmas.GaussianHints.fF; exact div_nonneg (by positivity) (by linarith)
  set K := exp (2 * a * s.dbar dMasked) * ec * s.M with hK
  set R := a ^ 2 * dMasked ^ 2 * s.M * exp (s.bmax ^ 2) / 2 with hR
  have K0 : 0 ≤ K := by positivity
  have R0 : 0 ≤ R := by positivity
  have hV : 2 * 1183 ^ 2 ≤ ρ.V := ok.V
  refine ⟨common S ha hf (by unfold gb Shape.gbar; positivity) (fun A off y => TenBitCells.cells_hold A _ _ off y) (fun V hV' => ?_) (fun a b e => .inl ⟨ρ, hρ, .inr ⟨a, b, e, rfl⟩⟩),
    ⟨M1, by linarith, top⟩, ⟨fun k h1 h2 => sm.2.2.2 k (by omega) h1 h2, ?_⟩, fun N hN c hc x hx u => ?_, fun N hN => ?_,
    fun A hA => peel A ρ.V hA hV⟩
  · obtain rfl : V = ρ.V := hV'
    exact ⟨by omega, .inl ⟨ρ, hρ, .inl rfl⟩⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt F.1 sm.2.2.1
  · obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    have : o.isSome ∧ ∃ X, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X = o := by
      have ne : ∃ x ∈ {x : Option Pair | x.isSome = true}, x ∈ ((unif Strings).map (gaussianSample (32 * ρ.V, 1) (ρ.V, 1))).support := by
        by_contra hn
        have v := (S.samples.1 _ _ (.inl ⟨ρ, hρ, .inl rfl⟩)).1
        have one : ((unif Strings).map (gaussianSample (32 * ρ.V, 1) (ρ.V, 1))) none = 1 :=
          (PMF.apply_eq_one_iff _ _).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun y hy => by
            cases y with
            | none => rfl
            | some y => exact absurd ⟨some y, rfl, hy⟩ hn⟩)
        rw [one, ENNReal.one_le_ofReal] at v
        exact absurd (v.trans (two_le 120 (by norm_num))) (by norm_num)
      rw [given, dif_pos ne, PMF.mem_support_filter_iff] at ho
      obtain ⟨X, -, hX⟩ := (PMF.mem_support_map_iff _ _ _).1 ho.2
      exact ⟨ho.1, X, hX⟩
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 this.1
    obtain ⟨X, hX⟩ := this.2
    exact (acc ρ hρ c N).2 hc hN X y hX u
  · have ck := S.checks s ρ.nb (.inl ⟨ρ, hρ, rfl, rfl⟩) N hN
    refine ⟨fun c => min (fR s a s.bmax) (K * (s.env a * exp (s.lam * (energy c N / s.nom)) + R)),
      fun c => ⟨le_min top (by positivity), min_le_left _ _⟩, fun A hA c hc w => ?_, fun g hg key C => ?_⟩
    · have E := ck.1 c hc
      have hb : s.b (energy c N) ≤ s.bmax := Shape.b_mono F E.2
      obtain ⟨s1, s2, s3, s4⟩ := split A s ρ.L dMasked a c N (flagLaw ρ c N) w hA ok ha hb (acc ρ hρ c N).1.1 (acc ρ hρ c N).1.2
      refine ⟨s1.trans (ofReal_one_add hf).le, s2, by rwa [add_sub_cancel], ?_⟩
      rw [← ofReal_one_add (le_min top (by positivity)), ENNReal.ofReal_min, add_min]
      refine le_min (s4 _ F.bmax_pos hb le_rfl) (Shape.under_env F S.rises ha K0 (by exact_mod_cast E.1) E.2 fun b b0 b1 b2 =>
        (s4 b b0 b1 b2).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)))
      have r := S.rises s.ω a s.M b _ F.ω_pos F.ω_lt ha M1 b0 b2
      have h1 : dBar eps s.ω s.M dMasked b ≤ s.dbar dMasked := by
        unfold Shape.dbar dBar; rw [← ec_eq]; exact mul_le_mul_of_nonneg_left (by linarith [r.1]) (by positivity)
      have h2 : exp (b ^ 2) ≤ exp (s.bmax ^ 2) := exp_le_exp.2 (pow_le_pow_left₀ b0.le b2 2)
      have g0 := r.2.2.2
      unfold Lemmas.GaussianHints.fR; rw [← ec_eq, hK, hR]; gcongr
    · refine (mean_le S.picks hg ρ.hidden key C (fun c => s.lam * (energy c N / s.nom)) (u := K * s.env a) (R := K * R)
        (by positivity) (by positivity) (exp_pos _).le ck.2 fun c => (min_le_right _ _).trans (le_of_eq (by ring))).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      change _ = s.M * gb s a
      rw [hK, hR]; unfold gb Shape.gbar; ring

theorem le_most {ℓ : Line} {P : Place} (h : P ∈ ℓ.places) (f : Place → ℝ) : f P ≤ most ℓ f := by
  unfold most; generalize ℓ.places = l at h
  induction l with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)
theorem most_nonneg (ℓ : Line) (f : Place → ℝ) : 0 ≤ most ℓ f := by
  unfold most; induction ℓ.places with
  | nil => exact le_rfl
  | cons x l ih => exact ih.trans (le_max_right _ _)
theorem most_lt {ℓ : Line} {f : Place → ℝ} {r : ℝ} (h0 : 0 < r) (h : ∀ P ∈ ℓ.places, f P < r) : most ℓ f < r := by
  unfold most; generalize ℓ.places = l at h
  induction l with
  | nil => exact h0
  | cons x l ih => exact max_lt (h x List.mem_cons_self) (ih fun P hP => h P (List.mem_cons_of_mem _ hP))
theorem lines_small : ∀ ℓ ∈ lines, 2 ≤ ℓ.t ∧ ℓ.t ≤ 5 ∧ ℓ.places.length ≠ 0 := by decide +kernel
theorem place_mem {ℓ : Line} (h : ℓ ∈ lines) (j : ℕ) : ℓ.place j ∈ ℓ.places := by
  have := (lines_small ℓ h).2.2
  unfold Line.place; rw [List.getD_eq_getElem?_getD]
  cases e : ℓ.places[j]? with
  | some P => exact List.mem_of_getElem? e
  | none => cases e' : ℓ.places with
    | nil => simp [e'] at this
    | cons x l => simp
theorem y_lt_one {ω M d b : ℝ} (h : dBar eps ω M d b ≤ 1 / 2) : yOf eps ω M d b < 1 := by
  have h1 := eps_le; have e := ec_le; have e' := one_le_ec; rw [ec_eq] at e e'
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ Lemmas.Renyi.Resp.e1 eps)
  unfold yOf; linarith
theorem fF3_nonneg {ℓ : Line} {P : Place} {a : ℝ}
    (M1 : 1 < (ofPlace ℓ P).M) (m0 : 0 < delta0 P) (q0 : 0 < 1 - 1 / (ofPlace ℓ P).M - delta0 P) : 0 ≤ fF3 ℓ P a :=
  mul_nonneg (mul_nonneg (by positivity) (exp_pos _).le) (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (by linarith))
    (div_nonneg (sq_nonneg _) m0.le)) (div_nonneg (sq_nonneg _) q0.le))
theorem holdsOpen_of (S : Shared) (split : Split') (moved : Moved) (total : Total) (marks : Marks) (three : Three)
    (dith : Dithered) (step : Step) : HoldsOpen := by
  intro ℓ hℓ a ha
  have sm := lines_small ℓ hℓ
  have F := fun j => (places_fine ℓ hℓ _ (place_mem hℓ j)).1
  refine ⟨common S ha (most_nonneg _ _) (most_nonneg _ _) (fun A off y => S.cells A _ _ off y sm.1 sm.2.1) (fun V hV => ?_) (fun a b e => .inr (.inl ⟨ℓ, hℓ, .inr ⟨a, b, e, rfl⟩⟩)),
    ⟨?_, fun j => ?_⟩, ⟨vector_nonneg, dith ℓ hℓ⟩, fun j s₀ hN => ?_⟩
  · obtain ⟨j, rfl⟩ := hV
    exact ⟨by have : 50 * 1183 ^ 2 ≤ (ℓ.place j).V := (F j).2.2.1; omega, .inr (.inl ⟨ℓ, hℓ, .inl ⟨_, place_mem hℓ j, rfl⟩⟩)⟩
  · have p : 0 < most ℓ fun P => (Core.placeM P)⁻¹ := (inv_pos.2 (exp_pos _)).trans_le (le_most (place_mem hℓ 0) fun P => (Core.placeM P)⁻¹)
    exact (one_lt_inv₀ p).2 (most_lt one_pos fun P hP => inv_lt_one_of_one_lt₀ (places_fine ℓ hℓ P hP).1.one_lt_M)
  · exact inv_le_of_inv_le₀ (exp_pos _) (le_most (place_mem hℓ j) fun P => (Core.placeM P)⁻¹)
  have hP := place_mem hℓ j; have F := F j
  generalize ℓ.place j = P at *
  obtain ⟨ok, m0, q0⟩ := (rowsOk S.puts).2 ℓ hℓ P hP
  set s := ofPlace ℓ P with hs
  set d := dOpen P with hd
  set y := yOf eps s.ω s.M d s.bmax with hy
  have e1 := one_le_ec; have M1 := F.one_lt_M; have d0 : 0 ≤ d := ok.d; have mp := mP_nonneg F S.rises
  have y0 : 0 ≤ y := y_nonneg F S.rises d0
  have en := Shape.env_nonneg F S.rises ha
  set K := exp (2 * a * s.dbar d) * ec * s.M with hK
  set R := a ^ 2 * d * (mP s.ω s.M s.bmax + d * (s.M * exp (s.bmax ^ 2) / 2 + 1 / s.M)) with hR
  have K0 : 0 ≤ K := by positivity
  have R0 : 0 ≤ R := by positivity
  have eta0 : 0 ≤ eta := by unfold eta; positivity
  have ck := S.checks s P.nb (.inr ⟨ℓ, hℓ, P, hP, rfl, rfl⟩) _ hN
  refine ⟨fun c => (1 + y) ^ a * (K * (s.env a * exp (s.lam * (energy c (scaled s₀) / s.nom)) + R)) / s.M,
    fun c => by positivity, fun A hA c hc w => ?_, fun g hg key C => ?_⟩
  · have E := ck.1 c hc
    obtain ⟨s1, s2⟩ := split A s d a c (scaled s₀) Verdict (verdictLaw P c (scaled s₀)) .accept w hA ok ha (Shape.b_mono F E.2)
      (total ℓ hℓ P hP c _ E.1 E.2)
    have t := three _ a s.M (delta0 P) y eta ha M1 m0 q0 y0 eta0 s1 (marks ℓ hℓ P hP A c _ w hA E.1 E.2)
    have y1 : y < 1 := y_lt_one (ok.dbar _ F.bmax_pos le_rfl)
    have f0 : 0 ≤ fF3 ℓ P a := fF3_nonneg M1 m0 q0
    have r := Shape.under_env F S.rises ha K0 (by exact_mod_cast E.1) E.2 s2
    rw [show s.V = P.V from rfl, moved A P.V c s₀ w (by have : 50 * 1183 ^ 2 ≤ P.V := F.2.2.1; omega)] at r
    obtain ⟨l, u⟩ := abs_le.1 s1
    refine (step ℓ hℓ P hP A s₀ c w _ a (delta0 P) y _ _ ha m0 q0 y0 f0 (by positivity) t (fun z => ?_) ?_ r).trans
      (ENNReal.ofReal_le_ofReal (by have := le_most hP (fF3 ℓ · a); change _ ≤ 1 + most ℓ (fF3 ℓ · a) + _; change _ + _ / s.M ≤ _; linarith))
    · change ((onCoset A (wide 1 s.V 0) w).bind _) _ = 0 at z; rw [z] at l; simp at l; linarith
    · rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (exp_pos _)).2 ?_)
      change _ * s.M ≤ _; change s.M * (((onCoset A (wide 1 P.V 0) w).bind _) _).toReal - 1 ≤ _ at u; linarith
  · refine (mean_le S.picks hg ℓ.hidden key C (fun c => s.lam * (energy c (scaled s₀) / s.nom))
      (u := (1 + y) ^ a * K * s.env a / s.M) (R := (1 + y) ^ a * K * R / s.M)
      (by positivity) (by positivity) (exp_pos _).le ck.2 fun c => le_of_eq (by ring)).trans
      (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_most hP fun P =>
        (1 + yOf eps (ofPlace ℓ P).ω (ofPlace ℓ P).M (dOpen P) (ofPlace ℓ P).bmax) ^ a * gb3 ℓ P a)))
    change _ = (1 + y) ^ a * (exp (2 * a * s.dbar d) * (s.gbar a + a ^ 2 * d * (ec * (mP s.ω s.M s.bmax +
      d * (s.M * exp (s.bmax ^ 2) / 2 + 1 / s.M)))))
    have : s.M ≠ 0 := by linarith
    rw [hK, hR]; unfold Shape.gbar; field_simp
end Rime.Constants
