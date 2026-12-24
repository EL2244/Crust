import RimeEarned.Keygen.Witness.Claims
import RimeEarned.Witness.Rows
import RimeCapped.Proof.Any.Rows.All
import RimeCapped.Keygen.Witness.Met
/-! # Three rows meet all premises with a small factor -/
noncomputable section
namespace RimeEarned.Keys.Wit
open Classical Finset Function Real Common RimeCapped RimeCapped.Keygen RimeCapped.Keygen.Wit RimeEarned.Wit
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem found : ∀ x ∈ [(16, 4), (17, 6), (18, 12)], ∃ r ∈ Any.rows, r.number = x.1 ∧ r.Qa = 2 ^ 44 ∧ r.f1 = 1024 ∧ r.f2 = 1024 ∧ r.ns = r.K ∧
    1 ≤ x.2 ∧ r.Qa / x.2 ≤ r.Q ∧ r.nc ≤ 2 ^ 30 ∧ 0 < r.T ∧ r.shown.factor ≤ 2 ∧
    (0 < r.shape.m0 * r.variance r.X1 ∧ r.shape.m0 * r.variance r.X1 ≤ 2 ^ 11) ∧ 0 < r.shape.m0 * r.variance r.X2 ∧ r.shape.m0 * r.variance r.X2 ≤ 2 ^ 11 := by
  decide +kernel
theorem wid {v : ℚ} (h : 0 < v) (h' : v ≤ 2 ^ 11) : (1024 * √(v : ℝ)) ≠ 0 ∧ (1024 * √(v : ℝ)) ^ 2 ≤ 2 ^ 31 := by
  have p : (0 : ℝ) < v := by exact_mod_cast h
  have p' : (v : ℝ) ≤ 2 ^ 11 := by exact_mod_cast h'
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt p.le]; linarith
theorem met : Met := fun x hx => by
  obtain ⟨r, hr, n, a, f1, f2, ns, d, q, nc, T, fac, ⟨a1, a2⟩, a3, a4⟩ := found x hx
  refine ⟨r, hr, n, a, ?_⟩
  intro ρ κ
  have hN := Any.Rows.rowsFit r hr _ (Any.Wit.widest_sound r)
  obtain ⟨C⟩ : Nonempty {U : Finset (Fin r.shape.N) // #U = r.T - 1} := by
    have : ∀ r ∈ Any.rows, r.T - 1 ≤ r.shape.N := by decide +kernel
    obtain ⟨U, -, h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin r.shape.N))) (n := r.T - 1) (by simpa using this r hr)
    exact ⟨⟨U, h⟩⟩
  have F := hN C (1 / 2 ^ 60) 0
  obtain ⟨-, o, -, -, L, -⟩ := Any.Rows.losses r hr (Any.Wit.widest r) C (1 / 2 ^ 60) 0 (by norm_num)
  set G := r.sharing (Any.Wit.widest r) C
  change Any.Fit G κ _ at F
  change Any.goodTerm κ G + _ ≤ _ at o
  change exp (Any.drawLoss κ G + Any.loss G κ / κ.a + Any.endLoss κ G) ≤ _ at L
  have hh : 1 ≤ Any.holders G := by have := F.sizes.2.1; unfold Any.holders; omega
  have hm : 1 ≤ Any.most G := le_min F.sizes.1 hh
  refine ⟨F.row.1, ⟨?_, ?_, ns, by simp [price], .inl ⟨d, by simpa [price] using q⟩⟩, ?_, ?_, ?_⟩
  · show (1 - r.f1 / 2 ^ 10 : ℝ) = 0
    rw [f1]; norm_num
  · show (1 - r.f2 / 2 ^ 10 : ℝ) = 0
    rw [f2]; norm_num
  · obtain ⟨f, hf, cl⟩ := piece_ok (s1 := 1024 * ρ.σ1) (s2 := 1024 * ρ.σ2) (by have := (wid a1 a2).1; push_cast at this; exact this)
      (by have := (wid a3 a4).1; push_cast at this; exact this) (by have := (wid a1 a2).2; push_cast at this; exact this)
      (by have := (wid a3 a4).2; push_cast at this; exact this)
    rw [← show ρ.piece = _ from if_neg F.row.2.1] at cl
    have : Nonempty (Places ρ.m) := Early.nonempty_places F.row.1.sizes.2.2.1
    obtain ⟨g, hg, hg'⟩ := pair_ok ρ Ball_nonempty
    obtain ⟨D, n, p⟩ := met_gen ρ κ f g cl hg (by simp [κ, Any.Ints.choice, Ints.choice]) le_rfl (by simp [κ, Any.Ints.choice, Ints.choice]) nc
      ⟨∅, ⟨0, T⟩, toyScheme, toyKem, fun _ _ _ _ => 0, 2 ^ 24, 2 ^ 24⟩ (notMem_empty _) rfl (Nat.pow_le_pow_right (by decide) (by decide))
    exact ⟨D, _, _, n, p, rfl, rfl, p.piece ▸ hf, p.pair ▸ hg'⟩
  · have e1 : 1 ≤ κ.e1 := by
      have s := F.row.1.smoothing.2.1
      have : κ.ε ≤ 1 / 2 := s.2.trans (by norm_num)
      rw [Choice.e1, one_le_div (by linarith)]; linarith [s.1]
    have a0 : 0 < κ.a := by linarith [F.row.1.orders.2.1]
    have b : Any.bracket G κ 1 ≤ ⨆ h : Icc 1 (Any.most G), Any.bracket G κ h :=
      le_ciSup (f := fun h : Icc 1 (Any.most G) => Any.bracket G κ h) (Set.finite_range _).bddAbove ⟨1, mem_Icc.2 ⟨le_rfl, hm⟩⟩
    have off := Rows.offers_nonneg ρ
    have one : loss ρ κ ≤ ρ.Q * κ.Γ0 + (1 + 1 / 2 ^ 74) * ρ.Qa * offers ρ * (⨆ h : Icc 1 (Any.most G), Any.bracket G κ h) + 2 ^ 24 * κ.a * ρ.Qa * (κ.e1 - 1) := by
      have e : loss ρ κ = ρ.Q * κ.Γ0 + (1 + 1 / 2 ^ 74) * ρ.Qa * offers ρ * Any.bracket G κ 1 + 2 ^ 24 * κ.a * ρ.Qa * (κ.e1 - 1) := by
        simp only [loss, Any.bracket, Any.psi, Choice.psi, pow_one, Nat.cast_one, one_mul]; ring
      rw [e]; gcongr
    have two : loss ρ κ / κ.a ≤ max (Any.loss G κ / κ.a) 0 := by
      rcases le_total (loss ρ κ) 0 with h | h
      · exact le_max_of_le_right (div_nonpos_of_nonpos_of_nonneg h a0.le)
      · refine le_max_of_le_left (div_le_div_of_nonneg_right (one.trans ?_) a0.le)
        exact le_mul_of_one_le_left (h.trans one) (by exact_mod_cast hh)
    have dl : 0 ≤ Any.drawLoss κ G := by unfold Any.drawLoss; simp [κ, Any.Ints.choice, Ints.choice]; positivity
    have el : 0 ≤ Any.endLoss κ G := by have := sub_nonneg.2 e1; unfold Any.endLoss; positivity
    have four : (2 : ℝ) ^ (r.shown.factor : ℝ) ≤ 4 := by
      refine (rpow_le_rpow_of_exponent_le one_le_two (show (r.shown.factor : ℝ) ≤ 2 by exact_mod_cast fac)).trans (by norm_num)
    refine (exp_le_exp.2 two).trans ?_
    rcases le_total (Any.loss G κ / κ.a) 0 with h | h
    · rw [max_eq_right h, exp_zero]; norm_num
    · rw [max_eq_left h]; exact le_trans (exp_le_exp.2 (by linarith)) (L.trans four)
  · have g : 0 ≤ Any.goodTerm κ G := by unfold Any.goodTerm; positivity
    have p : 0 ≤ overTerm ρ := by have := Rows.offers_nonneg ρ; unfold overTerm topRate meanRate; positivity
    have : overTerm ρ ≤ Any.overTerm r.shape.ℓ G :=
      (le_mul_of_one_le_left p (one_le_pow₀ one_le_two)).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hh))
    linarith
theorem rate_true (ρ : Row) (h : ∀ x s, ρ.check x s) (D : Draws ρ) : D.passRate = ((Option.isSome <$> D.piece) true).toReal := by
  have e : Option.isSome <$> D.search 1 = Option.isSome <$> D.piece := by
    simp only [Draws.search, h, if_true, _root_.map_bind]
    refine (congrArg (D.samples >>= ·) (funext fun s => (?_ : _ = Option.isSome <$> D.piece))).trans (PMF.bind_const _ _)
    rw [← bind_pure_comp]
    exact congrArg _ (funext fun o => by cases o <;> simp)
  rw [← e, Draws.passRate]
  congr 1
  show _ = (PMF.map _ _) true
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
theorem met_of (ρ : Row) (κ : Choice) {v : ℚ} (hv : 0 < v ∧ v ≤ 2 ^ 11) (hs : ¬ ρ.stock) (e1 : ρ.σ1 = √v) (e2 : ρ.σ2 = √v) (hm : ρ.m ≤ 256) (hT : 0 < ρ.T)
    (hn : ρ.nc = 0) (k1 : κ.piece = 2816 / 2 ^ 80) (k2 : 0 < κ.nonce) (k3 : 0 ≤ κ.finer) (k4 : 0 < κ.d0) (all : ∀ x s, ρ.check x s) :
    ∃ (D : Draws ρ) (S : Samplers ρ) (W : World ρ.T), D.Near κ ∧ Premises S W D ∧ W.qG = 2 ^ 24 ∧ W.qRun = 2 ^ 24 ∧ 1 - 1 / 2 ^ 98 ≤ D.passRate := by
  obtain ⟨f, hf, cl⟩ := piece_ok (s1 := 1024 * ρ.σ1) (s2 := 1024 * ρ.σ2) (e1 ▸ (wid hv.1 hv.2).1) (e2 ▸ (wid hv.1 hv.2).1) (e1 ▸ (wid hv.1 hv.2).2)
    (e2 ▸ (wid hv.1 hv.2).2)
  rw [← k1, ← show ρ.piece = _ from if_neg hs] at cl
  have : Nonempty (Places ρ.m) := Early.nonempty_places hm
  obtain ⟨g, hg, -⟩ := pair_ok ρ Ball_nonempty
  obtain ⟨D, n, p⟩ := met_gen ρ κ f g cl hg k2 k3 k4 (hn ▸ Nat.zero_le _)
    ⟨∅, ⟨0, hT⟩, toyScheme, toyKem, fun _ _ _ _ => 0, 2 ^ 24, 2 ^ 24⟩ (notMem_empty _) rfl (Nat.pow_le_pow_right (by decide) (by decide))
  refine ⟨D, _, _, n, p, rfl, rfl, ?_⟩
  rw [rate_true ρ all D, ← p.piece]
  exact (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).1 hf
theorem metFree : MetFree := fun C => by
  have e (X : ℕ) : √((fourteen.shape.m0 : ℝ) * fourteen.variance X) = √((19 / 9 * (20 / 3) : ℚ) : ℝ) := by
    norm_num [fourteen, Any.rows, Any.Ints.variance, Any.threeOfFiveStock]
  exact met_of _ _ (v := 19 / 9 * (20 / 3)) (by norm_num) Bool.false_ne_true (e _) (e _) (show 40 ≤ 256 by decide) (show 0 < 3 by decide) rfl rfl
    (show (0 : ℝ) < 1 / 2 ^ 60 by positivity) le_rfl (show (0 : ℝ) < 1 / 2 ^ 57 by positivity) fun _ _ => trivial
end RimeEarned.Keys.Wit
