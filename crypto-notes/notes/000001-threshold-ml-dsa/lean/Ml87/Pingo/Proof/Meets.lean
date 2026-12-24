import Ml87.Pingo.Proof.Exact
import Ml87.Pingo.Proof.Base.Coin.Lack
/-! # Pingo on ML-DSA-87 meets the premises of the game on attempts -/
noncomputable section
namespace Ml87.Pingo.Proof
open MeasureTheory Finset Classical _root_.Pingo JointTest JointTest.Proof Coin Scores Scores.Proof
open Common
open _root_.Pingo.Relation (dev)
open scoped ENNReal

theorem even_mono {ε s1 s2 t1 t2 : ℝ} {A : Mat} (h : Smoothing.Even ε s1 s2 A) (h1 : s1 ≤ t1) (h2 : s2 ≤ t2) :
    Smoothing.Even ε t1 t2 A := fun w u a b => h w u (fun i => h1.trans (a i)) fun i => h2.trans (b i)

theorem total_eq' {Γ : Family} {C : Finset (Party Γ)} (h : Handed Γ) (listed : Team Γ → Prop)
    (A : {A // listed A}) : (test Γ C h listed).total A = flaggedTotal Γ.row (honest C A.1) := ext_mean fun g => by
  simp only [flaggedTotal, mean_bind', mean_pure']
  exact mean_comm _ _ _

theorem meets : Meets := by
  rintro ⟨r, b, tw, X, rules⟩ C h listed Z α t (hr : (r, b) ∈ rows) hC hZ a2 a28 ht lacks tails
  let Γ : Family := ⟨r, b, tw, X, rules⟩
  change (test Γ C h listed).Meets (Good Γ C h listed) (figures r Z α t)
  have fa : r.f + 1 ≤ r.active := (sized hr).active.1
  have a17 : r.active ≤ 17 := (sized hr).active.2.trans (sized hr).corrupt.2.2.2
  obtain ⟨v1, v2⟩ := variances_ge hr
  have h1 : (1 / 2 ^ 110 : ℝ) < 1 := by norm_num
  have k1 := one_le_mul_of_one_le_of_one_le cut_ge smooth_ge
  have card : ∀ A : {A // listed A}, #(A.1.1 \ C) ≤ r.active := fun A => (card_le_card sdiff_subset).trans_eq A.1.2
  -- the signers of an attempt
  let P (κ : Dealt Γ) (A : {A // listed A}) (c : ↥(A.1.1 \ C) → Chal) (i : ↥(A.1.1 \ C)) := party r b (κ.2 i A.1.1) (c i)
  let μ (A : {A // listed A}) (s : ↥(A.1.1 \ C) → tw.W) (i : ↥(A.1.1 \ C)) := latent' 257 (tw.turn (s i)) (tw.shift (s i))
  have hb : ∀ A s i, Bounded (cutFactor * (1 + 2⁻¹ ^ 110)) (μ A s i) := fun A s i => latentFloor.2 _ _
  have hon : ∀ κ k, Good Γ C h listed κ k → ∀ A c, (∀ i, Fit (c i)) →
      AllHonest (images k.1.2) (1 / 2 ^ 110) (dev r) (P κ A c) fun _ i => (P κ A c i).chal := fun κ k g A c hc _ i =>
    ⟨rfl, honest_of hr g.2 ((g.1 A.1 A.2).2 i i.2) (hc i)⟩
  have joint : ∀ κ k, Good Γ C h listed κ k → ∀ A s c, (∀ i, Fit (c i)) → (test Γ C h listed).joint κ k A s c =
      (withCoin r (attempt (images k.1.2) (P κ A c) (fun _ i => (P κ A c i).chal) (μ A s))).map
        fun x => (fun i => parts (x.1 i), x.2) := fun κ k g A s c hc => by
    have := fun i => (hb A s i).1
    have both : ∀ i : ↥(A.1.1 \ C), (do
        let d ← (test Γ C h listed).draw κ k A i (s i)
        pure (d.2, (← (test Γ C h listed).score κ k A i d.1 (c i)).1) : PMF _) =
        (signer (images k.1.2) (P κ A c i) (μ A s i)).map fun z => (parts z.1, z.2) := fun i => ext_mean fun φ => by
      simp only [mean_bind', mean_pure', mean_map', mean_map]
      exact mean_both h1 (hon κ k g A c hc (fun _ => 0) i).2 (s i) fun y n => φ (parts y, n)
    rw [Test.joint, funext both, indep_map, attempt_fixed h1 (hon κ k g A c hc)]
    exact ext_mean fun φ => by simp only [withCoin, mean_bind', mean_pure', mean_map]; rfl
  refine ⟨⟨k1, hZ, one_lt_two.trans_le a2, Real.one_le_exp (by positivity), ht, by simp [figures], by norm_num [figures],
    fun _ => Real.le_sqrt_of_sq_le (by linarith), fun _ => Real.le_sqrt_of_sq_le (by linarith)⟩, fun A => ⟨?_, card A⟩, fun κ k g A => (g.1 A.1 A.2).1,
    fun κ k g _ => even_mono g.2 ?_ ?_, fun κ k g A i hi s w => ?_, fun κ k g A s c hc w v => ?_, fun κ k g A s c hc => ?_,
    fun A e c hc => ?_, fun A e c hc ω v => ?_⟩
  · refine card_pos.1 (lt_of_lt_of_le ?_ (le_card_sdiff C A.1.1))
    rw [A.1.2]; exact Nat.sub_pos_of_lt (hC.trans_lt fa)
  · rw [le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; linarith
  · rw [le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  · -- the image
    have z := honest_zero hr g.2 ((g.1 A.1 A.2).2 i hi)
    have := (latentFloor.2 (tw.turn s) (tw.shift s)).1
    rw [← mean_ind_eq]
    simp only [mean_map', mean_map]
    refine (mean_drawn h1 z.2.1 z.2.2 s fun y => ind (image k.1.2 (parts y) = w)).trans_le ?_
    refine (lintegral_mono fun g => ?_).trans ((lintegral_const _).trans_le (by rw [measure_univ, mul_one]))
    have f := (JointTest.Proof.imageFlat _ _ _ _ _ _ g (good_nonempty k.1.2) h1 z.2.1 z.2.2).1 w
    rw [← mean_ind_eq, mean_map, ← inside_eq] at f
    exact f.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (zero_le_one.trans smooth_ge) cut_ge)) _)
  · -- images and the sum
    have := fun i => (hb A s i).1
    rw [joint κ k g A s c hc, PMF.map_comp, total_eq', ← Fintype.card_coe]
    simp only [← evenMass_eq k.1.2]
    exact (shown _ _ _ _ _ _ _ _ _ _ _ r h1 (hon κ k g A c hc) (hb A s)).2.1 w v
  · -- a release
    have := fun i => (hb A s i).1
    have hh := hon κ k g A (fun _ => c) fun _ => hc
    obtain ⟨Ξ, small, mass⟩ := release _ _ _ _ _ _ _ _ _ (by norm_num) (by
      rw [Fintype.card_coe]; exact ((card A).trans a17).trans (by norm_num)) hh
    let E : (↥(A.1.1 \ C) → Nonce) ≃ (↥(A.1.1 \ C) → Pair) := Equiv.piCongrRight fun _ => partsEquiv ℤ
    have Q : ∀ w, (test Γ C h listed).onCosets κ k A c w =
        (released (images k.1.2) (P κ A fun _ => c) (fun _ i => (P κ A (fun _ => c) i).chal) w).map E := fun w => by
      rw [Test.onCosets, released]
      exact (congrArg indep (funext fun i : ↥(A.1.1 \ C) => (onCoset_pairs hr k.1.2 (κ.2 i A.1.1) c (w i)).symm)).trans (indep_map _ _)
    refine ⟨fun y v => .ofReal (Ξ (E.symm y) v), fun w v => ?_, fun y v => ?_⟩
    · rw [Q, mean_map]
      simp only [Equiv.symm_apply_apply]
      exact (small w v).2.2.2 α a2 a28
    · obtain ⟨y, rfl⟩ := E.surjective y
      intro w
      have e := Scores.Proof.map_equiv_apply (E.prodCongr (Equiv.refl (ℤ × Bool))) (withCoin r (attempt (images k.1.2) (P κ A fun _ => c)
        (fun _ i => (P κ A (fun _ => c) i).chal) (μ A s))) (E y, v, true)
      rw [joint κ k g A s _ fun _ => hc, Q, Scores.Proof.map_equiv_apply, ← Fintype.card_coe]
      simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
        Equiv.refl_apply] at e ⊢
      refine e.trans_le ?_
      simp only [← evenMass_eq k.1.2]
      exact mass _ _ r (hb A s) y v
  · -- the tail
    refine le_trans (mean_mono _ fun ω _ => ?_) (tails A.1 e c hc)
    rw [total_eq']
    simp only [flaggedTotal, Row.flagged, flagged, mean_bind', mean_pure', mean_map]
    refine mean_mono _ fun n _ => mean_le _ fun b _ => ind_mono fun ⟨⟨π, hπ, win⟩, no⟩ => ⟨fun j hj => ⟨_, hπ j hj⟩, fun small => no ?_⟩
    obtain ⟨lo, hi⟩ := between hπ
    have u1 := abs_le.1 (Coin.Proof.units_le small.1)
    have u2 := abs_le.1 (Coin.Proof.units_le small.2)
    rw [add_assoc] at win
    obtain ⟨f, val⟩ := Coin.Proof.window_int (r := Γ.row) (apart hr) b (x := n + ∑ j ∈ A.1.1 ∩ C, π j) (by omega) (by omega) win
    obtain ⟨w0, w1⟩ := win
    have w0' := (Nat.cast_le (α := ℤ)).2 w0; have w1' := (Nat.cast_lt (α := ℤ)).2 w1
    simp only [Row.coin] at val
    rw [val] at w0' w1'
    exact ⟨decide_eq_true f, fun j hj => ⟨_, hπ j hj⟩, by omega, by omega⟩
  · -- the tilted draw
    have s1 : tsum (tilt C A.1 e c) ≤ .ofReal Z := by
      rw [tsum_tilt, show Z = 1 + (Z - 1) by ring, ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hZ), ENNReal.ofReal_one]
      exact add_le_add_right (lacks A.1 e c hc) 1
    have s0 : tsum (tilt C A.1 e c) ≠ 0 := by rw [tsum_tilt]; simp
    have st := ne_top_of_le_ne_top ENNReal.ofReal_ne_top s1
    have key : tilt C A.1 e c (ω, v) ≤ .ofReal Z * (test Γ C h listed).tilted A e c (ω, v) := by
      have : (test Γ C h listed).tilted A e c = .normalize _ s0 st := dif_pos (And.intro s0 st)
      rw [this, PMF.normalize_apply, mul_left_comm]
      refine le_mul_of_one_le_right' ?_
      rw [← ENNReal.mul_inv_cancel s0 st]; exact mul_le_mul_left s1 _
    refine ⟨le_trans ?_ key, fun safe => le_trans ?_ key⟩
    · rw [total_eq', map_fst_flaggedTotal]; exact mul_le_mul_right le_self_add _
    · refine mul_le_mul_right ?_ _
      simp only [lackAt, if_pos safe.1]
      exact ((Coin.Proof.lack r _).1 _ _).1 v safe.2.1 safe.2.2

end Ml87.Pingo.Proof
