import ExactSeeds.Shares.Main
import ExactSeeds.Shares.Witness.FurtherMacsRun
import ExactSeeds.Shares.Witness.Engine
import ExactSeeds.Witness.FurtherOften
/-! # Honest parties on shares release a signature

`StockLoop` ties an honest run on shares to passes of the stock signer, up to the chance that a coin meets a node. A lower bound on the chance of a
stock pass then gives a lower bound on the chance of a release. It lies far above this loss. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open ExactSeeds.Proof (muOf passValue pass_accepted law_stock pass_clear real_over mean_realDraw nonce_range near_leakW near_leakY
  keptOf_leakY freshOf_leakY)
open ExactSeeds.Proof.Loop (capped cappedPass_eq pass_of_capped expected_eq law_sample_seq law_pure)
open LowerBounds.Exact (fixedHash cAt)
open Further (chance calm Regular)

/-- A stock pass signs on a nonce on which a part overflows its slots with chance at most `0.195356 δ + ε_w`. -/
theorem capped_often (H : Bytes → Out) (σ : Slots) (B : ℕ) (A : Mat) {s : Pair} (mu : Bytes) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) :
    chance H A s mu ≤ (mean (nonce 5) fun y => ind (capped H σ A s mu y ≠ none)).toReal + (0.195356 * σ.delta + wide B A) := by
  rw [chance, ← mean_ind, law_stock H A s mu split, mean_map]
  refine toReal_le_add_ofReal (mean_ind_ne_top _ _) (add_nonneg (mul_nonneg (by norm_num) (ExactSeeds.Proof.overDelta_nonneg _))
    (ExactSeeds.Proof.wide_nonneg ..)) ((mean_le_add_bad _ (B := fun y => σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) ∧
      passValue H A s mu y ≠ none) (fun _ => ind_le_one _) fun y _ n => ind_mono fun c => ?_).trans (add_le_add le_rfl (le_trans ?_
      (real_over middle_low middle_nonce (eW := fun a => scale (cAt H mu a) s.2) (eY := fun a => scale (cAt H mu a) s.1)
        (fun a => Regularity.abs_scale_key _ k2) (fun a => Regularity.abs_scale_key _ k1) σ B A))))
  · rwa [capped, if_neg fun b => n ⟨b, c⟩]
  rw [mean_realDraw]
  refine mean_ind_mono _ fun y hy ⟨b, c⟩ => ?_
  obtain ⟨pw, py⟩ := pass_clear H A s mu exact k1 k2 (nonce_range hy) c
  refine ⟨pw, py, ?_⟩
  unfold Slots.Over at b ⊢
  rw [near_leakW _ _ 0, keptOf_leakY, freshOf_leakY, near_leakY _ _ (keptOf 0), near_leakY _ _ (freshOf 0)]
  exact b

variable (H : Bytes → Out) (E : Rho → Mat) {Γ : Profile} {G : Engine Γ} {ρ : Rule} {C : Finset G.H} {cap : ℕ} (a : Rho × Mat) {s : Pair}
  {x : Completes.Session Γ ρ} (known : G.Streams) (points : G.H → G.Wires)
variable (s) in
/-- The coordinator outputs a signature on `msg` that the game counts as given and that the stock verifier accepts. -/
def Released (msg : Bytes) (o : Completes.Outcome) : Prop :=
  ∃ σ, o.1 = some σ ∧ (msg, σ) ∈ o.2.1 ∧ accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True
variable (C cap s x) in
/-- The chance that the honest coordinator on shares, with one attempt and one gate, ends in such a release. -/
def releaseChance : ℝ :=
  ((outcome H E C cap a s (sign H E C (a, image a.2 s) known points x 1 1)).toOuterMeasure {o | Released H a s x.msg o}).toReal
variable (F : Completes.Fits C s x) (V : G.Valid) (c : C ⊆ G.plus.1) (cp : 1 ≤ cap) (l : 1 ≤ G.most)
include F V c cp l
/-- One attempt on shares is released as often as a stock pass signs, less the terms for overflows, for the matrix and for coins. -/
theorem releases (most : G.most ≤ 2 ^ 16) : chance H a.2 s (muOf H (.of a (image a.2 s)) x.msg) -
    (0.195356 * Γ.σ.delta + wide Γ.setting.B a.2) - G.nodeChance ≤ releaseChance H E C cap a s x known points := by
  have near := stock_loop H E Γ G ρ C cap a s x known points 1 1 F V c one_pos le_rfl cp l most
  rw [statDist_comm, Nat.cast_one, one_mul] at near
  have gap := (event_le_add_statDist _ _ {o | Released H a s x.msg o}).trans (add_le_add le_rfl near)
  refine sub_le_iff_le_add.2 (le_trans (sub_le_iff_le_add.2 ((capped_often H Γ.σ Γ.setting.B a.2 _ F.short.1 F.short.2).trans
    (add_le_add (ENNReal.toReal_mono (event_ne_top _ _) ?_) le_rfl))) gap)
  rw [← mean_ind, expected_eq, mean_map, cappedPass_eq, firstSome, bind_assoc, law_sample_seq, mean_bind]
  refine mean_mono _ fun y _ => ?_
  rw [pure_bind]
  cases e : capped H Γ.σ a.2 s _ y with
  | none => exact (ind_neg (not_not.2 rfl)).le.trans zero_le
  | some σ =>
    rw [Option.elim_some, law_pure, mean_pure]
    exact ind_mono fun _ => ⟨σ, rfl, ⟨σ, rfl, rfl⟩, pass_accepted H a F.short.2 _ (pass_of_capped e)⟩
/-- **A release on shares.** Take the slots and sizes of the design and a matrix that meets the premise `Regular`. One attempt of an honest run on
shares then ends in a release with chance at least 0.177 times the share of calm challenges, less `2⁻⁶⁹`. -/
theorem releases_often (slots : Γ.σ = design) (z : G.Sized) (deep : G.deep ≤ 4) (r : Regular Γ.setting.B a.2) :
    0.177 * calm H (image a.2 s) (muOf H (.of a (image a.2 s)) x.msg) - 1 / 2 ^ 69 ≤ releaseChance H E C cap a s x known points := by
  refine le_trans ?_ (releases H E a known points F V c cp l z.most)
  have p := (often H a.2 s (muOf H (.of a (image a.2 s)) x.msg) F.short.1 F.short.2).2
  have d := design_delta.2
  have n := node_figure Γ G z deep
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg a.2
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg a.2
  have e : (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 + 1 / 2 ^ 249 : ℝ) ≤ 1 / 2 ^ 69 := by norm_num
  rw [Regular] at r
  rw [slots]
  linarith
omit F V c cp l
/-- **The premises can be met.** Among three holders with holder 0 corrupt there are an engine at the sizes of the design that meets all premises of
the claims, and a matrix. For every hash, message and rule, and each key with `s₁ = 0` and `s₂` in `[-4, 4]`, one attempt of an honest run on
shares ends in a release with chance at least 0.176. -/
theorem releases_met : ∃ (G : Engine (three design)) (A : Mat), G.Fits {0} (q ^ 11) ∧ G.Sized ∧
    ∀ (H : Bytes → Out) (E : Rho → Mat) (ρ : Rule) (z : ρ.Z) (msg : Bytes) (rho : Rho) (s₂ : Vec 6 ℤ) (known points), size s₂ ≤ 4 →
      0.176 ≤ releaseChance (G := G) H E {0} 1 (rho, A) (0, s₂) ⟨univ, univ, {0, 1}, msg, z, 0⟩ known points := by
  have h := by_pairs (three_valid design) ⟨{0}, rfl⟩ rfl rfl
  obtain ⟨A, r⟩ : ∃ A, Regular ((1 + 1) * 1023) A := by
    by_contra n
    have := usual 1 (by norm_num)
    rw [expect_congr rfl fun A _ => if_neg fun k => n ⟨A, k⟩, expect_const univ_nonempty] at this
    norm_num at this
  refine ⟨_, A, ⟨three_valid _, h.valid, subset_rfl, by norm_num, least_K⟩, h.sized, fun H E ρ z msg rho s₂ known points k => ?_⟩
  refine le_trans ?_ (releases_often H E (rho, A) known points ⟨three_valid _, by simp, by simp, by simp, by simp [size], k⟩ h.valid
    subset_rfl le_rfl (Nat.two_pow_pos 16) rfl h.sized le_rfl r)
  rw [ExactSeeds.Witness.calm_no_first H A _ k]
  norm_num
end ExactSeeds.Shares.Witness
