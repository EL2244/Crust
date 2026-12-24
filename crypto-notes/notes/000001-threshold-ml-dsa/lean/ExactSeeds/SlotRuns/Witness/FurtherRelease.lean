import ExactSeeds.SlotRuns.Main
import ExactSeeds.Witness.FurtherOften
/-! # Honest parties on slots release a signature

`StockLoop` ties an honest run on slots to passes of the stock signer, up to the chance that a coin meets a node. A lower bound on the chance of a
stock pass then gives a lower bound on the chance of a release, in any slots that a request names. It lies far above this loss. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open ExactSeeds.Proof (muOf passValue pass_accepted law_stock pass_clear real_over mean_realDraw nonce_range near_leakW near_leakY
  keptOf_leakY freshOf_leakY)
open ExactSeeds.Proof.Loop (capped cappedPass_eq pass_of_capped expected_eq law_sample_seq law_pure)
open LowerBounds.Exact (fixedHash cAt)
open Further (chance calm Regular)

/-- A stock pass signs on a nonce on which a part overflows its test slots with chance at most `0.195356 δ + ε_w`. -/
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
  {x : Completes.Session Γ ρ} (known : G.Streams) (points : G.H → G.Wires) (plan : G.Plan)
variable (s) in
/-- The coordinator outputs a signature on `msg` that the game counts as given and that the stock verifier accepts. -/
def Released (msg : Bytes) (o : Completes.Outcome) : Prop :=
  ∃ σ, o.1 = some σ ∧ (msg, σ) ∈ o.2.1 ∧ accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True
variable (C cap s x) in
/-- The chance that the honest coordinator on slots, with one attempt and one gate in the slots `plan`, ends in such a release. -/
def releaseChance : ℝ :=
  ((outcome H E C cap a s (sign H E C (a, image a.2 s) known points x plan 1 1)).toOuterMeasure {o | Released H a s x.msg o}).toReal
variable (F : Completes.Fits C s x) (V : G.Valid) (c : C ⊆ G.plus.1) (cp : 1 ≤ cap) (l : 1 ≤ G.most)
include F V c cp l
/-- One attempt on slots is released as often as a stock pass signs, less the terms for overflows, for the matrix and for coins. -/
theorem releases (most : G.most ≤ 2 ^ 16) : chance H a.2 s (muOf H (.of a (image a.2 s)) x.msg) -
    (0.195356 * Γ.σ.delta + wide Γ.setting.B a.2) - G.nodeChance ≤ releaseChance H E C cap a s x known points plan := by
  have near := stock_loop H E Γ G ρ C cap a s x known points plan 1 1 F V c one_pos le_rfl cp l most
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
/-- **A release on slots.** Take the test slots and sizes of the design and a matrix that meets the premise `Regular`. One attempt of an honest run on
slots then ends in a release with chance at least 0.177 times the share of calm challenges, less `2⁻⁶⁹`. -/
theorem releases_often (slots : Γ.σ = design) (z : G.Sized) (deep : G.deep ≤ 4) (r : Regular Γ.setting.B a.2) :
    0.177 * calm H (image a.2 s) (muOf H (.of a (image a.2 s)) x.msg) - 1 / 2 ^ 69 ≤ releaseChance H E C cap a s x known points plan := by
  refine le_trans ?_ (releases H E a known points plan F V c cp l z.most)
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
/-- **The premises can be met.** Take four holders, all online, with at most one corrupt, two approvers, the short schedule, a round of approval
and the late mark. On two slots there are an engine at the sizes of the design and a matrix. The engine admits all layouts and packs Top,
Fetch, Low and Release, has short verdicts if `brief` is set, and meets all premises of the claims once `C⁺` is chosen. For every hash, message, rule,
pair of approvers and choice of slots, and each key with `s₁ = 0` and `s₂` in `[-4, 4]`, one attempt of an honest run ends in a release with chance at
least 0.176. -/
theorem releases_met (direct brief : Bool) : ∃ (Γ : Profile) (G : Engine Γ) (A : Mat), Γ.σ = design ∧ Γ.N = 4 ∧ Γ.T = 4 ∧ Γ.f = 1 ∧
    Γ.approvers = 2 ∧ Γ.fast ∧ Γ.approval ∧ Γ.late ∧ G.kappa = 2 ∧ G.Sized ∧ (∀ L, G.admits L) ∧ G.direct = direct ∧
    (brief → Fintype.card (G.Vd .two) = 2 ^ 160 ∧ Fintype.card (G.Vd .short) = 1021 ^ 16 ∧ Fintype.card (G.Vd .long) = q ^ 7) ∧
    (∀ c y, G.packs c y ↔ Packable Γ c y) ∧ ∀ C : Finset G.H, #C ≤ 1 → ∃ U, let G' : Engine Γ := { G with plus := U }
      G'.Fits C (least brief) ∧ ∀ (H : Bytes → Out) (E : Rho → Mat) (ρ : Rule) (z : ρ.Z) (msg : Bytes) (S : Finset G.H) (rho : Rho)
        (s₂ : Vec 6 ℤ) (known points plan), #S = 2 → size s₂ ≤ 4 →
        0.176 ≤ releaseChance (G := G') H E C 1 (rho, A) (0, s₂) ⟨univ, univ, S, msg, z, 0⟩ known points plan := by
  obtain ⟨Γ, v, σ, f, N, M, T, ap, fast, appr, late, -, room, few, opens⟩ := profiles_met (1, 4, 2) (by simp)
  dsimp only at f N M T ap room few opens
  obtain ⟨G, z, most, -, -, two, deep, -, -, all, dir, packs, -, cut, fits⟩ := premises_met Γ 2 true true direct brief v σ (by decide)
    (by omega) (fun _ => ⟨by omega, room, few⟩) fun _ _ _ O k S _ h => (opens O k S).2 (.inr h)
  obtain ⟨A, r⟩ : ∃ A, Regular ((Γ.f + 1) * 1023) A := by
    by_contra n
    have := usual Γ.f (by omega)
    rw [expect_congr rfl fun A _ => if_neg fun k => n ⟨A, k⟩, expect_const univ_nonempty] at this
    norm_num at this
  refine ⟨Γ, G, A, σ, N, T, f, ap, fast, appr, late, two, z, all, dir, cut, by simpa using packs, fun C hC => ?_⟩
  obtain ⟨U, fits⟩ := fits C (f ▸ hC)
  refine ⟨U, fits, fun H E ρ y msg S rho s₂ known points plan hS k => ?_⟩
  have u : #(univ : Finset (Fin Γ.N)) = 4 := by rw [card_univ, Fintype.card_fin, N]
  refine le_trans ?_ (releases_often (G := { G with plus := U }) H E (rho, A) known points plan
    ⟨v, f ▸ hC, ⟨u.trans M.symm, subset_rfl, u.trans T.symm, subset_univ _, hS.trans ap.symm⟩, by simp, by simp [size], k⟩ fits.engine
    fits.corrupt le_rfl (most ▸ Nat.two_pow_pos 16) σ ⟨z.two, z.short, z.long, z.digest, z.mac, z.most⟩ deep.le r)
  rw [ExactSeeds.Witness.calm_no_first H A _ k]
  norm_num
end ExactSeeds.SlotRuns.Witness
