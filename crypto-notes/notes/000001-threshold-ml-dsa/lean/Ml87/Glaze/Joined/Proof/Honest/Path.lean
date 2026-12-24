import Ml87.Glaze.Joined.Proof.Honest.Provable
-- A copy of `Glaze.Joined.Proof.Honest.Path` at the constants of ML-DSA-87.
/-! # The honest run of the joined form signs with a positive chance -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest Real
open Finset hiding image
open Path (mem_indep mem_fixed_seq mem_fixed_sample mem_fixed_pure mem_fixed_each findSome_const exists_nonce)
variable {Γ : Setting} {J : Job Γ} {τ : Party Γ.ρ → Testing}

/-- Each test keeps a trial with a positive chance, for each short direction. -/
def Keeps (τ : Party Γ.ρ → Testing) : Prop := ∀ i a, ∑ t, a t ^ 2 ≤ 4101 ^ 2 → ∃ x ∈ (τ i a).support, x ≠ none
theorem keeps_untested : Keeps (Γ := Γ) fun _ => untested := fun _ _ _ => ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, nofun⟩

/-- One attempt can give a signature, where `H` has one value with an admissible challenge. -/
theorem trial_mem {S : Finset (Party Γ.ρ)} {B : Order Γ} (h : B.line ∈ lines) (hS : #S = B.line.T') {k : Public}
    (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {d : Deal Γ.ρ} {o : Out} (fit : Fit (sampleInBall o))
    (pass : ∀ i ∈ S, B.line.Passes (Γ.Δ.rest d S i) (Γ.Δ.shape B.row (Γ.Δ.rest d S i)))
    (can : ∀ i ∈ S, Possible B.line Γ.R (Γ.Δ.shape B.row (Γ.Δ.rest d S i)) (sampleInBall o)) (keeps : Keeps τ)
    {g : (z : Bytes ⊕ Ora Γ) → Hashes Γ z} (hg : ∀ x, g (.inl x) = o) :
    ∃ w, (∀ l, w l ∈ (twisting Γ.R).support) ∧ ∃ c σ, ∀ mu, some (c, some σ) ∈ (fixed g (plainAttempt S B k d mu τ 0 w)).support := by
  let P : Pick := ⟨B.rules.offset k 0, B.rules.high k 0 0, seedOf o, sampleInBall o, B.rules.cost k 0 0 (sampleInBall o)⟩
  obtain ⟨v, some⟩ := exists_hints k even P
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 some
  obtain ⟨y, y1, y2⟩ := exists_nonce k.1.2 (v - scale (sampleInBall o) d.secret.1)
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (show 0 < #S from (Rip.lineFacts h).size.1.trans_eq hS.symm)
  let Y : S → Pair := Pi.single ⟨i₀, hi₀⟩ y
  have none (i) : image k.1.2 (Y i) = 0 := by
    by_cases e : i = ⟨i₀, hi₀⟩
    · rw [e]; simpa only [Y, Pi.single_eq_same] using y2
    · simp only [Y, Pi.single_eq_of_ne e, image_zero]
  have tw (l) : ∃ w ∈ (twisting Γ.R).support, l ∈ S → ∃ p ∈ (listed (Γ.Δ.shape B.row (Γ.Δ.rest d S l))).support, ∃ r ∈ (radius p w).support,
      ∃ n : ℤ, |n| ≤ reach B.line ∧ p.1.Proves B.line w (sampleInBall o) r.1 n := by
    by_cases m : l ∈ S
    · exact (can l m).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact (twisting Γ.R).support_nonempty.imp fun w p => ⟨p, fun c => (m c).elim⟩
  choose ω hω pos using tw
  choose p hp r hr n mild proves using fun i : S => pos i i.2
  choose y' hy' rad nonce hn using fun i : S => mem_drawn (Rip.signer h even (pass i i.2) fit).honest (hp i) (hr i) (y := Y i)
    (fun t => by rw [none]; exact (by decide : (0 : Fq) ≠ -1)) (n i)
  choose t ht kept using fun i : S => keeps i (p i).1.a (by simpa [(of_listed (hp i)).2.1] using (proves i).1.2.2.1.2)
  obtain ⟨E, hE, window⟩ := exists_coin h (s := ∑ i, n i) ((abs_sum_le_sum_abs ..).trans
    ((sum_le_card_nsmul _ _ _ fun i _ => mild i).trans_eq (by rw [card_univ, Fintype.card_coe, nsmul_eq_mul, hS])))
  have sum : ∑ i, cells (image k.1.2 (y' i).2) = 0 := sum_eq_zero fun i _ => by rw [nonce, none]; exact funext fun t => by simp [cells]
  have first : modp (∑ i, (y' i).2.1) + scale (sampleInBall o) (modp d.secret.1) = modp v := by
    simp only [nonce]
    rw [← Prod.fst_sum, sum_pi_single', if_pos (mem_univ _), y1]
    exact funext fun i => by simp only [modp, Pi.add_apply, Pi.sub_apply, Int.cast_sub, cast_scale]; exact sub_add_cancel ..
  refine ⟨ω, hω, P.cost, σ, fun mu => ?_⟩
  unfold plainAttempt
  refine mem_fixed_sample p (mem_indep hp) (mem_fixed_sample E hE (mem_fixed_sample y' (mem_indep hy') ?_))
  rw [sum]
  refine mem_fixed_seq (.some P) (by
    erw [steered_const g (hash := (world Γ).hash) (fun x => congrArg PMF.pure (hg x)) fit]; exact (PMF.mem_support_pure_iff ..).2 rfl) ?_
  dsimp only [P] at hσ ⊢
  refine mem_fixed_sample n (mem_indep hn) (mem_fixed_sample t (mem_indep ht) (mem_fixed_pure ?_))
  rw [if_pos ((add_zero E.1).symm ▸ window), if_pos fun i => ⟨(rad i).symm ▸ proves i, kept i⟩, first, hσ]

/-- **The blocks can give a signature**, under a matrix with even cosets and rests that pass, if an honest proof fails with a chance of at most one half. -/
theorem blocks_mem (h : J.B.line ∈ lines) (hS : #J.S = J.B.line.T') (B : 0 < J.B.blocks) {k : Public} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2)
    {d : Deal Γ.ρ} (pass : ∀ i ∈ J.S, J.B.line.Passes (Γ.Δ.rest d J.S i) (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i)))
    (fail : ∀ κ c, Short κ → Fit c → ∑ t, polyMul (selfAdjoint κ) c t ^ 2 ≤ J.B.line.b ^ 2 → failure J.B.line Γ.R κ c True ≤ .ofReal (1 / 2)) (keeps : Keeps τ) :
    ∃ o, Fit (sampleInBall o) ∧ ∀ g : (z : Bytes ⊕ Ora Γ) → Hashes Γ z, (∀ x, g (.inl x) = o) → ∃ σ, some σ ∈ (fixed g (J.blocks k d τ 0)).support := by
  obtain ⟨o, fit⟩ := exists_fit_out
  refine ⟨o, fit, fun g hg => ?_⟩
  obtain ⟨w, hw, c, σ, hσ⟩ := trial_mem h hS even fit pass (fun i hi => possible_of_fail h (Rip.signer h even (pass i hi) fit).honest.1.2.2.1
    (fail _ _ (pass i hi).1 fit (Rip.room h (pass i hi) fit))) keeps hg
  obtain ⟨mu, hmu⟩ := (fixed g (digest (world Γ).hash k.pk J.M)).support_nonempty
  have spin (l) : ((w l).1, padWith 0 fun _ : Fin J.B.K => (w l).2) ∈ (spinning Γ.R J.B.K).support := by
    obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 (hw l)
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine (PMF.mem_support_bind_iff ..).2 ⟨a, ha, (PMF.mem_support_bind_iff ..).2
      ⟨fun _ => (w l).2, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 ?_⟩⟩
    rw [(PMF.mem_support_pure_iff ..).1 m]
  refine ⟨σ, mem_fixed_seq mu hmu (mem_fixed_seq (fun _ => some (some σ)) (mem_fixed_each fun _ => mem_fixed_sample _ (mem_indep spin)
    (mem_fixed_seq (fun _ => some (c, some σ)) (mem_fixed_each fun n => ?_) (mem_fixed_pure (called_const (lines_coin _ h).2.2.2.2.1 ..))))
    (mem_fixed_pure (findSome_const B rfl)))⟩
  simpa only [Spin.at, padWith, n.2, dif_pos] using hσ mu
/-- **The plain experiment can give a signature** under each good key, with random oracles. -/
theorem plain_mem {R Z tail fail : ℝ} {Qa Qs} (lines : Γ.OnLines) (sound : Γ.Sound R) (chances : Chances J.B.line Γ.R Z tail fail) (half : fail ≤ 1 / 2) (fits : J.Fits Qa Qs)
    (B : 0 < J.B.blocks) {a : Rho × Mat} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2) {d} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) (keeps : Keeps τ) :
    ∃ σ, ((a, image a.2 d.secret), some σ) ∈ ((world Γ).env.law (J.plain τ)).support := by
  obtain ⟨o, -, h⟩ := blocks_mem (k := (a, image a.2 d.secret)) (lines.2 _) fits.1 B even
    (sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S _ fits.1 fits.2.2.2.2)
    (fun κ c s f r => (chances.fail κ c s f r).trans (ENNReal.ofReal_le_ofReal half)) keeps
  let g : (z : Bytes ⊕ Ora Γ) → Hashes Γ z := fun | .inl _ => o | .inr z => z.law.support_nonempty.some
  obtain ⟨σ, hσ⟩ := h g fun _ => rfl
  exact ⟨σ, pos_of_fixed_random (g := g) (by
    rintro (_ | z)
    exacts [PMF.mem_support_uniformOfFintype (α := Out) _, z.law.support_nonempty.some_mem]) _ _ (by
    unfold Job.plain
    exact mem_fixed_sample a (PMF.mem_support_uniformOfFintype a) (mem_fixed_sample d hd (mem_fixed_seq _ hσ (mem_fixed_pure rfl))))⟩

/-- A signature that a run can return comes, valid, with a positive chance, if the verifier refuses none. -/
theorem signs_pos {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {E : Env O RO} {M : Model 𝒮} {C} {A : Adversary 𝒮 (Option Sig)} {msg k σ}
    (m : (k, some σ) ∈ (E.law ((fun r => (r.2.log.pub.1, r.1)) <$> M.play C A)).support)
    (correct : M.adv E C (returns msg fun ok _ => ¬ ok) A = 0) {P : Public → Prop} (hP : P k) : 0 < M.adv E C (returns msg fun ok k => ok ∧ P k) A := by
  obtain ⟨s, hs, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, m, e⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨⟨⟨r, w⟩, u⟩, hr, rfl⟩ := mem_lawWith_map.1 m
  obtain ⟨rfl, rfl⟩ : w.log.pub.1 = k ∧ r = some σ := Prod.ext_iff.1 e
  obtain ⟨ok, hok⟩ := (lawWith E.answer (𝒮.verify w.log.pub w.log.pub.1.pk msg σ) u).support_nonempty
  have mem (F : Prop → Public → Prop) (hF : F ok.1 w.log.pub.1) : True ∈ (E.law (M.game C (returns msg F) A)).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨s, hs, (PMF.mem_support_map_iff ..).2 ⟨(_, ok.2), mem_lawWith_seq.2 ⟨_, hr, mem_lawWith_map.2 ⟨ok, hok, rfl⟩⟩, eq_true hF⟩⟩
  have good : ok.1 := by
    by_contra c
    exact mem (fun ok _ => ¬ ok) c (((ENNReal.toReal_eq_zero_iff _).1 correct).resolve_right (PMF.apply_ne_top _ _))
  exact ENNReal.toReal_pos (mem (fun ok k => ok ∧ P k) ⟨good, hP⟩) (PMF.apply_ne_top _ _)

theorem signsUnder_of (runs : Runs) (correct : Correct) : SignsUnder := fun Γ _ _ _ _ Qa Qs C J lines sound chances half fits B _ even _ hd => by
  obtain ⟨_, m⟩ := plain_mem lines sound chances half fits B even hd keeps_untested
  exact signs_pos ((congrArg (_ ∈ PMF.support ·) (runs Γ Qa Qs C J lines fits).1).mpr m) (correct Γ Qa Qs C J).1 rfl

end Glaze.Game.Joined.Run
