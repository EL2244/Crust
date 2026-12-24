import MoulinCores.Proof.Rate.Ends
import MoulinCores.Proof.Join.Figures
import MoulinCores.Proof.Verdict.Threshold
import Common.Smoothing.Proof.Image

/-! # The rate under one key and one function in place of the hash -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {N : Counts} (v : Choices p)

/-- One attempt. The result says that it has failed. -/
def trial (H : Bytes → Out) (k : Public) (msg : Bytes) : OnVault p Prop := prepare v >>= fun _ => finish p H k msg
/-- The chance that the format holds inside the window, at least, over the terms. -/
def margin (p : Profile) (t : Vec 6 Fq) (c : Chal) : ℝ≥0∞ :=
  mean (each p.T fun _ => unif (Vec 6 Fq)) fun d => 1 - failing p (errorOf p d + scale c (low t))
theorem margin_le (t : Vec 6 Fq) (c : Chal) : margin p t c ≤ 1 := mean_le_one _ fun _ => tsub_le_self

/-! ## The batch beside the blind vault -/
section Idle
variable (k : Public)
/-- The blind vault on the calls before the message. -/
def idle (x : Ask p) (arc : Name → High) := blindAnswer k x {} arc
theorem idle_eq (x : Ask p) (h : Early x) (s : Seen p) (arc : Name → High) : blindAnswer k x s arc = idle k x arc := by
  cases x <;> first | exact h.elim | simp only [idle, blindAnswer, Seen.reply]
theorem idle_blocks (l : List p.Slot) (arc : Name → High) :
    lawWith (idle k) (l.forM fun b => call (R := Ask.Reply) (Ask.block ((2, 0), b) v.named)) arc = .pure ((), arc) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    refine (lawWith_call_seq ..).trans ?_
    simp only [idle, blindAnswer, Seen.reply, pure_bind]
    exact (PMF.pure_bind _ _).trans ih
theorem idle_enters (l : List p.Party) (n : ℕ) (hn : l.length = n) (arc : Name → High) (φ : List (Vec 6 Fq) × (Name → High) → ℝ≥0∞) :
    mean (lawWith (idle k) (l.mapM fun j => call (R := Ask.Reply) (Ask.enter (2, 0) j 0 0)) arc) φ =
      mean (each n fun _ => unif (Vec 6 Fq)) fun d => φ (List.ofFn d, arc) := by
  subst hn
  induction l generalizing φ with
  | nil => exact (mean_pure _ _).trans (mean_pure' _ fun d : Fin 0 → Vec 6 Fq => φ (List.ofFn d, arc)).symm
  | cons j l ih =>
    rw [List.mapM_cons, mean_lawWith_call_seq]
    simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_bind', mean_pure', List.length_cons, each]
    refine mean_congr _ fun a _ => ?_
    rw [mean_lawWith_seq]
    refine (ih _).trans (mean_congr _ fun d _ => ?_)
    rw [mean_lawWith_pure, List.ofFn_succ]; rfl
theorem idle_prepare (hT : #(crew v) = p.T) (φ : List (Vec 6 Fq) → High → ℝ≥0∞) :
    mean (lawWith (idle k) (prepare v) 0) (fun r => φ r.1 (r.2 (2, 0))) =
      mean (each p.T fun _ => unif (Vec 6 Fq)) fun d => mean (unif High) (φ (List.ofFn d)) := by
  rw [prepare, mean_lawWith_call_seq]
  simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_pure']
  rw [mean_lawWith_call_seq]
  simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_pure', mean_bind']
  rw [mean_congr (g' := fun _ => mean (each p.T fun _ => unif (Vec 6 Fq)) fun d => mean (unif High) (φ (List.ofFn d))) _ fun e _ => ?_,
    mean_const]
  rw [mean_lawWith_seq, idle_blocks, mean_pure, mean_lawWith_call_seq]
  simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_pure']
  rw [mean_lawWith_seq, idle_enters k _ p.T (by rw [length_toList, hT])]
  refine mean_congr _ fun d _ => ?_
  rw [mean_lawWith_call_seq]
  simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_pure', mean_bind', mean_map', mean_lawWith_pure, update_self]
end Idle

theorem trial_true (ok : p.Ok) (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests) (hu : ∑ j ∈ crew v, v.points.unit j = 1) (H : Bytes → Out) (key : Key)
    (msg : Bytes) : mean (lawWith (Vault.answer key) (prepare v) {}) (fun r => ind ¬ Wins H key msg r.2) ≤
      mean (lawWith (ruled N key) (trial v H key.pub msg) ({}, {})) fun r => ind r.1 := by
  rw [trial, mean_lawWith_seq]
  exact (allowed_prepare v ok hN hu).le_mean (g := fun x _ V => Vault.answer key x V) (fun _ _ _ _ => rfl) _
    fun d s V h => (finish_true msg H key h hN' V).ge

theorem trial_blind (format : FormatFails) (ok : p.Ok) (rows : Rows p) (hN : 1 ≤ N.tries) (hN' : 1 ≤ N.tests)
    (hu : ∑ j ∈ crew v, v.points.unit j = 1) (hb : ∑ j ∈ crew v, v.points.base j = 0) (H : Bytes → Out) {k : Public} (fine : Fine k.1.2)
    (msg : Bytes) {a : ℝ≥0∞} (ha : ∀ r known c D, Fit c → a ≤ min (.ofReal (passRate p.k r known c D)) 1) :
    a * (windowShare p * mean (unif High) fun w => ind (Admitted (challengeAt H k.pk msg w)) * margin p k.2 (challengeAt H k.pk msg w)) ≤
      mean (lawWith (blind N k) (trial v H k msg) ({}, 0)) fun r => ind ¬ r.1 := by
  have card : #(crew v) = p.T := ok.sizes.2.2 _
  let φ (d : List (Vec 6 Fq)) (w : High) : ℝ≥0∞ := let c := challengeAt H k.pk msg w
    a * (ind (Admitted c) * mean (unif (Vec 6 Fq)) fun ψ => ind (∀ i, p.Inside i (ψ i)) *
      onCoset (plan v) 0 k (d.sum - p.moved (p.total d)) w c ψ (Formed k c w))
  rw [trial, mean_lawWith_seq, blind_eq]
  refine le_trans ?_ ((allowed_prepare v ok hN hu).le_mean (idle_eq k) (ψ := fun r => φ r.1 (r.2 (2, 0))) _
    fun d s arc h => blind_eq (N := N) k ▸ finish_blind msg H k h hN' arc ha)
  rw [idle_prepare v k card, mean_comm, ← mean_mul, ← mean_mul]
  refine mean_mono _ fun w _ => ?_
  generalize hc : challengeAt H k.pk msg w = c
  simp only [φ, hc]
  by_cases adm : Admitted c
  swap; · simp [ind_neg adm]
  have fit : Fit c := hc ▸ fit_sampleInBall _ (by rw [← hc] at adm; exact adm)
  simp only [ind_pos adm, one_mul, margin, ← mean_mul]
  refine mean_mono _ fun d _ => ?_
  rw [mean_mul]
  refine mul_le_mul_right ?_ a
  have W : windowShare p ≠ ⊤ := mean_ind_ne_top _ _
  have bad := format p (plan v) 0 k c w ((List.ofFn d).sum - p.moved (p.total (List.ofFn d))) ok rows card
    (fun i => by have := congrFun hb i; rw [Finset.sum_apply] at this; simp [Plan.offset, plan, this]) fine fit
    ((cells p _).2 (by rw [rows.1.1]; norm_num) (by rw [rows.1.1]; norm_num) List.length_ofFn)
  rw [ENNReal.mul_sub fun _ _ => W, mul_one, tsub_le_iff_right]
  refine le_trans (le_of_eq ?_) (add_le_add_right bad _)
  rw [← mean_add]
  refine mean_congr _ fun ψ _ => ?_
  rw [← mul_add, onCoset, mean_ind_add_not, mul_one]

/-- The least chance of a pass at the two rows. -/
def leastPass (p : Profile) : ℝ := if p.T = 17 then 0.913 else 0.873
theorem leastPass_le (rows : Rows p) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) (fit : Fit c) :
    ENNReal.ofReal (leastPass p) ≤ min (.ofReal (passRate p.k r known c D)) 1 := by
  have s := (Threshold.slack_mem (k := p.k) r known fit D).2
  have low {x y z : ℝ} (h : -y ≤ x) (h1 : y ≤ 32) (h2 : z ≤ (1 - y / 32) ^ 32) : z ≤ Real.exp x := by
    refine h2.trans (le_trans ?_ (Real.exp_le_exp.2 h))
    rw [show -y = (32 : ℕ) * (-y / 32) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-y / 32)]) _
  refine le_min (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_one.2 (by unfold leastPass; split_ifs <;> norm_num))
  unfold passRate leastPass
  rcases rows.2 with ⟨hT, -, hk⟩ | ⟨hT, -, hk⟩ <;> rw [hk] at s ⊢ <;> rw [hT]
  · have a : level 480 ≤ 0.08287 := by norm_num [level, stepSize]
    have b : 0 ≤ circle 480 ∧ circle 480 ≤ 0.4746 := by norm_num [circle, stepSize]
    exact low (y := 0.0903) (by nlinarith [mul_le_mul_of_nonneg_left s b.1]) (by norm_num) (by norm_num)
  · have a : level 320 ≤ 0.1243 := by norm_num [level, stepSize]
    have b : 0 ≤ circle 320 ∧ circle 320 ≤ 0.7119 := by norm_num [circle, stepSize]
    exact low (y := 0.13543) (by nlinarith [mul_le_mul_of_nonneg_left s b.1]) (by norm_num) (by norm_num)

/-- From the blind vault to the true one, for one attempt. -/
theorem true_of_blind (shows : Shows) (ok : p.Ok) {key : Key} (good : GoodKey key) (D : OnVault p Prop) :
    .ofReal (1023 / 1024) * mean (lawWith (blind ⟨1, 1⟩ key.pub) D ({}, 0)) (fun r => ind ¬ r.1) +
      mean (lawWith (ruled ⟨1, 1⟩ key) D ({}, {})) (fun r => ind r.1) ≤ 1 + 1 / 2 ^ 60 := by
  have h := shows p ⟨1, 1⟩ key 1024 ok (by norm_num) (by norm_num) le_rfl good.1 good.2.1 good.2.2.1 good.2.2.2 D
  simp only [Run.odds, ← mean_ind] at h
  have sum := mean_ind_add_not (lawWith (blind ⟨1, 1⟩ key.pub) D ({}, 0)) fun r => r.1
  generalize mean (lawWith (blind ⟨1, 1⟩ key.pub) D ({}, 0)) (fun r => ind r.1) = y at h sum
  have t1 := mean_ind_ne_top (lawWith (ruled ⟨1, 1⟩ key) D ({}, {})) fun r => r.1
  generalize mean (lawWith (ruled ⟨1, 1⟩ key) D ({}, {})) (fun r => ind r.1) = x at h t1 ⊢
  generalize mean (lawWith (blind ⟨1, 1⟩ key.pub) D ({}, 0)) (fun r => ind ¬ r.1) = z at sum ⊢
  have ty : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (sum ▸ le_self_add)
  have tz : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (sum ▸ le_add_self)
  have e : y.toReal = 1 + -z.toReal := by
    have := congrArg ENNReal.toReal sum
    rw [ENNReal.toReal_add ty tz, ENNReal.toReal_one] at this; linarith
  have z0 : 0 ≤ z.toReal := ENNReal.toReal_nonneg
  have z1 : -1 ≤ -z.toReal := by have : 0 ≤ y.toReal := ENNReal.toReal_nonneg; linarith
  have pw := rpow_one_add_le_one_add_mul_self z1 (p := 1 - 1 / 1024) (by norm_num) (by norm_num)
  have pw0 : 0 ≤ (1 + -z.toReal) ^ (1 - 1 / 1024 : ℝ) := Real.rpow_nonneg (by linarith) _
  have fac : smoothFactor ^ (2 * 1) * Real.exp ((1 : ℕ) * loss p.k 1024) ≤ 1 + 1 / 2 ^ 62 := by
    have l := Join.loss_le (k := p.k) ok.scale
    refine (mul_le_mul_of_nonneg_right (Join.smoothFactor_pow_le _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have up : Real.exp (1 / 2 ^ 64) ≤ 1 + 1 / 2 ^ 62 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    refine (Real.exp_le_exp.2 ?_).trans up
    push_cast; norm_num at l ⊢; linarith
  rw [e, Join.bits_ofNat] at h
  rw [← ENNReal.ofReal_toReal tz, ← ENNReal.ofReal_toReal t1, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ← Smoothing.ofReal_half_pow, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul fac pw pw0 (by norm_num)
  push_cast at h this
  norm_num at h this ⊢
  nlinarith

end MoulinCores.Rate
