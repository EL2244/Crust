import MoulinCores.Proof.Follow.Run
import MoulinCores.Proof.Rate.Ends

/-! # Corrupt signers that follow the steps, against a run in which all signers are honest -/
noncomputable section
namespace MoulinCores.Follow
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {v : Choices p} {key : Key} {C : Finset p.Party} {ν : Vec 5 Short → PMF Pair} {μ : PMF (Vec 5 ℝ)} {F : ℝ≥0∞}

/-- The term of an entry with the noise `y`. -/
def termLaw (key : Key) (V : Vault p) (j : p.Party) (R : Vec 6 Fq) (y : Pair) : PMF (Vec 6 Fq) :=
  let t := V.tries (2, 0)
  if insert j t.entered = t.plan.honest then
    pure (image key.1.2 (t.noise + y) + (fun i => (t.dither.modq i - (V.cores (t.plan.block i)).residue i) * 16⁻¹) + R - t.terms)
  else unif (Vec 6 Fq)
theorem mean_enter (ν : Vec 5 Short → PMF Pair) (V : Vault p) (j R δ) (φ : Vec 6 Fq × Vault p → ℝ≥0∞) :
    mean (Vault.sampled ν key (.enter (2, 0) j R δ) V) φ =
      mean (ν ((V.tries (2, 0)).plan.split.share (V.nonces (V.tries (2, 0)).plan.nonce).x j)) fun y =>
        mean (termLaw key V j R y) fun d => φ (d, entered 2 V j y d) := by
  simp only [Vault.sampled, mean_bind', termLaw]
  refine mean_congr _ fun y _ => ?_
  split_ifs <;> simp only [mean_bind', mean_pure', entered]
theorem answer_enter (a j R δ) (V : Vault p) : Vault.answer key (.enter a j R δ) V = Vault.sampled (p.noise · δ) key (.enter a j R δ) V := rfl

/-- A move, cut to the size one half. -/
def clip (δ : Vec 5 ℝ) : Vec 5 ℝ := fun i => max (-(1 / 2)) (min (1 / 2) (δ i))
theorem abs_clip (δ : Vec 5 ℝ) (i) : |clip δ i| ≤ 1 / 2 :=
  abs_le.2 ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
theorem clip_eq {δ : Vec 5 ℝ} (h : ∀ i, |δ i| ≤ 1 / 2) : clip δ = δ := funext fun i => by
  rw [clip, min_eq_right (abs_le.1 (h i)).2, max_eq_right (abs_le.1 (h i)).1]
/-- An entry with a move from `μ`. -/
def moved (μ : PMF (Vec 5 ℝ)) (j : p.Party) : OnVault p (Vec 6 Fq) := sample μ >>= fun δ => call (Ask.enter (2, 0) j 0 (clip δ))
theorem mean_moved (h : ∀ a, RatioLe F (ν a) (μ.bind fun δ => p.noise a (clip δ))) (V : Vault p) (j) {g : Pair → ℝ≥0∞}
    {φ : Vec 6 Fq × Vault p → ℝ≥0∞} (e : ∀ y, g y ≤ mean (termLaw key V j 0 y) fun d => φ (d, entered 2 V j y d)) :
    mean (ν ((V.tries (2, 0)).plan.split.share (V.nonces (V.tries (2, 0)).plan.nonce).x j)) g ≤
      F * mean (lawWith (Vault.answer key) (moved μ j) V) φ := by
  refine ((h _).mean_le _).trans (mul_le_mul_right ?_ _)
  rw [mean_bind]
  refine le_of_le_of_eq (mean_mono _ fun δ _ => ?_) (mean_bind ..).symm
  show _ ≤ mean (lawWith (Vault.answer key) (call (Ask.enter (2, 0) j 0 (clip δ))) V) φ
  rw [lawWith_call, answer_enter, mean_enter]
  exact mean_mono _ fun y _ => e y

variable (v C) in
/-- The vault `V'` of the run beside `C`, and the vault `V` of the run in which the signers of `C` have entered the noise `y` and the terms `D`. -/
structure Rel (y : Pair) (D : Vec 6 Fq) (V' V : Vault p) : Prop where
  items : V.nonces = V'.nonces ∧ V.kits = V'.kits ∧ V.cores = V'.cores
  plans : (V.tries (2, 0)).plan = plan v (crew v) ∧ (V'.tries (2, 0)).plan = plan v (hon v C)
  dither : (V.tries (2, 0)).dither = (V'.tries (2, 0)).dither
  noise : (V.tries (2, 0)).noise = (V'.tries (2, 0)).noise + y
  terms : (V.tries (2, 0)).terms = (V'.tries (2, 0)).terms + D
  entered : (V.tries (2, 0)).entered = (V'.tries (2, 0)).entered ∪ (crew v ∩ C) ∧ (V'.tries (2, 0)).entered ⊆ hon v C

theorem Rel.term {y D V' V} (h : Rel v C y D V' V) {j} (hj : j ∈ hon v C) (x : Pair) :
    termLaw key V' j (image key.1.2 y - D) x = termLaw key V j 0 x := by
  have last : insert j (V'.tries (2, 0)).entered = hon v C ↔ insert j (V.tries (2, 0)).entered = crew v := by
    have sub : insert j (V'.tries (2, 0)).entered ⊆ hon v C := insert_subset hj h.entered.2
    rw [h.entered.1, ← insert_union]
    generalize insert j (V'.tries (2, 0)).entered = E at sub
    refine ⟨fun e => by rw [e, sdiff_union_inter], fun e => sub.antisymm fun l hl => ?_⟩
    have : l ∈ E ∪ crew v ∩ C := e.symm ▸ (mem_sdiff.1 hl).1
    exact (mem_union.1 this).resolve_right fun m => (mem_sdiff.1 hl).2 (mem_inter.1 m).2
  simp only [termLaw, h.plans.1, h.plans.2, h.dither, h.noise, h.terms, h.items.2.2, plan_block]
  refine if_congr last (congrArg pure ?_) rfl
  rw [add_right_comm _ y x, image_add key.1.2 _ y]
  abel
theorem Rel.enter {y D V' V} (h : Rel v C y D V' V) {j} (hj : j ∈ hon v C) (x d) :
    Rel v C y D (Honest.entered 2 V' j x d) (Honest.entered 2 V j x d) := by
  refine ⟨h.items, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Honest.entered, update_self]
  exacts [h.plans, h.dither, by rw [h.noise, add_right_comm], by rw [h.terms, add_right_comm],
    ⟨by rw [h.entered.1, insert_union], insert_subset hj h.entered.2⟩]

theorem honest_part (h : ∀ a, RatioLe F (ν a) (μ.bind fun δ => p.noise a (clip δ))) {y D} (l : List p.Party) (hl : ∀ j ∈ l, j ∈ hon v C)
    {V' V : Vault p} (r : Rel v C y D V' V) {ψ' ψ : List (Vec 6 Fq) × Vault p → ℝ≥0∞} (e : ∀ d V' V, Rel v C y D V' V → ψ' (d, V') ≤ ψ (d, V)) :
    mean (lawWith (Vault.sampled ν key) (l.mapM fun j => call (Ask.enter (2, 0) j (image key.1.2 y - D) 0)) V') ψ' ≤
      F ^ l.length * mean (lawWith (Vault.answer key) (l.mapM (moved μ)) V) ψ := by
  induction l generalizing V' V ψ' ψ with
  | nil => simpa only [List.mapM_nil, mean_lawWith_pure, List.length_nil, pow_zero, one_mul] using e _ _ _ r
  | cons j l ih =>
    have hj := hl j (by simp)
    rw [List.mapM_cons, List.mapM_cons, mean_lawWith_call_seq, mean_lawWith_seq, mean_enter, List.length_cons, pow_succ', mul_assoc,
      ← mean_mul, show (V'.tries (2, 0)).plan.split.share (V'.nonces (V'.tries (2, 0)).plan.nonce).x j =
        (V.tries (2, 0)).plan.split.share (V.nonces (V.tries (2, 0)).plan.nonce).x j by rw [r.plans.1, r.plans.2, r.items.1]; rfl]
    refine mean_moved h V j fun x => ?_
    rw [r.term hj]
    refine mean_mono _ fun d _ => ?_
    simp only [mean_lawWith_seq, mean_lawWith_pure]
    exact ih (fun i hi => hl i (by simp [hi])) (r.enter hj x d) fun d' V' V r => e _ _ _ r

variable (v ν) in
/-- The draws of the corrupt signers. -/
def helpLaw (l : List p.Party) : PMF (List (Pair × Vec 6 Fq)) := l.mapM fun j => do pure (← ν (v.points.base j), ← unif (Vec 6 Fq))
/-- The vault after the entries `help` of the signers `l`. -/
structure Grown (l : List p.Party) (help : List (Pair × Vec 6 Fq)) (V V₁ : Vault p) : Prop where
  items : V₁.nonces = V.nonces ∧ V₁.kits = V.kits ∧ V₁.cores = V.cores
  plan : (V₁.tries (2, 0)).plan = (V.tries (2, 0)).plan
  dither : (V₁.tries (2, 0)).dither = (V.tries (2, 0)).dither
  noise : (V₁.tries (2, 0)).noise = (V.tries (2, 0)).noise + noiseOf help
  terms : (V₁.tries (2, 0)).terms = (V.tries (2, 0)).terms + (termsOf help).sum
  entered : (V₁.tries (2, 0)).entered = (V.tries (2, 0)).entered ∪ l.toFinset

theorem corrupt_part (h : ∀ a, RatioLe F (ν a) (μ.bind fun δ => p.noise a (clip δ))) (ne : (hon v C).Nonempty) (h0 : ∀ j ∈ C, v.points.unit j = 0)
    (l : List p.Party) (hl : ∀ j ∈ l, j ∈ C) {V : Vault p} (hp : (V.tries (2, 0)).plan = plan v (crew v)) (he : (V.tries (2, 0)).entered ⊆ C)
    {ψ' : List (Pair × Vec 6 Fq) → ℝ≥0∞} {ψ : List (Vec 6 Fq) × Vault p → ℝ≥0∞}
    (e : ∀ help V₁, Grown l help V V₁ → ψ' help ≤ ψ (termsOf help, V₁)) :
    mean (helpLaw v ν l) ψ' ≤ F ^ l.length * mean (lawWith (Vault.answer key) (l.mapM (moved μ)) V) ψ := by
  induction l generalizing V ψ' ψ with
  | nil =>
    simpa only [helpLaw, List.mapM_nil, mean_lawWith_pure, mean_pure', List.length_nil, pow_zero, one_mul, termsOf, List.map_nil] using
      e [] V ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, by simp [noiseOf], by simp [termsOf], by simp⟩
  | cons j l ih =>
    have hj := hl j (by simp)
    have share : (V.tries (2, 0)).plan.split.share (V.nonces (V.tries (2, 0)).plan.nonce).x j = v.points.base j := by
      rw [hp]; funext i; simp [Split.share, plan, h0 j hj]
    have sub : insert j (V.tries (2, 0)).entered ⊆ C := insert_subset hj he
    rw [helpLaw, List.mapM_cons, List.mapM_cons, mean_lawWith_seq, List.length_cons, pow_succ', mul_assoc, ← mean_mul]
    simp only [mean_bind', mean_pure']
    rw [← share]
    refine mean_moved h V j fun x => ?_
    rw [termLaw, if_neg fun c => by
      obtain ⟨i, hi⟩ := ne
      exact (mem_sdiff.1 hi).2 (sub (by rw [c, hp]; exact (mem_sdiff.1 hi).1))]
    refine mean_mono _ fun d _ => ?_
    simp only [mean_lawWith_seq, mean_lawWith_pure]
    refine ih (fun i hi => hl i (by simp [hi])) (V := entered 2 V j x d) (by simpa [Honest.entered] using hp) (by simpa [Honest.entered] using sub)
      (ψ' := fun help => ψ' ((x, d) :: help)) fun help V₁ g => e ((x, d) :: help) V₁ ⟨g.items, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Honest.entered] using g.plan
    · simpa [Honest.entered] using g.dither
    · simpa [Honest.entered, noiseOf, add_assoc] using g.noise
    · simpa [Honest.entered, termsOf, add_assoc] using g.terms
    · simpa [Honest.entered] using g.entered

/-- The vault with a further noise. -/
def withNoise (V : Vault p) (y : Pair) : Vault p :=
  { V with tries := update V.tries (2, 0) { V.tries (2, 0) with noise := (V.tries (2, 0)).noise + y } }
variable (v μ) in
/-- The calls before the message, if the signers enter in the order `l` with moves from `μ`. -/
def beforeMoved (l : List p.Party) : OnVault p (List (Vec 6 Fq)) := do
  items v
  call (Ask.start (2, 0) (plan v (crew v)))
  let d ← l.mapM (moved μ)
  call (Ask.round (2, 0) (p.total d) 0 v.named)
  pure d

theorem fail_le (h : ∀ a, RatioLe F (ν a) (μ.bind fun δ => p.noise a (clip δ))) (ne : (hon v C).Nonempty) (h0 : ∀ j ∈ C, v.points.unit j = 0)
    (H : Bytes → Out) (msg : Bytes) :
    mean (helpLaw v ν (crew v ∩ C).toList) (fun help => mean (lawWith (Vault.sampled ν key) (before v key C help) {}) fun r =>
      ind ¬ Rate.Wins H key msg (withNoise r.2 (noiseOf help))) ≤
    F ^ #(crew v) * mean (lawWith (Vault.answer key) (beforeMoved v μ ((crew v ∩ C).toList ++ (hon v C).toList)) {}) fun r =>
      ind ¬ Rate.Wins H key msg r.2 := by
  have calm : All (¬ Sampled.IsEntry ·) (items v) :=
    (All.call fun h => h).bind fun _ => (All.call fun h => h).bind fun _ => .forM (fun _ => .call fun h => h) _
  simp only [before, beforeMoved, roundsBy, mean_lawWith_seq, calm.law fun x hx => Sampled.sampled_eq ν key hx]
  rw [mean_comm, ← mean_mul]
  refine mean_mono _ fun r _ => ?_
  simp only [lawWith_call, Vault.sampled, Vault.answer, mean_bind', mean_pure']
  rw [mean_comm, ← mean_mul]
  refine mean_mono _ fun U _ => ?_
  rw [← card_sdiff_add_card_inter (crew v) C, add_comm, pow_add, mul_assoc, ← length_toList, ← length_toList, List.mapM_append]
  simp only [mean_lawWith_seq, mean_lawWith_pure]
  rw [← mean_mul]
  refine corrupt_part h ne h0 _ (fun j hj => (mem_inter.1 (mem_toList.1 hj)).2) (by simp) (by simp) fun help V₁ g => ?_
  refine honest_part (v := v) (C := C) (y := noiseOf help) (D := (termsOf help).sum) h _ (fun j hj => mem_toList.1 hj) ?_ fun d V' V a => ?_
  · exact ⟨g.items, ⟨by simpa using g.plan, by simp⟩, by simpa using g.dither,
      by simpa using g.noise, by simpa using g.terms, by simpa using g.entered, by simp⟩
  refine ind_mono (not_imp_not.2 fun w => ?_)
  simp only [Rate.Wins, Vault.low, Vault.masked, withNoise, update_self, a.plans.1, a.plans.2, plan_block, a.dither, a.noise, a.items.1,
    a.items.2.1, a.items.2.2] at w ⊢
  exact w

end MoulinCores.Follow
