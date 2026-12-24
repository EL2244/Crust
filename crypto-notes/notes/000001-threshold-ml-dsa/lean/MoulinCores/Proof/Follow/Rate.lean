import MoulinCores.Proof.Follow.Couple
import MoulinCores.Proof.Rate.Whole

/-! # The rate beside corrupt signers that follow the steps, under a sampler -/
noncomputable section
namespace MoulinCores.Follow
open Common Common.KeyOnly Function Classical Honest Rate
open Finset hiding image
open scoped ENNReal
variable {p : Profile} (v : Choices p) {N : Counts} (μ : PMF (Vec 5 ℝ)) {l : List p.Party}

theorem allowed_moved (ok : p.Ok) (hN : 1 ≤ N.tries) (hu : ∑ j ∈ crew v, v.points.unit j = 1) (nd : l.Nodup) (hl : ∀ j, j ∈ l ↔ j ∈ crew v) :
    Allowed N Early (beforeMoved v μ l) {} fun d s => d.length = l.length ∧ ∃ u : Vec 5 ℝ, (∀ i, |u i| ≤ l.length / 2) ∧ Laid v d u s := by
  let Z (s : Seen p) : Prop := s.bared = ∅ ∧ s.settled = ∅ ∧ s.tops = (fun _ => ∅) ∧ s.reader = (fun _ => none) ∧
    s.masks = (fun _ => none) ∧ s.spentKits = ∅ ∧ s.tested = ∅ ∧ s.tests = 0
  let U (s : Seen p) : Prop := Z s ∧ s.pools (0, 0) ≠ none ∧ s.turn (2, 0) = none
  let W (s : Seen p) : Prop := U s ∧ s.plans = (fun _ => none) ∧ s.tries = 0 ∧ s.entered = (fun _ => ∅) ∧ s.error = (fun _ => 0) ∧ s.moves = fun _ => 0
  have card : #(crew v) = p.T := ok.sizes.2.2 _
  unfold beforeMoved items
  refine Allowed.bind (P := fun _ s => W s ∧ s.covers (1, 0) ≠ none ∧ ∀ b, s.births ((2, 0), b) ≠ none) ?_ fun _ s h => ?_
  · refine Allowed.bind (P := fun _ s => W s ∧ s.covers (1, 0) = none ∧ s.births = fun _ => none) ?_ fun _ s h => ?_
    · refine Allowed.call ?_ ?_ fun _ => ?_
      exacts [trivial, rfl, ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [Seen.note], rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩]
    refine Allowed.bind (P := fun _ s => W s ∧ s.covers (1, 0) ≠ none ∧ s.births = fun _ => none) ?_ fun _ s h => ?_
    · refine Allowed.call ?_ ?_ fun _ => ?_
      exacts [trivial, h.2.1, ⟨h.1, by simp [Seen.note], h.2.2⟩]
    have := Allowed.forM (N := N) (Q := Early) (f := fun b => call (Ask.block ((2, 0), b) v.named))
      (I := fun rest s => W s ∧ s.covers (1, 0) ≠ none ∧ ∀ b, s.births ((2, 0), b) = none ↔ b ∈ rest)
      (List.finRange p.slots) (fun j rest s suf i => ?_) ⟨h.1, h.2.1, fun b => by simp [h.2.2]⟩
    · simpa only [bind_pure] using this.bind (f := pure) (P' := fun _ s => W s ∧ s.covers (1, 0) ≠ none ∧ ∀ b, s.births ((2, 0), b) ≠ none)
        fun _ s i => ⟨i.1, i.2.1, fun b => by simpa using (i.2.2 b).not⟩
    have nd := (List.nodup_finRange p.slots).sublist suf.sublist
    refine Allowed.call ?_ ?_ fun _ => ?_
    · trivial
    · exact (i.2.2 j).2 (by simp)
    refine ⟨i.1, i.2.1, fun b => ?_⟩
    by_cases e : b = j
    · subst e; simpa [Seen.note] using (List.nodup_cons.1 nd).1
    · simpa [Seen.note, update_of_ne, e] using i.2.2 b
  refine Allowed.bind (P := fun _ s => U s ∧ s.plans (2, 0) = some (plan v) ∧ s.entered = (fun _ => ∅) ∧ s.error = (fun _ => 0) ∧
    s.moves = fun _ => 0) ?_ fun _ s h => ?_
  · refine Allowed.call ?_ ?_ fun _ => ?_
    · trivial
    · refine ⟨by rw [h.1.2.1], by rw [h.1.2.2.1]; omega, h.2.1, fun b => h.2.2 b, ?_, ?_, hu⟩
      · have := ok.sizes.1; simp only [plan, card, Profile.sure]; omega
      · simpa only [plan, card] using ok.sizes.2.1
    · exact ⟨h.1.1, by simp [Seen.note], h.1.2.2.2⟩
  refine Allowed.bind (Allowed.mapM (I := fun rest d s => U s ∧ s.plans (2, 0) = some (plan v) ∧
      (∀ j, j ∈ s.entered (2, 0) ↔ j ∈ crew v ∧ j ∉ rest) ∧ s.error (2, 0) = d.sum ∧ d.length + rest.length = l.length ∧
      ∀ i, |s.moves (2, 0) i| ≤ d.length / 2) l
    (fun j rest d s suf i => ?_) ⟨h.1, h.2.1, fun j => by simp [h.2.2.1, hl], by simp [h.2.2.2.1], by simp, by simp [h.2.2.2.2]⟩) fun d s h => ?_
  · have nd := nd.sublist suf.sublist
    have mem : j ∈ crew v := (hl j).1 (suf.subset (by simp))
    intro δ
    refine Allowed.call (x := Ask.enter (2, 0) j 0 (clip δ)) ?_ ?_ fun r => ?_
    · trivial
    · exact ⟨by simpa [Seen.plan, i.2.1, plan] using mem, by simp [i.2.2.1]⟩
    refine ⟨i.1, i.2.1, fun l => ?_, by simp [Seen.note, i.2.2.2.1], by have := i.2.2.2.2.1; simp at this ⊢; omega, fun x => ?_⟩
    · by_cases e : l = j
      · subst e; simpa [Seen.note, mem] using (List.nodup_cons.1 nd).1
      · simp [Seen.note, i.2.2.1, e]
    · have := abs_add_le (s.moves (2, 0) x) (clip δ x)
      have := abs_clip δ x; have := i.2.2.2.2.2 x
      simp only [Seen.note, update_self, Pi.add_apply, List.length_append, List.length_singleton]
      push_cast; linarith
  have len : d.length = l.length := by simpa using h.2.2.2.2.1
  refine Allowed.bind (P := fun _ s' => Laid v d (s.moves (2, 0)) s') ?_ fun _ _ a => ⟨len, _, len ▸ h.2.2.2.2.2, a⟩
  refine Allowed.call ?_ ?_ fun _ => ?_
  · trivial
  · refine ⟨by simp [h.2.1], ?_, h.1.2.2, (cells p d).1⟩
    ext j; simp [h.2.2.1, Seen.plan, h.2.1, plan]
  · exact ⟨h.1.2.1, h.2.1, by simp [Seen.note], by simp [Seen.note, h.2.2.2.1], rfl, h.1.1⟩

theorem idle_entries (k : Public) (l : List p.Party) (n : ℕ) (hn : l.length = n) (arc : Name → High)
    (φ : List (Vec 6 Fq) × (Name → High) → ℝ≥0∞) : mean (lawWith (idle k) (l.mapM (moved μ)) arc) φ =
      mean (each n fun _ => unif (Vec 6 Fq)) fun d => φ (List.ofFn d, arc) := by
  subst hn
  induction l generalizing φ with
  | nil => exact (mean_pure _ _).trans (mean_pure' _ fun d : Fin 0 → Vec 6 Fq => φ (List.ofFn d, arc)).symm
  | cons j l ih =>
    have one (ψ : Vec 6 Fq × (Name → High) → ℝ≥0∞) : mean (lawWith (idle k) (moved μ j) arc) ψ = mean (unif (Vec 6 Fq)) fun d => ψ (d, arc) := by
      refine (mean_bind ..).trans ((mean_congr _ fun δ _ => ?_).trans (mean_const _ _))
      show mean (lawWith (idle k) (call (Ask.enter (2, 0) j 0 (clip δ))) arc) ψ = _
      simp only [lawWith_call, idle, blindAnswer, Seen.reply, pure_bind, mean_bind', mean_pure']
    rw [List.mapM_cons, mean_lawWith_seq, one]
    simp only [mean_bind', mean_pure', List.length_cons, each]
    refine mean_congr _ fun a _ => ?_
    rw [mean_lawWith_seq]
    refine (ih _).trans (mean_congr _ fun d _ => ?_)
    rw [mean_lawWith_pure, List.ofFn_succ]; rfl
theorem idle_moved (k : Public) (hT : l.length = p.T) (φ : List (Vec 6 Fq) → High → ℝ≥0∞) :
    mean (lawWith (idle k) (beforeMoved v μ l) 0) (fun r => φ r.1 (r.2 (2, 0))) =
      mean (each p.T fun _ => unif (Vec 6 Fq)) fun d => mean (unif High) (φ (List.ofFn d)) := by
  rw [beforeMoved, items, LawfulMonad.bind_assoc, mean_lawWith_call_seq]
  simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_pure']
  rw [LawfulMonad.bind_assoc, mean_lawWith_call_seq]
  simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_pure', mean_bind']
  rw [mean_congr (g' := fun _ => mean (each p.T fun _ => unif (Vec 6 Fq)) fun d => mean (unif High) (φ (List.ofFn d))) _ fun e _ => ?_,
    mean_const]
  rw [mean_lawWith_seq, idle_blocks, mean_pure, mean_lawWith_call_seq]
  simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_pure']
  rw [mean_lawWith_seq, idle_entries μ k _ p.T hT]
  refine mean_congr _ fun d _ => ?_
  rw [mean_lawWith_call_seq]
  simp only [idle, blindAnswer, Seen.reply, pure_bind, mean_pure', mean_bind', Common.mean_map', mean_lawWith_pure, update_self]

/-- With moves, the chance of a failure leaves room for the rate. -/
theorem moved_fails (shows : Shows) (format : FormatFails) (window : WindowShare) (ok : p.Ok) (rows : Rate.Rows p)
    (hu : ∑ j ∈ crew v, v.points.unit j = 1) (hb : ∑ j ∈ crew v, v.points.base j = 0) (nd : l.Nodup) (hl : ∀ j, j ∈ l ↔ j ∈ crew v)
    {key : Key} (good : GoodKey key) (fine : Fine key.1.2) (H : Bytes → Out) (msg : Bytes) :
    mean (unif High) (fun w => Rate.ahead p * (ind (Admitted (challengeAt H key.pub.pk msg w)) * margin p key.pub.2 (challengeAt H key.pub.pk msg w))) +
      mean (lawWith (Vault.answer key) (beforeMoved v μ l) {}) (fun r => ind ¬ Wins H key msg r.2) ≤ 1 + 1 / 2 ^ 60 := by
  have len : l.length = p.T := by
    rw [← List.toFinset_card_of_nodup nd, show l.toFinset = crew v from by ext j; simp [hl]]; exact ok.sizes.2.2 _
  have T17 : (p.T : ℝ) ≤ 17 := by rcases rows.2 with h | h <;> rw [h.1] <;> norm_num
  have al := allowed_moved (N := ⟨1, 1⟩) v μ ok le_rfl hu nd hl
  refine le_trans (add_le_add ?_ ?_) (true_of_blind shows ok good (beforeMoved v μ l >>= fun _ => finish p H key.pub msg))
  swap
  · rw [mean_lawWith_seq]
    exact al.le_mean (g := fun x _ V => Vault.answer key x V) (fun _ _ _ _ => rfl) _
      fun d s V ⟨_, _, _, h⟩ => (finish_true msg H key h le_rfl V).ge
  rw [mean_mul, Rate.ahead, mul_assoc, mul_assoc]
  refine mul_le_mul_right ((mul_le_mul_right (mul_le_mul_left (window p rows.1) _) _).trans ?_) _
  let φ (d : List (Vec 6 Fq)) (w : High) : ℝ≥0∞ := let c := challengeAt H key.pub.pk msg w
    .ofReal (leastPass p) * (ind (Admitted c) * (windowShare p *
      (1 - failing p (centred (d.sum - p.moved (p.total d) + 261888) + scale c (low key.pub.2)))))
  rw [mean_lawWith_seq, blind_eq]
  refine le_trans (le_of_eq ?_) (al.le_mean (idle_eq key.pub) (ψ := fun r => φ r.1 (r.2 (2, 0))) _ fun d s arc ⟨hd, u, hu', h⟩ => ?_)
  · rw [idle_moved v μ key.pub len, mean_comm, ← mean_mul, ← mean_mul]
    refine mean_congr _ fun w _ => ?_
    simp only [φ, margin, errorOf, mean_mul]
    ring
  · refine le_trans ?_ (blind_eq (N := ⟨1, 1⟩) key.pub ▸ finish_blind msg H key.pub h le_rfl arc (leastPass_le rows))
    simp only [φ]
    generalize hc : challengeAt H key.pub.pk msg (arc (2, 0)) = c
    by_cases adm : Admitted c
    swap; · simp [ind_neg adm]
    have fit : Fit c := hc ▸ fit_sampleInBall _ (by rw [← hc] at adm; exact adm)
    refine mul_le_mul_right (mul_le_mul_right ?_ _) _
    have W : windowShare p ≠ ⊤ := mean_ind_ne_top _ _
    have bad := format p (plan v) u key.pub c (arc (2, 0)) (d.sum - p.moved (p.total d)) ok rows (ok.sizes.2.2 _)
      (fun i => by
        have := congrFun hb i; rw [Finset.sum_apply] at this
        have b := hu' i; rw [len] at b
        simp only [Plan.offset, plan, this, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add]; linarith) fine fit
      ((cells p _).2 (by rw [rows.1.1]; norm_num) (by rw [rows.1.1]; norm_num) (hd.trans len))
    rw [ENNReal.mul_sub fun _ _ => W, mul_one, tsub_le_iff_right]
    refine le_trans (le_of_eq ?_) (add_le_add_right bad _)
    rw [← mean_add]
    refine mean_congr _ fun ψ _ => ?_
    rw [← mul_add, onCoset, mean_ind_add_not, mul_one]

end MoulinCores.Follow
