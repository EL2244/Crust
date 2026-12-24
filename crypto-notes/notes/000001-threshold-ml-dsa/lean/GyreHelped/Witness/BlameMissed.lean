import GyreHelped.Witness.BlameCertify
/-! # Public blame: false values in runs of the game with a record

`GyreHelped.Blame.FalseSumCaught` and `FalseShareCaught` bound the chance that a checker takes a false value and publishes
nothing. This file plays two runs in which a false value reaches a checker that waits for it, with a uniform guess in place of
its tag.

* **A false sum** (`sum_missed`, `sum_caught`). One holder, a corrupt coordinator, one batch and one prepared attempt. The
  coordinator returns the true sum of the digits moved by `e ≠ 0`. The holder accepts it with chance exactly `q^-r`, so the
  bound is attained. Otherwise the holder publishes this sum, and the judge names the coordinator on it.
* **A false message** (`share_missed`, `share_caught`). The run of `GyreHelped.Witness.BlameGuess.guessNet`: a corrupt
  holder moves its tag share for the honest holder. The honest coordinator accepts the message with chance exactly `q^-r`
  (and the judge then names it on its sum, `guess_frames`). Otherwise it publishes the message, and the judge names the holder.

`mac_terms` gives the size of these terms at the design's `r = 6`, and at `r = 9`. -/
noncomputable section
namespace GyreHelped.Witness.BlameMissed
open Classical Function Common
open Finset hiding image
open GyreHelped.Blame
open GyreHelped.Witness.BlameRun
open GyreHelped.Witness.BlameGuess
open GyreHelped.Witness.BlameCertify (handedOf sentOf second_fail_eq)
open LowerBounds.Exact (law)
open scoped ENNReal BigOperators

variable {N r : ℕ}

/-! ## The steps of the parties, with the record -/

section
variable {Γ : Setting N} {A : Mat} {sh : Fin N → Vec 5 Fq}
/-- The parties of the game with a record, in the world of fixed functions. -/
abbrev hostR (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) :=
  recorded (r := r) (Q₀ := Empty) (R₀ := fun _ => Unit) (Q := Empty) (R := fun _ => Unit) (fun y => call y) Γ (trueEngine A sh)

theorem rec_pure {x : Ask N r} {z : State N r × Hidden} {v} {past : Record N r} (h : host Γ A sh (.inr x) z = pure v) :
    hostR Γ A sh (.inr x) (z, past) = pure (v.1, v.2, (x, z.1) :: past) := by
  change (host Γ A sh (.inr x) z).bind _ = _
  rw [h]; rfl

theorem rec_draw {x : Ask N r} {z : State N r × Hidden} {β : Type} {D : PMF β} {g} {past : Record N r}
    (h : host Γ A sh (.inr x) z = (sample D).bind g) :
    hostR Γ A sh (.inr x) (z, past) = (sample D).bind fun b => (g b).bind fun v => pure (v.1, v.2, (x, z.1) :: past) := by
  change (host Γ A sh (.inr x) z).bind _ = _
  rw [h]; rfl

/-- Round 2 under a corrupt coordinator: a sum of the digits whose tag passes is accepted. -/
theorem second_pass_eq (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (st : State N r) (X : Hidden) (b a : ℕ)
    (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t)) (i : Fin N) (M : Vec 6 Fq) (β : Binding)
    (hu : t.under i = some β) (hh : B.honest = false) (hc : B.cert (some i) = none) (htk : t.took i .digits = none) :
    ∃ o t', host Γ A sh (.inr (.second b a i (M, sumTag B t i .digits 0 M))) (st, X) =
      pure (o, st.set b (B.put a t'), X) := by
  simp only [host, parties, hf, hu, received, hh, Bool.false_eq_true, if_false]
  rw [if_pos ⟨hc, htk⟩, if_pos ⟨trivial, trivial⟩]
  exact ⟨_, _, rfl⟩
end

theorem lo_draw_bind₂ {α σ β γ γ' : Type} {f : α × σ → BlameGuess.Closed Prop} {c : ℝ≥0∞} (D : PMF β)
    (g : β → BlameGuess.Closed γ) (k₁ : γ → BlameGuess.Closed γ') (k : γ' → BlameGuess.Closed (α × σ))
    (hc : ∀ b ∈ D.support, c ≤ law ((((g b).bind k₁).bind k) >>= f) True) :
    c ≤ law (((((sample D).bind g).bind k₁).bind k) >>= f) True := lo_draw hc

/-- A uniform guess misses one value but for the chance of that value. -/
theorem lo_miss {β α : Type} [Fintype β] [Nonempty β] {k : β → BlameGuess.Closed α} {f : α → BlameGuess.Closed Prop}
    (b₀ : β) (h : ∀ b, b ≠ b₀ → 1 ≤ law (k b >>= f) True) :
    1 - (Fintype.card β : ℝ≥0∞)⁻¹ ≤ law (Prog.draw (unif β) k >>= f) True := by
  change _ ≤ law (Prog.draw (unif β) fun b => k b >>= f) True
  rw [LowerBounds.Exact.law_draw, PMF.bind_apply, tsub_le_iff_left, ← PMF.tsum_coe (unif β),
    ENNReal.tsum_eq_add_tsum_ite b₀, PMF.uniformOfFintype_apply]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun b => ?_)
  split
  · exact zero_le
  · rename_i e; exact le_mul_of_one_le_right' (h b e)

theorem card_tag : ((Fintype.card (Tag r) : ℝ≥0∞)⁻¹).toReal = 1 / (q : ℝ) ^ r := by
  have hc : Fintype.card (Tag r) = q ^ r := by simp [Tag, Fintype.card_fun, ZMod.card]
  rw [hc, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp

/-! ## A false sum -/

/-- The adversary's network for a false sum, with one holder and a corrupt coordinator. It makes a batch, prepares one attempt
after `D = 0`, has the holder sign a binding and send its digits, and returns the true sum of the digits, `Δ` plus the holder's
share, moved by `e`, with a uniform guess in place of the tag. -/
def falseSumNet (e : Vec 6 Fq) : Prog (Empty ⊕ Ask 1 r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig) :=
  .ask (.inr (.batch univ false noBatch noCoord)) fun _ =>
  .ask (.inr (.prepare 0 0 noAtt 0)) fun (p : Option (AttPub 1 r)) =>
  .ask (.inr (.bind 0 0 bind₀)) fun _ =>
  .ask (.inr (.first 0 0 0)) fun (o : Step 1 r) =>
  .draw (unif (Tag r)) fun g =>
  .ask (.inr (.second 0 0 0 (handedOf p + (sentOf o).1 + e, g))) fun _ =>
  .ret ([], ⟨[], 0, 0⟩)

/-- The holder was handed a false sum of the digits, has published this sum with its tag, and on it the judge names the
coordinator. -/
def CaughtSum (f : Final 1 r) (past : Record 1 r) : Prop :=
  ∃ s st, (Ask.second 0 0 0 s, st) ∈ past ∧ s.1 ≠ f.truth 0 0 .digits 0 ∧ f.Holds 0 (some 0) (.sum 0 0 .digits 0 0 s.1 s.2) none

theorem moved_false (B : Batch 1 r) (t : Attempt 1 r) (X' : Row → Vec 6 Fq) (hS : B.S = univ) {e : Vec 6 Fq} (he : e ≠ 0)
    (u : Vec 5 Fq) (c : Fin 256 → ℤ) : (attPub B t.sg 0 X').handed .digits + (message B t 0 .digits 0).1 + e ≠
      X' .digits + toRow (8 • scale (rowChal .digits c) u) := by
  have hc : ∀ c, rowChal Row.digits c = 0 := rowChal_ne (by decide)
  simp only [attPub, message, hS, hc, zero_scale, smul_zero, toRow_zero, add_zero, Finset.univ_unique, Finset.sum_singleton,
    show (default : Fin 1) = 0 from rfl, sub_add_cancel]
  intro h
  exact he (by simpa using h)

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- The adversary of the false sum: it names no corrupt holder, is the coordinator of its batch, and runs `falseSumNet`. -/
def falseSumForger (e : Vec 6 Fq) : Forger H expandA 1 r where
  σ := Unit
  first _ := pure (∅, ())
  rest _ _ := falseSumNet e

theorem falseSumForger_bounds (e : Vec 6 Fq) : (falseSumForger (r := r) H expandA e).Bounds 1 1 := by
  intro _ _
  constructor <;> simp [falseSumForger, falseSumNet, Prog.Calls, Ask.isBatch, Ask.isPrepare, Sum.elim]

set_option maxRecDepth 20000 in
/-- The run up to the guess, for any event and any bound that holds from there. -/
theorem falseSum_lo (e : Vec 6 Fq) (he : e ≠ 0) (goal : Final 1 r → Record 1 r → Prop) (c : ℝ≥0∞)
    (last : ∀ (Γ : Setting 1) (s : Pair) (sh : Fin 1 → Vec 5 Fq) (st : State 1 r) (X : Hidden) (past : Record 1 r)
      (B : Batch 1 r) (t : Attempt 1 r) (M : Vec 6 Fq), find st 0 0 = some (B, t) → B.honest = false → (0 : Fin 1) ∈ B.S →
      t.under 0 = some bind₀ → (t.sent 0 .digits).isSome → t.took 0 .digits = none → B.cert (some 0) = none →
      (∀ c, M ≠ X (0, 0) .digits + toRow (8 • scale (rowChal .digits c) (modq s.1))) →
      c ≤ law (((Prog.draw (unif (Tag r)) fun g => (Prog.ask (Sum.inr (.second 0 0 0 (M, g))) fun _ =>
        Prog.ret ([], ⟨[], 0, 0⟩) : Prog (Empty ⊕ Ask 1 r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig))).serve
          (hostR Γ Γ.a.2 sh) ((st, X), past)) >>= fun v => pure (goal ⟨Γ, s, sh, v.1, v.2.1.1, v.2.1.2⟩ v.2.2)) True) :
    c ≤ law (playRecorded 1 (falseSumForger (r := r) H expandA e) goal) True := by
  unfold playRecorded
  refine lo_bind fun a _ => ?_
  refine lo_bind fun s _ => ?_
  refine lo_pure_bind (v := ((∅ : Finset (Fin 1)), ())) ?_
  dsimp only
  rw [if_neg (by simp)]
  refine lo_bind fun coef _ => ?_
  set Γ : Setting 1 := ⟨H, a, image a.2 s, 1, ∅⟩ with hΓ
  set sh := Layer.shamir (modq s.1) coef with hsh
  refine lo_ask_draw _ _ _ _ _ (rec_draw (batch_eq Γ a.2 sh [] 0 univ (by simp [Γ]) false noBatch noCoord)) fun sg₀ _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun co₀ _ => ?_
  dsimp only [pure, Prog.bind]
  refine lo_ask_draw _ _ _ _ _ (rec_draw (prepare_eq Γ a.2 sh _ _ 0 _ rfl (fun _ => rfl) 0 noAtt 0)) fun sg₁ _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun co₁ _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun xi _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun u _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun k _ => ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (rec_pure (bind_eq Γ a.2 sh _ _ 0 _ rfl 0 bind₀ (Finset.mem_sdiff.2 ⟨mem_univ _, by simp [Γ]⟩) rfl
    (fun h => by simp at h) (by simp) (by simp))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  set sgB : Fin 1 → SignerBatch 1 r := fun j => if j ∈ Γ.C then noBatch j else sg₀ j with hsgB
  set coB : CoordBatch 1 r := if false = true then co₀ else noCoord with hcoB
  set sgT : Fin 1 → SignerAtt 1 r := fun j => if j ∈ Γ.C then noAtt j else sg₁ j with hsgT
  set Bref := refBatch univ sgB coB (loadPub univ sgB coB sh) with hBref
  set tref := refAtt sgT with htref
  refine lo_ask _ _ _ _ (rec_pure (first_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl 0 bind₀ rfl
    (Finset.mem_sdiff.2 ⟨mem_univ _, by simp [Γ]⟩) rfl rfl le_rfl (fun j _ => by
      rw [Subsingleton.elim j 0]; exact List.mem_singleton.2 rfl) (fun h => by simp at h)
    (by exact ⟨rfl, rfl, rfl, rfl⟩))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine last Γ s sh _ _ _ _ _ _ rfl rfl (mem_univ _) (by rfl) (by rfl) (by rfl) (by rfl) fun c => ?_
  exact moved_false Bref tref (drawnRows a.2 0 xi u k) rfl he _ c

/-- **A false sum goes uncaught with chance `q^-r`.** With one holder, a corrupt coordinator, one batch and one prepared
attempt, a false sum of the digits with a guessed tag is taken and not published with chance exactly `q^-r`, for every hash,
ExpandA and `e ≠ 0`. So the bound `nb T q^-r` of `GyreHelped.Blame.FalseSumCaught` is attained at `nb = T = 1`. -/
theorem sum_missed (e : Vec 6 Fq) (he : e ≠ 0) :
    (falseSumForger (r := r) H expandA e).Bounds 1 1 ∧
      (World.plain H expandA).Pr (playRecorded 1 (falseSumForger (r := r) H expandA e) Final.MissedSum) = 1 / (q : ℝ) ^ r := by
  refine ⟨falseSumForger_bounds H expandA e, le_antisymm ?_ ?_⟩
  · simpa using blameFalseSumCaught' H expandA 1 r 1 1 1 _ (falseSumForger_bounds H expandA e) (by norm_num [q])
  · rw [← card_tag, ← mul_one (Fintype.card (Tag r) : ℝ≥0∞)⁻¹]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (falseSum_lo H expandA e he _ _ ?_)
    intro Γ s sh st X past B t M hf hh _ hu hs ht hc hne
    obtain ⟨o, t', step⟩ := second_pass_eq Γ Γ.a.2 sh st X 0 0 B t hf 0 M bind₀ hu hh hc ht
    refine lo_guess (sumTag B t 0 .digits 0 M) (lo_ask _ _ _ _ (rec_pure step) (lo_pure ?_))
    refine ⟨_, st, List.mem_cons_self, 0, 0, B, t, 0, .digits, _, hf, hh, hs, ht, hc, .digits _, hne _, ?_⟩
    rintro ⟨_, _, -, B', hb, hcert, -⟩
    rw [(find_some (find_put hf t')).1] at hb
    cases hb
    exact absurd (hc.symm.trans hcert) (by simp)

/-- **Otherwise it is caught.** In the same run, but for `q^-r`, the holder publishes the false sum with its tag, and on it the
judge names the coordinator. -/
theorem sum_caught (e : Vec 6 Fq) (he : e ≠ 0) :
    1 - 1 / (q : ℝ) ^ r ≤ (World.plain H expandA).Pr (playRecorded 1 (falseSumForger (r := r) H expandA e) CaughtSum) := by
  have h1 : (Fintype.card (Tag r) : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Fintype.card_pos)
  rw [← card_tag, ← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (falseSum_lo H expandA e he _ _ ?_)
  intro Γ s sh st X past B t M hf hh hS hu _ ht hc hne
  refine lo_miss (sumTag B t 0 .digits 0 M) fun g hg => ?_
  refine lo_ask _ _ _ _ (rec_pure (second_fail_eq Γ Γ.a.2 sh st X 0 0 B t hf 0 (M, g) bind₀ hu hh hc ht hg)) (lo_pure ?_)
  exact ⟨(M, g), st, List.mem_cons_self, hne 0, judge_sum hf hh hS hg⟩

/-! ## A false message -/

/-- The last step of the guess: with the chance of one value the coordinator accepts the false message and publishes
nothing. -/
theorem share_last (Γ : Setting 2) (s : Pair) (sh : Fin 2 → Vec 5 Fq) (st : State 2 r) (X : Hidden) (past : Record 2 r)
    (δ : Tag r) (hδ : δ ≠ 0) {B : Batch 2 r} {t : Attempt 2 r} (hf : find st 0 0 = some (B, t)) (hh : B.honest = true)
    (hC : (1 : Fin 2) ∈ Γ.C) (hS : B.S = univ) (hd : t.Due Γ B.S .digits) (hg : t.got 1 .digits = none)
    (hc : B.cert none = none) (hz1 : B.sg 1 = ⟨0, 0, 0, 0⟩) (hz2 : t.sg 1 = ⟨0, 0⟩) :
    (Fintype.card (Tag r) : ℝ≥0∞)⁻¹ * 1 ≤
      law (((Prog.draw (unif (Tag r)) fun g => (Prog.ask (Sum.inr (.deliver 0 0 .digits 1 (0, Pi.single 0 δ, g))) fun _ =>
        Prog.ret ([], ⟨[], 0, 0⟩) : Prog (Empty ⊕ Ask 2 r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig))).serve
          (hostR Γ Γ.a.2 sh) ((st, X), past)) >>=
        fun v => pure (Final.MissedShare ⟨Γ, s, sh, v.1, v.2.1.1, v.2.1.2⟩ v.2.2)) True := by
  have hj : (1 : Fin 2) ∈ B.S := by rw [hS]; exact mem_univ _
  refine lo_guess (shareTag B t 1 .digits (rowChal .digits (t.chal0 Γ B.S)) 0 (Pi.single 0 δ)) ?_
  refine lo_ask _ _ _ _ (rec_pure ((deliverC_eq Γ Γ.a.2 sh st X 0 0 B t hf .digits 1 _ hC hh hc hj hd hg).trans
    (if_pos rfl))) (lo_pure ?_)
  refine ⟨0, 0, .digits, 1, _, st, List.mem_cons_self, B, t, hf, hh, mem_inter.2 ⟨hj, hC⟩, hd, hg, hc, ?_, ?_⟩
  · rintro ⟨-, h⟩
    have := h 0 (by rw [hS]; exact mem_univ _)
    rw [message_digits, message_zero B t 1 hz1 hz2] at this
    exact hδ (by simpa using this)
  · rintro ⟨B', hb, hcert, -⟩
    rw [(find_some (find_put hf _)).1] at hb
    cases hb
    exact absurd (hc.symm.trans hcert) (by simp)

set_option maxRecDepth 20000 in
/-- The run up to the guess, for any event and any bound that holds from there. -/
theorem share_lo (δ : Tag r) (goal : Final 2 r → Record 2 r → Prop) (c : ℝ≥0∞)
    (last : ∀ (Γ : Setting 2) (s : Pair) (sh : Fin 2 → Vec 5 Fq) (st : State 2 r) (X : Hidden) (past : Record 2 r)
      (B : Batch 2 r) (t : Attempt 2 r), find st 0 0 = some (B, t) → B.honest = true → (1 : Fin 2) ∈ Γ.C → B.S = univ →
      t.Due Γ B.S .digits → t.got 1 .digits = none → B.cert none = none → B.sg 1 = ⟨0, 0, 0, 0⟩ → t.sg 1 = ⟨0, 0⟩ →
      c ≤ law (((Prog.draw (unif (Tag r)) fun g => (Prog.ask (Sum.inr (.deliver 0 0 .digits 1 (0, Pi.single 0 δ, g))) fun _ =>
        Prog.ret ([], ⟨[], 0, 0⟩) : Prog (Empty ⊕ Ask 2 r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig))).serve
          (hostR Γ Γ.a.2 sh) ((st, X), past)) >>= fun v => pure (goal ⟨Γ, s, sh, v.1, v.2.1.1, v.2.1.2⟩ v.2.2)) True) :
    c ≤ law (playRecorded 2 (guessForger (r := r) H expandA δ) goal) True := by
  unfold playRecorded
  refine lo_bind fun a _ => ?_
  refine lo_bind fun s _ => ?_
  refine lo_pure_bind (v := (({1} : Finset (Fin 2)), ())) ?_
  dsimp only
  rw [if_neg (by decide)]
  refine lo_bind fun coef _ => ?_
  set Γ : Setting 2 := ⟨H, a, image a.2 s, 2, {1}⟩ with hΓ
  set sh := Layer.shamir (modq s.1) coef with hsh
  have hC0 : (0 : Fin 2) ∉ Γ.C := by simp [Γ]
  have hC1 : (1 : Fin 2) ∈ Γ.C := by simp [Γ]
  refine lo_ask_draw _ _ _ _ _ (rec_draw (batch_eq Γ a.2 sh [] 0 univ (by simp [Γ]) true noBatch noCoord)) fun sg₀ _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun co₀ _ => ?_
  dsimp only [pure, Prog.bind]
  refine lo_ask_draw _ _ _ _ _ (rec_draw (prepare_eq Γ a.2 sh _ _ 0 _ rfl (fun _ => rfl) 0 noAtt 0)) fun sg₁ _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun co₁ _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun xi _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun u _ => ?_
  refine lo_draw_bind₂ _ _ _ _ fun e _ => ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (rec_pure (request_eq Γ a.2 sh _ _ 0 _ rfl bind₀ rfl rfl (by simp) (fun a t h hs => by
      cases a with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp at hs
      | succ a => simp at h))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (rec_pure (bind_eq Γ a.2 sh _ _ 0 _ rfl 0 bind₀ (Finset.mem_sdiff.2 ⟨mem_univ _, hC0⟩) rfl
    (fun _ => by simp) (by simp) (by simp))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (rec_pure (start_eq Γ a.2 sh _ _ 0 0 _ _ rfl bind₀ rfl rfl rfl rfl (fun j hj => by
      fin_cases j
      · exact List.mem_singleton.2 rfl
      · exact absurd (Finset.mem_sdiff.1 hj).2 (by simp [Γ])) le_rfl)) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  set sgB : Fin 2 → SignerBatch 2 r := fun j => if j ∈ Γ.C then noBatch j else sg₀ j with hsgB
  set coB : CoordBatch 2 r := if true = true then co₀ else noCoord with hcoB
  set sgT : Fin 2 → SignerAtt 2 r := fun j => if j ∈ Γ.C then noAtt j else sg₁ j with hsgT
  set Bref := refBatch univ sgB coB (loadPub univ sgB coB sh) with hBref
  set tref := refAtt sgT with htref
  refine lo_ask _ _ _ _ (rec_pure (first_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl 0 bind₀ rfl
    (Finset.mem_sdiff.2 ⟨mem_univ _, hC0⟩) rfl rfl le_rfl (fun j hj => by
      fin_cases j
      · exact List.mem_singleton.2 rfl
      · exact absurd (Finset.mem_sdiff.1 hj).2 (by simp [Γ])) (fun _ => rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  refine lo_ask _ _ _ _ (rec_pure (deliver_eq Γ a.2 sh (B₀ := Bref) (t₀ := tref) _ _ 0 0 _ _ rfl .digits 0 0 0
    (X' := drawnRows a.2 0 xi u e) (by rfl) (by rfl) hC0 (by exact ⟨rfl, rfl, rfl, rfl⟩) (by rfl) (by rfl) (by rfl) (by rfl)
    (by rfl) (mem_univ _) (by rfl) (by rfl))) ?_
  dsimp only [pure, Prog.bind, Batch.put, Attempt.send, Attempt.take, List.set_cons_zero, List.nil_append, List.cons_append]
  exact last Γ s sh _ _ _ _ _ rfl rfl hC1 rfl (by rfl) (by rfl) rfl (by rfl) (by rfl)

/-- **A false message goes uncaught with chance `q^-r`.** With two holders, holder 1 corrupt, an honest coordinator, one batch
and one prepared attempt, a message with a false tag share and a guessed tag for the coordinator is taken and not published
with chance exactly `q^-r`. So the bound `nb q^-r` of `GyreHelped.Blame.FalseShareCaught` is attained at `nb = 1`. -/
theorem share_missed (δ : Tag r) (hδ : δ ≠ 0) :
    (guessForger H expandA δ).Bounds 1 1 ∧
      (World.plain H expandA).Pr (playRecorded 2 (guessForger (r := r) H expandA δ) Final.MissedShare) = 1 / (q : ℝ) ^ r := by
  refine ⟨guessForger_bounds H expandA δ, le_antisymm ?_ ?_⟩
  · simpa using blameFalseShareCaught' H expandA 2 r 2 1 1 _ (guessForger_bounds H expandA δ) (by norm_num [q])
  · rw [← card_tag, ← mul_one (Fintype.card (Tag r) : ℝ≥0∞)⁻¹]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (share_lo H expandA δ _ _ fun Γ s sh st X past _ _ =>
      share_last Γ s sh st X past δ hδ)

/-- Holder 1 sent a message of the digits with the tag share `δ` for holder 0, where its true tag share is zero, the coordinator
has published this message, and on it the judge names holder 1. -/
def CaughtShare (δ : Tag r) (f : Final 2 r) (past : Record 2 r) : Prop :=
  ∃ g st B t, (Ask.deliver 0 0 .digits 1 (0, Pi.single 0 δ, g), st) ∈ past ∧ find st 0 0 = some (B, t) ∧ B.honest = true ∧
    (message B t 1 .digits 0).2.1 0 = 0 ∧ f.Holds 0 none (.share 0 0 .digits 0 1 (0, Pi.single 0 δ, g)) (some 1)

/-- **Otherwise it is caught.** In the same run, but for `q^-r`, the coordinator publishes the message, and on it the judge names
the corrupt holder. -/
theorem share_caught (δ : Tag r) :
    1 - 1 / (q : ℝ) ^ r ≤ (World.plain H expandA).Pr (playRecorded 2 (guessForger (r := r) H expandA δ) (CaughtShare δ)) := by
  have h1 : (Fintype.card (Tag r) : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Fintype.card_pos)
  rw [← card_tag, ← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (share_lo H expandA δ _ _ ?_)
  intro Γ s sh st X past B t hf hh hC hS hd hg hc hz1 hz2
  have hj : (1 : Fin 2) ∈ B.S := by rw [hS]; exact mem_univ _
  have h0 : rowChal Row.digits (t.chal0 Γ B.S) = 0 := rowChal_ne (by decide) _
  refine lo_miss (shareTag B t 1 .digits 0 0 (Pi.single 0 δ)) fun g hne => ?_
  have step := deliverC_eq Γ Γ.a.2 sh st X 0 0 B t hf .digits 1 (0, Pi.single 0 δ, g) hC hh hc hj hd hg
  rw [h0, if_neg hne] at step
  refine lo_ask _ _ _ _ (rec_pure step) (lo_pure ?_)
  obtain ⟨e, hf'⟩ := Blame.find_cert hf (update B.cert none (some (.share 0 0 .digits 0 1 (0, Pi.single 0 δ, g))))
  exact ⟨g, st, B, t, List.mem_cons_self, hf, hh, by rw [message_zero B t 1 hz1 hz2]; rfl, _, e, by simp,
    if_pos ⟨Or.inl hC, _, t, hf', hj, hne⟩⟩
end Game

/-! ## The size of the terms -/

/-- Over `2^59` batches at `r = 6`, `nb q^-r` lies between `2^-79` and `2^-78`, and `nb T q^-r` at `T = 13` between `2^-76` and
`2^-75`. At `r = 9` the latter is under `2^-144`. For `2^64` signatures at a pass rate of `0.181`, in full batches of 68 attempts,
`nb T q^-r` at `r = 6` and `T = 13` lies between `2^-74` and `2^-73`. The count `nb` takes in every batch that the adversary starts, whatever it
holds. The term lies between `2^-71` and `2^-70` at `nb = 2^64`, and between `2^-68` and `2^-67` at as many batches as these signatures take attempts. -/
theorem mac_terms : (1 / 2 ^ 79 < 2 ^ 59 / (q : ℝ) ^ 6 ∧ 2 ^ 59 / (q : ℝ) ^ 6 < 1 / 2 ^ 78) ∧
    (1 / 2 ^ 76 < 2 ^ 59 * 13 / (q : ℝ) ^ 6 ∧ 2 ^ 59 * 13 / (q : ℝ) ^ 6 < 1 / 2 ^ 75) ∧
    2 ^ 59 * 13 / (q : ℝ) ^ 9 < 1 / 2 ^ 144 ∧
    (1 / 2 ^ 74 < 2 ^ 64 / (0.181 * 68) * 13 / (q : ℝ) ^ 6 ∧ 2 ^ 64 / (0.181 * 68) * 13 / (q : ℝ) ^ 6 < 1 / 2 ^ 73) ∧
    (1 / 2 ^ 71 < 2 ^ 64 * 13 / (q : ℝ) ^ 6 ∧ 2 ^ 64 * 13 / (q : ℝ) ^ 6 < 1 / 2 ^ 70) ∧
    (1 / 2 ^ 68 < 2 ^ 64 / 0.181 * 13 / (q : ℝ) ^ 6 ∧ 2 ^ 64 / 0.181 * 13 / (q : ℝ) ^ 6 < 1 / 2 ^ 67) := by
  norm_num [q]

end GyreHelped.Witness.BlameMissed
