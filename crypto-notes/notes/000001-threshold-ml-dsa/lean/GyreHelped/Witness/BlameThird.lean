import GyreHelped.Witness.BlameMissed
/-! # Public blame: false sums in round 3

Round 3 hands two sums to a signer, that of the nonce row, which reads the key, and that of `X₃`. With one holder, a corrupt
coordinator, one batch and one prepared attempt, this file plays the game with a record to this round. A false nonce sum with a
guessed tag is accepted with chance exactly `q^-r` (`nonce_missed`), so the bound of `GyreHelped.Blame.FalseSumCaught` is
attained on this row too. If both tags fail, the signer publishes the nonce sum, whose value may be true (`shielded`). -/
noncomputable section
namespace GyreHelped.Witness.BlameThird
open Classical Function Common
open Finset hiding image
open GyreHelped.Blame
open GyreHelped.Witness.BlameRun
open GyreHelped.Witness.BlameGuess
open GyreHelped.Witness.BlameMissed
open GyreHelped.Witness.BlameCertify (sentOf)
open LowerBounds.Exact (law)
open scoped ENNReal BigOperators
variable {N r : ℕ}

/-- The adversary's part of a run. -/
abbrev Net (N r : ℕ) := Prog (Empty ⊕ Ask N r) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig)

/-- With one holder and a corrupt coordinator: a batch, one attempt after `D = 0`, a binding and round 1, and then `k` on the
attempt's public values and the holder's message. -/
def afterFirst (k : Option (AttPub 1 r) → Step 1 r → Net 1 r) : Net 1 r :=
  .ask (.inr (.batch univ false noBatch noCoord)) fun _ =>
  .ask (.inr (.prepare 0 0 noAtt 0)) fun (p : Option (AttPub 1 r)) =>
  .ask (.inr (.bind 0 0 bind₀)) fun _ =>
  .ask (.inr (.first 0 0 0)) fun (o : Step 1 r) => k p o

/-- The value `Δ` of a row in the public values of a new attempt, or zero. -/
def handedRow (row : Row) : Option (AttPub N r) → Vec 6 Fq
  | some p => p.handed row
  | none => 0
/-- The second message that a step sends, or zero. -/
def sent2 : Step N r → Msg N r
  | .sends (_ :: m :: _) => m
  | _ => 0

/-- What holds of the state after round 1. -/
structure Ready (Γ : Setting 1) (s : Pair) (sh : Fin 1 → Vec 5 Fq) (st : State 1 r) (X : Hidden) (B : Batch 1 r)
    (t : Attempt 1 r) : Prop where
  hf : find st 0 0 = some (B, t)
  hh : B.honest = false
  hS : B.S = univ
  hpub : B.pub = loadPub B.S B.sg B.co sh
  hatt : t.pub = attPub B t.sg t.co (X (0, 0))
  hsh : sh 0 = modq s.1
  hu : t.under 0 = some bind₀
  hc : B.cert (some 0) = none

theorem Ready.sum {Γ s sh st X} {B : Batch 1 r} {t} (h : Ready Γ s sh st X B t) (row : Row) (c : Fin 256 → ℤ) :
    t.pub.handed row + (message B t 0 row c).1 = X (0, 0) row + toRow (8 • scale (rowChal row c) (modq s.1)) := by
  have key := sum_messages h.hpub h.hatt row c
  rw [h.hS, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton] at key
  rw [show (default : Fin 1) = 0 from rfl] at key
  rw [key]
  simp [Layer.weight, h.hsh]

theorem Ready.tag {Γ s sh st X} {B : Batch 1 r} {t} (h : Ready Γ s sh st X B t) (row : Row) (c : Fin 256 → ℤ) :
    (message B t 0 row c).2.1 0 = sumTag B t 0 row c (t.pub.handed row + (message B t 0 row c).1) := by
  have key := sumTag_messages h.hpub h.hatt (i := 0) (by rw [h.hS]; exact mem_univ _) row c
  rw [h.hS, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton] at key
  rw [show (default : Fin 1) = 0 from rfl] at key
  exact key.symm

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- The adversary names no corrupt holder, is the coordinator of its batch, and runs `afterFirst`. -/
def contForger (k : Option (AttPub 1 r) → Step 1 r → Net 1 r) : Forger H expandA 1 r where
  σ := Unit
  first _ := pure (∅, ())
  rest _ _ := afterFirst k

set_option maxRecDepth 20000 in
theorem cont_lo (k₀ : Option (AttPub 1 r) → Step 1 r → Net 1 r) (goal : Final 1 r → Record 1 r → Prop) (c : ℝ≥0∞)
    (last : ∀ (Γ : Setting 1) (s : Pair) (sh : Fin 1 → Vec 5 Fq) (st : State 1 r) (X : Hidden) (past : Record 1 r)
      (B : Batch 1 r) (t : Attempt 1 r) (P : AttPub 1 r) (m : Msg 1 r), Ready Γ s sh st X B t → t.took 0 = (fun _ => none) →
      P = t.pub → m = message B t 0 .digits 0 →
      c ≤ law (((k₀ (some P) (.sends [m])).serve
          (hostR Γ Γ.a.2 sh) ((st, X), past)) >>= fun v => pure (goal ⟨Γ, s, sh, v.1, v.2.1.1, v.2.1.2⟩ v.2.2)) True) :
    c ≤ law (playRecorded 1 (contForger (r := r) H expandA k₀) goal) True := by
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
  refine last Γ s sh _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, by rfl, ?_, ?_, by rfl, by rfl⟩ (by rfl) (by rfl) (by rfl)
  · rfl
  · simp [sh, Layer.shamir]
end Game

theorem second_gen (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (st : State N r) (X : Hidden) (b a : ℕ)
    (B : Batch N r) (t : Attempt N r) (hf : find st b a = some (B, t)) (i : Fin N) (M : Vec 6 Fq) (tag : Tag r) (β : Binding)
    (hu : t.under i = some β) (hh : B.honest = false) (hc : B.cert (some i) = none) (htk : t.took i .digits = none)
    (htag : tag = sumTag B t i .digits 0 M) (c : Fin 256 → ℤ) (hcc : c = (t.take i .digits M).chalOf Γ i) :
    host Γ A sh (.inr (.second b a i (M, tag))) (st, X) =
      pure (.sends [message B t i .nonce c, message B t i .rounding c],
        st.set b (B.put a (((t.take i .digits M).send i .nonce (message B t i .nonce c)).send i .rounding (message B t i .rounding c))), X) := by
  subst hcc
  simp only [host, parties, hf, hu, received, hh, Bool.false_eq_true, if_false]
  rw [if_pos ⟨hc, htk⟩, if_pos ⟨htag, trivial⟩]
  rfl

theorem chal_send (Γ : Setting N) (t : Attempt N r) (i j : Fin N) (row : Row) (m : Msg N r) : (t.send i row m).chalOf Γ j = t.chalOf Γ j := rfl
theorem same_put (B : Batch N r) (t t' : Attempt N r) (a : ℕ) (h : t'.sg = t.sg) : Same (B.put a t') t' B t := ⟨rfl, rfl, rfl, h⟩

/-- Round 2 passed with the true sum: the state before round 3. -/
theorem second_true' {Γ s sh st X} {B : Batch 1 r} {t} (h : Ready Γ s sh st X B t) (htk : t.took 0 = fun _ => none) :
    ∃ t', host Γ Γ.a.2 sh (.inr (.second 0 0 0 (t.pub.handed .digits + (message B t 0 .digits 0).1, (message B t 0 .digits 0).2.1 0))) (st, X) =
      pure (.sends [message (B.put 0 t') t' 0 .nonce (t'.chalOf Γ 0), message (B.put 0 t') t' 0 .rounding (t'.chalOf Γ 0)], st.set 0 (B.put 0 t'), X) ∧
      Ready Γ s sh (st.set 0 (B.put 0 t')) X (B.put 0 t') t' ∧ t'.pub = t.pub ∧ (∃ E, t'.took 0 .digits = some E) ∧
      t'.took 0 .nonce = none ∧ t'.took 0 .rounding = none ∧ (t'.sent 0 .nonce).isSome ∧ (t'.sent 0 .rounding).isSome := by
  have htd : t.took 0 .digits = none := by rw [htk]
  have htag := h.tag .digits 0
  generalize t.pub.handed .digits + (message B t 0 .digits 0).1 = M at htag ⊢
  generalize (message B t 0 .digits 0).2.1 0 = tag at htag ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = (t.take 0 .digits M).chalOf Γ 0 := ⟨_, rfl⟩
  have step := second_gen Γ Γ.a.2 sh st X 0 0 B t h.hf 0 M tag bind₀ h.hu h.hh h.hc htd htag c hc
  obtain ⟨m₂, h₂⟩ : ∃ m, m = message B t 0 .nonce c := ⟨_, rfl⟩
  obtain ⟨m₃, h₃⟩ : ∃ m, m = message B t 0 .rounding c := ⟨_, rfl⟩
  rw [← h₂, ← h₃] at step
  refine ⟨((t.take 0 .digits M).send 0 .nonce m₂).send 0 .rounding m₃, ?_, ⟨find_put h.hf _, h.hh, h.hS, h.hpub, h.hatt, h.hsh, h.hu, h.hc⟩, rfl,
    ⟨M, by simp [Attempt.send, Attempt.take]⟩, by simp [Attempt.send, Attempt.take, htk], by simp [Attempt.send, Attempt.take, htk],
    by simp [Attempt.send], by simp [Attempt.send]⟩
  have e := same_put B t (((t.take 0 .digits M).send 0 .nonce m₂).send 0 .rounding m₃) 0 rfl
  rw [message_congr e, message_congr e, chal_send, chal_send, ← hc, ← h₂, ← h₃]
  exact step

/-- Round 2 with the true sum and tag, and then round 3: the nonce sum moved by `e₂`, with the tag that `f₂` makes of the true
tag and a uniform guess, and the sum of `X₃` likewise by `e₃` and `f₃`. -/
def third (e₂ e₃ : Vec 6 Fq) (f₂ f₃ : Tag r → Tag r → Tag r) (p : Option (AttPub 1 r)) (o : Step 1 r) : Net 1 r :=
  .ask (.inr (.second 0 0 0 (handedRow .digits p + (sentOf o).1, (sentOf o).2.1 0))) fun (o₂ : Step 1 r) =>
  .draw (unif (Tag r)) fun g =>
  .ask (.inr (.third 0 0 0 (handedRow .nonce p + (sentOf o₂).1 + e₂, f₂ ((sentOf o₂).2.1 0) g)
    (handedRow .rounding p + (sent2 o₂).1 + e₃, f₃ ((sent2 o₂).2.1 0) g))) fun _ =>
  .ret ([], ⟨[], 0, 0⟩)

theorem third_pass {Γ s sh st X} {B : Batch 1 r} {t} (h : Ready Γ s sh st X B t) {E} (hE : t.took 0 .digits = some E)
    (hn : t.took 0 .nonce = none) (s₂ s₃ : Vec 6 Fq × Tag r) (h₂ : s₂.2 = sumTag B t 0 .nonce (t.chalOf Γ 0) s₂.1)
    (h₃ : s₃.2 = sumTag B t 0 .rounding (t.chalOf Γ 0) s₃.1) :
    ∃ o t', host Γ Γ.a.2 sh (.inr (.third 0 0 0 s₂ s₃)) (st, X) = pure (o, st.set 0 (B.put 0 t'), X) := by
  simp only [host, parties, h.hf, h.hu, hE, received, h.hh, Bool.false_eq_true, if_false]
  rw [if_pos ⟨h.hc, hn⟩, if_pos ⟨h₂, h₃, trivial, trivial⟩]
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem third_fail {Γ s sh st X} {B : Batch 1 r} {t} (h : Ready Γ s sh st X B t) {E} (hE : t.took 0 .digits = some E)
    (hn : t.took 0 .nonce = none) (s₂ s₃ : Vec 6 Fq × Tag r) (h₂ : s₂.2 ≠ sumTag B t 0 .nonce (t.chalOf Γ 0) s₂.1) :
    host Γ Γ.a.2 sh (.inr (.third 0 0 0 s₂ s₃)) (st, X) =
      pure ((drop st 0 B 0 (.sum 0 0 .nonce (t.chalOf Γ 0) 0 s₂.1 s₂.2)).1, (drop st 0 B 0 (.sum 0 0 .nonce (t.chalOf Γ 0) 0 s₂.1 s₂.2)).2, X) := by
  simp only [host, parties, h.hf, h.hu, hE, received, h.hh, Bool.false_eq_true, if_false]
  rw [if_pos ⟨h.hc, hn⟩, if_neg (fun x => h₂ x.1), if_neg h₂]

/-- The holder was handed a false sum of `X₃` whose tag fails, and it has published the nonce sum of the same ask, which has
its true value. On that statement the judge names the coordinator. -/
def Shielded (f : Final 1 r) (past : Record 1 r) : Prop :=
  ∃ s s' st B t, (Ask.third 0 0 0 s s', st) ∈ past ∧ find st 0 0 = some (B, t) ∧
    s'.1 ≠ f.truth 0 0 .rounding (t.chalOf f.Γ 0) ∧ s'.2 ≠ sumTag B t 0 .rounding (t.chalOf f.Γ 0) s'.1 ∧
    s.1 = f.truth 0 0 .nonce (t.chalOf f.Γ 0) ∧ f.Holds 0 (some 0) (.sum 0 0 .nonce (t.chalOf f.Γ 0) 0 s.1 s.2) none

section Third
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- **A false nonce sum is accepted with chance `q^-r`.** A false sum of the row that reads the key, with a guessed tag and beside
the true sum of `X₃`, leads to no published sum with chance exactly `q^-r`. -/
theorem nonce_missed (e : Vec 6 Fq) (he : e ≠ 0) :
    (World.plain H expandA).Pr (playRecorded 1 (contForger (r := r) H expandA (third e 0 (fun _ g => g) (fun τ _ => τ)))
      Final.MissedSum) = 1 / (q : ℝ) ^ r := by
  refine le_antisymm ?_ ?_
  · have hb : (contForger (r := r) H expandA (third e 0 (fun _ g => g) (fun τ _ => τ))).Bounds 1 1 := by
      intro _ _
      constructor <;> simp [contForger, afterFirst, third, Prog.Calls, Ask.isBatch, Ask.isPrepare, Sum.elim]
    simpa using blameFalseSumCaught' H expandA 1 r 1 1 1 _ hb (by norm_num [q])
  · rw [← BlameMissed.card_tag, ← mul_one (Fintype.card (Tag r) : ℝ≥0∞)⁻¹]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (cont_lo H expandA _ _ _ ?_)
    intro Γ s sh st X past B t P m h htk hP hm
    subst hP hm
    obtain ⟨t', step, h', hp, ⟨E, hE⟩, hn, hr, sn, sr⟩ := second_true' h htk
    refine lo_ask _ _ _ _ (rec_pure step) ?_
    set B' := B.put 0 t'
    set c := t'.chalOf Γ 0
    set M₂ := t.pub.handed .nonce + (message B' t' 0 .nonce c).1 + e with hM₂
    set M₃ := t.pub.handed .rounding + (message B' t' 0 .rounding c).1 + 0 with hM₃
    obtain ⟨o, t'', step3⟩ := third_pass h' hE hn (M₂, sumTag B' t' 0 .nonce c M₂) (M₃, (message B' t' 0 .rounding c).2.1 0) rfl
      (by rw [hM₃, add_zero, ← hp]; exact h'.tag .rounding c)
    refine lo_guess (sumTag B' t' 0 .nonce c M₂) (lo_ask _ _ _ _ (rec_pure step3) (lo_pure ?_))
    refine ⟨_, _, List.mem_cons_self, 0, 0, B', t', 0, .nonce, _, h'.hf, h'.hh, sn, hn, h'.hc, .nonce _ _, ?_, ?_⟩
    · change M₂ ≠ X (0, 0) .nonce + toRow (8 • scale (rowChal .nonce c) (modq s.1))
      rw [hM₂, ← hp, h'.sum .nonce c]
      intro x
      exact he (by simpa using x)
    · rintro ⟨_, _, -, B'', hb, hcert, -⟩
      rw [(find_some (find_put h'.hf t'')).1] at hb
      cases hb
      exact absurd (h'.hc.symm.trans hcert) (by simp)

/-- **The published sum may be true.** If the true nonce sum comes with a moved tag beside a false sum of `X₃` with a guessed tag,
then but for `q^-r` both tags fail, and the holder publishes the nonce sum. -/
theorem shielded (e : Vec 6 Fq) (he : e ≠ 0) (ε : Tag r) (hε : ε ≠ 0) :
    1 - 1 / (q : ℝ) ^ r ≤ (World.plain H expandA).Pr (playRecorded 1
      (contForger (r := r) H expandA (third 0 e (fun τ _ => τ + ε) (fun _ g => g))) Shielded) := by
  have h1 : (Fintype.card (Tag r) : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Fintype.card_pos)
  rw [← BlameMissed.card_tag, ← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (cont_lo H expandA _ _ _ ?_)
  intro Γ s sh st X past B t P m h htk hP hm
  subst hP hm
  obtain ⟨t', step, h', hp, ⟨E, hE⟩, hn, hr, sn, sr⟩ := second_true' h htk
  refine lo_ask _ _ _ _ (rec_pure step) ?_
  set B' := B.put 0 t'
  set c := t'.chalOf Γ 0
  set M₂ := t.pub.handed .nonce + (message B' t' 0 .nonce c).1 + 0 with hM₂
  set M₃ := t.pub.handed .rounding + (message B' t' 0 .rounding c).1 + e with hM₃
  have hfail : (message B' t' 0 .nonce c).2.1 0 + ε ≠ sumTag B' t' 0 .nonce c M₂ := by
    rw [hM₂, add_zero, ← hp, ← h'.tag .nonce c]
    intro x
    exact hε (by simpa using x)
  refine lo_miss (sumTag B' t' 0 .rounding c M₃) fun g hg => ?_
  refine lo_ask _ _ _ _ (rec_pure (third_fail h' hE hn (M₂, (message B' t' 0 .nonce c).2.1 0 + ε) (M₃, g) hfail)) (lo_pure ?_)
  refine ⟨(M₂, (message B' t' 0 .nonce c).2.1 0 + ε), (M₃, g), _, B', t', List.mem_cons_self, h'.hf, ?_, hg, ?_,
    judge_sum h'.hf h'.hh (by rw [h'.hS]; exact mem_univ _) hfail⟩
  · change M₃ ≠ X (0, 0) .rounding + toRow (8 • scale (rowChal .rounding c) (modq s.1))
    rw [hM₃, ← hp, h'.sum .rounding c]
    intro x
    exact he (by simpa using x)
  · change M₂ = X (0, 0) .nonce + toRow (8 • scale (rowChal .nonce c) (modq s.1))
    rw [hM₂, add_zero, ← hp, h'.sum .nonce c]
end Third
end GyreHelped.Witness.BlameThird
