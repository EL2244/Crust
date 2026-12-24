import Whiteout.Proof.General.Games
/-! # The ledgers of the parties bound the clock of the machine -/

open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Clock
variable {τ : Ty} {P : Par τ} (𝒜 : Adv τ) (L : Led P)

lemma upd2_apply {A B X : Type} (f : A → B → X) (a : A) (b : B) (x : X) (a' : A) (b' : B) :
    upd2 f a b x a' b' = if a' = a ∧ b' = b then x else f a' b' := by
  unfold upd2
  by_cases h : a' = a
  · subst h
    by_cases h' : b' = b
    · subst h'; simp
    · simp [h']
  · simp [h]

variable {L}

lemma wt_nonneg (S : L.Sound) (ct : τ.Ct) : 0 ≤ L.wt ct :=
  div_nonneg (S.dil_pos _).le (by positivity)

lemma wgt_nonneg (S : L.Sound) (ct : τ.Ct) : 0 ≤ L.wgt ct :=
  div_nonneg (S.dil_pos _).le (by positivity)

lemma specO_nonneg (S : L.Sound) (c : Option τ.Ch) (k : L.Slot) : 0 ≤ L.specO c k := by
  cases c with
  | none => exact le_rfl
  | some c => exact S.spec_nonneg c k

lemma val_nonneg (S : L.Sound) (ct : τ.Ct) (k : L.Slot) (e : Entry τ.Ch) : 0 ≤ L.val ct k e := by
  cases e with
  | none => exact le_rfl
  | reserved => exact mul_nonneg (wt_nonneg S _) S.Bc_pos.le
  | settled c => exact mul_nonneg (wt_nonneg S _) (S.spec_nonneg _ _)
  | flat => exact mul_nonneg (wt_nonneg S _) S.FL_nonneg

lemma val_entryOf (S : L.Sound) (ct : τ.Ct) (c : Option τ.Ch)
    (h : P.isSel ct → ∀ k, L.specO c k ≤ L.Bc) (k : L.Slot) :
    L.val ct k (P.entryOf ct c) ≤ L.val ct k (P.resv ct) := by
  unfold Par.entryOf Par.resv
  split_ifs with hs
  · cases c with
    | none => exact val_nonneg S ct k .reserved
    | some c => exact mul_le_mul_of_nonneg_left (h hs k) (wt_nonneg S _)
  · exact le_rfl

lemma none_le (S : L.Sound) (ct : τ.Ct) : P.isSel ct → ∀ k, L.specO none k ≤ L.Bc :=
  fun _ _ => S.Bc_pos.le
lemma entryOf_flat {ct : τ.Ct} (c : Option τ.Ch) (h : ¬ P.isSel ct) : P.entryOf ct c = .flat := if_neg h
lemma entryOf_some {ct : τ.Ct} (c : τ.Ch) (h : P.isSel ct) : P.entryOf ct (some c) = .settled c := if_pos h

lemma chosen_le (S : L.Sound) {ct : τ.Ct} {t W : τ.G} {cts : Fin τ.K2 → τ.CT} (hs : P.isSel ct)
    (k : L.Slot) : L.specO (P.chosen ct t W cts) k ≤ L.Bc := by
  unfold Par.chosen
  cases h : P.Pick ct t W fun j => P.SIB (cts j) with
  | none => exact S.Bc_pos.le
  | some j => exact S.filter ct t W _ j hs h k

lemma sum_upd (led : τ.Pa → τ.Ct → Entry τ.Ch) (i : τ.Pa) (ct : τ.Ct) (e : Entry τ.Ch) (k : L.Slot) :
    ∑ ct', L.val ct' k (upd2 led i ct e i ct') + L.val ct k (led i ct) =
      ∑ ct', L.val ct' k (led i ct') + L.val ct k e := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ct),
    ← Finset.add_sum_erase _ (fun ct' => L.val ct' k (led i ct')) (Finset.mem_univ ct)]
  have : ∑ x ∈ Finset.univ.erase ct, L.val x k (upd2 led i ct e i x) =
      ∑ x ∈ Finset.univ.erase ct, L.val x k (led i x) :=
    Finset.sum_congr rfl fun x hx => by simp [upd2_apply, (Finset.mem_erase.1 hx).1]
  rw [this]
  simp only [upd2_apply, and_self, if_true]
  abel

lemma led_upd {led : τ.Pa → τ.Ct → Entry τ.Ch} {M : ℝ} {k : L.Slot}
    (h : ∀ i, ∑ ct, L.val ct k (led i ct) ≤ M) (i : τ.Pa) (ct : τ.Ct) (e : Entry τ.Ch)
    (he : ∑ ct', L.val ct' k (led i ct') + L.val ct k e ≤ M + L.val ct k (led i ct)) (i' : τ.Pa) :
    ∑ ct', L.val ct' k (upd2 led i ct e i' ct') ≤ M := by
  by_cases hi : i' = i
  · subst hi
    exact le_of_add_le_add_right ((sum_upd led i' ct e k).le.trans he)
  · simpa [upd2_apply, hi] using h i'

lemma sum_change {f g : τ.Ct → ℝ} (ct : τ.Ct) (h : ∀ x, x ≠ ct → g x = f x) (h0 : f ct = 0) :
    ∑ x, g x = ∑ x, f x + g ct := by
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ ct), ← Finset.add_sum_erase _ f (Finset.mem_univ ct),
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_erase.1 hx).1, h0]
  ring
def Spent (b : Base τ) (j : τ.Pa) (ct : τ.Ct) : Prop := b.fr j (ct.2.2 j) = none ∧ ct.2.2 j ∈ b.seen

structure Inv (L : Led P) (y : Y4 τ) : Prop where
  opn : ∀ j ct, (y.b.opn j ct).isSome → Spent y.b j ct ∧ j ∈ P.HS ct ∧ y.b.led j ct = P.resv ct
  opened : ∀ ct, y.opened ct → P.allowed ct.kc ct.2.1.card ∧ (∀ j ∈ P.HS ct, Spent y.b j ct) ∧
    (P.isSel ct → ∀ k, L.specO (y.rcd ct).1 k ≤ L.Bc)
  live : ∀ ct, y.live ct → y.cnt ct
  cnt : ∀ ct, y.cnt ct → y.opened ct
  entry : ∀ ct, y.cnt ct → P.isSel ct → ∀ c, (y.rcd ct).1 = some c → ∀ j ∈ P.HS ct,
    y.b.led j ct = .reserved ∨ y.b.led j ct = .settled c
  entryF : ∀ ct, y.opened ct → ¬ P.isSel ct → ∀ j ∈ P.HS ct, y.b.led j ct = .flat
  done : ∀ ct, y.cnt ct → ¬ y.live ct → ∀ j, y.b.opn j ct = none
  ans : ∀ ct j, (y.a.ans ct j).isSome → y.b.opn j ct = none ∧ Spent y.b j ct
  led : ∀ k i, ∑ ct, L.val ct k (y.b.led i ct) ≤ L.Bsig
  flat : ∀ k, L.flatA y k ≤ L.flatN y + L.slack

structure Quiet (b b' : Base τ) : Prop where
  spent : ∀ j ct, Spent b j ct → Spent b' j ct
  opn : b'.opn = b.opn
  led : b'.led = b.led

lemma Inv.quiet {y : Y4 τ} (I : Inv L y) {b' : Base τ} (Q : Quiet y.b b') : Inv L { y with b := b' } where
  opn j ct h := by
    have := I.opn j ct (by simpa [Q.opn] using h)
    exact ⟨Q.spent _ _ this.1, this.2.1, by simpa [Q.led] using this.2.2⟩
  opened ct h := ⟨(I.opened ct h).1, fun j hj => Q.spent _ _ ((I.opened ct h).2.1 j hj),
    (I.opened ct h).2.2⟩
  live := I.live
  cnt := I.cnt
  entry ct h hs c hc j hj := by simpa [Q.led] using I.entry ct h hs c hc j hj
  entryF ct h hs j hj := by simpa [Q.led] using I.entryF ct h hs j hj
  done ct h h' j := by simpa [Q.opn] using I.done ct h h' j
  ans ct j h := ⟨by simpa [Q.opn] using (I.ans ct j h).1, Q.spent _ _ (I.ans ct j h).2⟩
  led k i := by simpa [Q.led] using I.led k i
  flat := I.flat
lemma quiet_say (b : Base τ) (q : Qry τ) (r : Rsp τ) : Quiet b (b.say q r) := ⟨fun _ _ h => h, rfl, rfl⟩

lemma quiet_hcm {b b' : Base τ} {i : τ.Pa} {wh : τ.Wh} (h : b' ∈ (b.hcm i wh).support) : Quiet b b' := by
  unfold Base.hcm at h
  split at h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; exact quiet_say _ _ _
  · simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨cm, -, rfl⟩ := h
    split_ifs
    · exact quiet_say _ _ _
    · exact ⟨fun j ct h => ⟨h.1, Finset.mem_insert_of_mem h.2⟩, rfl, rfl⟩

lemma quiet_s1 {b b' : Base τ} {i : τ.Pa} {kc : τ.Kc} (h : b' ∈ (b.s1 P i kc).support) : Quiet b b' := by
  unfold Base.s1 at h
  split_ifs at h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; exact quiet_say _ _ _
  · simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨cm, -, rfl⟩ := h
    split_ifs with hs
    · exact quiet_say _ _ _
    · refine ⟨fun j ct h => ⟨?_, Finset.mem_insert_of_mem h.2⟩, rfl, rfl⟩
      show upd2 b.fr i cm (some kc) j (ct.2.2 j) = none
      rw [upd2_apply, if_neg fun e : j = i ∧ ct.2.2 j = cm => hs (e.2 ▸ h.2)]
      exact h.1

lemma spent_bind2 {b : Base τ} {i : τ.Pa} {ct : τ.Ct} {wh : τ.Wh} {r : τ.Z} {j : τ.Pa} {ct' : τ.Ct}
    (h : Spent b j ct') : Spent (b.bind2 P i ct wh r) j ct' := by
  refine ⟨?_, Finset.mem_union_left _ h.2⟩
  show upd2 b.fr i (ct.2.2 i) none j (ct'.2.2 j) = none
  rw [upd2_apply]
  split_ifs
  · rfl
  · exact h.1

lemma spent_bind2_self {b : Base τ} {i : τ.Pa} {ct : τ.Ct} (wh : τ.Wh) (r : τ.Z) (hi : i ∈ ct.2.1) :
    Spent (b.bind2 P i ct wh r) i ct := by
  refine ⟨?_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩
  show upd2 b.fr i (ct.2.2 i) none i (ct.2.2 i) = none
  simp [upd2_apply]

lemma can2_mem {b : Base τ} {i : τ.Pa} {ct : τ.Ct} (h : b.can2 P i ct) : i ∈ P.HS ct :=
  Finset.mem_sdiff.2 ⟨h.2.2.1, h.2.1⟩

lemma Inv.not_opened {y : Y4 τ} (I : Inv L y) {i : τ.Pa} {ct : τ.Ct} (h : y.b.can2 P i ct) :
    ¬ y.opened ct := fun ho => by
  have := ((I.opened ct ho).2.1 i (can2_mem h)).1
  rw [h.1] at this; simp at this

lemma Inv.bind (S : L.Sound) {y : Y4 τ} (I : Inv L y) {i : τ.Pa} {ct : τ.Ct} (h : y.b.can2 P i ct)
    (wh : τ.Wh) (r : τ.Z) (df : Dfr τ) : Inv L { y with b := y.b.bind2 P i ct wh r, df := df } where
  opn j ct' hj := by
    by_cases e : j = i ∧ ct' = ct
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨spent_bind2_self wh r h.2.2.1, can2_mem h, by simp [Base.bind2, upd2_apply]⟩
    · have := I.opn j ct' (by simpa [Base.bind2, Base.say, upd2_apply, e] using hj)
      exact ⟨spent_bind2 this.1, this.2.1, by simpa [Base.bind2, Base.say, upd2_apply, e] using this.2.2⟩
  opened ct' ho := ⟨(I.opened ct' ho).1, fun j hj => spent_bind2 ((I.opened ct' ho).2.1 j hj),
    (I.opened ct' ho).2.2⟩
  live := I.live
  cnt := I.cnt
  entry ct' hc hs c hr j hj := by
    have e : ¬ (j = i ∧ ct' = ct) := fun e => I.not_opened h (e.2 ▸ I.cnt ct' hc)
    simpa [Base.bind2, Base.say, upd2_apply, e] using I.entry ct' hc hs c hr j hj
  entryF ct' hc hs j hj := by
    have e : ¬ (j = i ∧ ct' = ct) := fun e => I.not_opened h (e.2 ▸ hc)
    simpa [Base.bind2, Base.say, upd2_apply, e] using I.entryF ct' hc hs j hj
  done ct' hc hl j := by
    have e : ¬ (j = i ∧ ct' = ct) := fun e => I.not_opened h (e.2 ▸ I.cnt ct' hc)
    simpa [Base.bind2, Base.say, upd2_apply, e] using I.done ct' hc hl j
  ans ct' j ha := by
    have e : ¬ (j = i ∧ ct' = ct) := fun e => by
      have := (I.ans ct' j ha).2.1
      rw [e.1, e.2, h.1] at this; simp at this
    exact ⟨by simpa [Base.bind2, Base.say, upd2_apply, e] using (I.ans ct' j ha).1,
      spent_bind2 (I.ans ct' j ha).2⟩
  led k i' := led_upd (I.led k) i ct (P.resv ct)
    (le_trans (S.ok _ _ h.2.2.2.2 k) (le_add_of_nonneg_right (val_nonneg S _ _ _))) i'
  flat := I.flat

lemma Inv.shut {y : Y4 τ} (I : Inv L y) {i : τ.Pa} {ct : τ.Ct} (ho : (y.b.opn i ct).isSome)
    {b' : Base τ} {e : Entry τ.Ch} (hfr : b'.fr = y.b.fr) (hseen : b'.seen = y.b.seen)
    (hopn : b'.opn = upd2 y.b.opn i ct none) (hled : b'.led = upd2 y.b.led i ct e) {a' : Ans τ}
    (ha : ∀ ct' j, (a'.ans ct' j).isSome → (y.a.ans ct' j).isSome ∨ (j = i ∧ ct' = ct))
    {lv cn : τ.Ct → Prop} (h1 : ∀ ct', lv ct' → cn ct') (h2 : ∀ ct', cn ct' → y.cnt ct')
    (h3 : ∀ ct', cn ct' → ¬ lv ct' → ¬ y.live ct' ∨ (ct' = ct ∧ ∀ j, j ≠ i → y.b.opn j ct = none))
    (he : ∀ k, L.val ct k e ≤ L.val ct k (P.resv ct)) (he3 : ¬ P.isSel ct → e = .flat)
    (he2 : cn ct → P.isSel ct → ∀ c, (y.rcd ct).1 = some c → e = .settled c) :
    Inv L { y with b := b', a := a', live := lv, cnt := cn } := by
  have sp : ∀ j ct', Spent y.b j ct' → Spent b' j ct' := fun j ct' h => by
    unfold Spent at h ⊢; rw [hfr, hseen]; exact h
  refine ⟨fun j ct' hj => ?_, fun ct' h => ?_, h1, fun ct' h => I.cnt ct' (h2 ct' h),
    fun ct' hc hs c hr j hj => ?_, fun ct' hc hs j hj => ?_, fun ct' hc hl j => ?_,
    fun ct' j h => ?_, fun k i' => ?_, I.flat⟩
  · have e' : ¬ (j = i ∧ ct' = ct) := fun e' => by simp [hopn, upd2_apply, e'] at hj
    have := I.opn j ct' (by simpa [hopn, upd2_apply, e'] using hj)
    exact ⟨sp _ _ this.1, this.2.1, by simpa [hled, upd2_apply, e'] using this.2.2⟩
  · exact ⟨(I.opened ct' h).1, fun j hj => sp _ _ ((I.opened ct' h).2.1 j hj), (I.opened ct' h).2.2⟩
  · by_cases e' : j = i ∧ ct' = ct
    · obtain ⟨rfl, rfl⟩ := e'
      right; simp [hled, upd2_apply, he2 hc hs c hr]
    · simpa [hled, upd2_apply, e'] using I.entry ct' (h2 ct' hc) hs c hr j hj
  · by_cases e' : j = i ∧ ct' = ct
    · obtain ⟨rfl, rfl⟩ := e'
      simp [hled, upd2_apply, he3 hs]
    · simpa [hled, upd2_apply, e'] using I.entryF ct' hc hs j hj
  · show b'.opn j ct' = none
    rw [hopn, upd2_apply]
    split_ifs with e'
    · rfl
    · rcases h3 ct' hc hl with h | ⟨rfl, h⟩
      · exact I.done ct' (h2 ct' hc) h j
      · exact h j fun e'' => e' ⟨e'', rfl⟩
  · rcases ha ct' j h with h | ⟨rfl, rfl⟩
    · refine ⟨?_, sp _ _ (I.ans ct' j h).2⟩
      show b'.opn j ct' = none
      rw [hopn, upd2_apply]
      split_ifs
      · rfl
      · exact (I.ans ct' j h).1
    · exact ⟨by simp [hopn, upd2_apply], sp _ _ (I.opn _ _ ho).1⟩
  · show ∑ ct', L.val ct' k (b'.led i' ct') ≤ _
    rw [hled]
    refine led_upd (I.led k) i ct e ?_ i'
    rw [(I.opn i ct ho).2.2]
    exact add_le_add (I.led k i) (he k)

lemma put_ans (a : Ans τ) (ct : τ.Ct) (i : τ.Pa) (x v : τ.V) (ct' : τ.Ct) (j : τ.Pa)
    (h : ((a.put ct i x v).ans ct' j).isSome) : (a.ans ct' j).isSome ∨ (j = i ∧ ct' = ct) := by
  by_cases e : ct' = ct ∧ j = i
  · exact Or.inr ⟨e.2, e.1⟩
  · left; simpa [Ans.put, upd2_apply, e] using h

lemma Inv.plain (S : L.Sound) {y y' : Y4 τ} (I : Inv L y) (hop : y.op P 𝒜 ≠ 3) {g : τ.Pt → τ.CT}
    (h : y' ∈ (y.plain P 𝒜 g).support) : Inv L y' := by
  unfold Y4.plain at h
  cases hq : 𝒜.next y.b.view with
  | hcm i wh =>
    simp only [hq, PMF.support_map, Set.mem_image] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact I.quiet (quiet_hcm hb)
  | h p =>
    simp only [hq, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    exact I.quiet (quiet_say _ _ _)
  | s1 i kc =>
    simp only [hq, PMF.support_map, Set.mem_image] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact I.quiet (quiet_s1 hb)
  | s2 i ct =>
    simp only [hq] at h
    split_ifs at h with hc
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨r, -, rfl⟩ := h
      exact I.bind S hc _ _ _
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact I.quiet (quiet_say _ _ _)
  | s3 i ct whs =>
    simp only [hq] at h
    split at h
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact I.quiet (quiet_say _ _ _)
    · rename_i r hr
      have ho : (y.b.opn i ct).isSome := by simp [hr]
      by_cases hc : y.b.chk3 P ct whs
      · rw [if_pos hc] at h
        split at h
        · rename_i hm
          simp only [PMF.support_pure, Set.mem_singleton_iff] at h
          subst h
          refine I.shut ho (b' := y.b.close P i ct whs none .bot) (a' := y.a) (e := P.entryOf ct none)
            rfl rfl rfl rfl (fun _ _ h => Or.inl h) I.live
            (fun _ h => h) (fun _ _ h => Or.inl h) (val_entryOf S ct none (none_le S ct))
            (entryOf_flat _) fun hcn _ c hr' => ?_
          rw [if_pos (I.cnt ct hcn), hr'] at hm
          simp at hm
        · rename_i c hm
          simp only [PMF.support_map, Set.mem_image] at h
          obtain ⟨v, -, rfl⟩ := h
          refine I.shut ho (b' := y.b.close P i ct whs (some c) (.z v)) (e := P.entryOf ct (some c))
            rfl rfl rfl rfl (put_ans _ _ _ _ _) I.live
            (fun _ h => h) (fun _ _ h => Or.inl h) (val_entryOf S ct _ fun hs k => ?_) (entryOf_flat _)
            fun hcn hs c' hr' => ?_
          · rw [← hm]
            split_ifs with hop'
            · exact (I.opened ct hop').2.2 hs k
            · exact chosen_le S hs k
          · rw [if_pos (I.cnt ct hcn), hr'] at hm
            obtain rfl : c' = c := by injection hm
            exact entryOf_some _ hs
      · rw [if_neg hc] at h
        simp only [PMF.support_pure, Set.mem_singleton_iff] at h
        subst h
        exact I.quiet (quiet_say _ _ _)
  | ex i ct =>
    simp only [hq, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    unfold Base.ex
    split
    · exact I.quiet (quiet_say _ _ _)
    · rename_i r hr
      have ho : (y.b.opn i ct).isSome := by simp [hr]
      have hl : P.isSel ct → ¬ y.live ct := fun hs hl => hop (by simp [Y4.op, hq, ho, hl, hs])
      refine I.shut ho (a' := y.a) (b' := { y.b.say (.ex i ct) .bot with
          opn := upd2 y.b.opn i ct none, led := upd2 y.b.led i ct (P.entryOf ct none) })
        (e := P.entryOf ct none) rfl rfl rfl rfl (fun _ _ h => Or.inl h) I.live
        (fun _ h => h) (fun _ _ h => Or.inl h) (val_entryOf S ct none (none_le S ct)) (entryOf_flat _)
        fun hcn hs c _ => ?_
      have := I.done ct hcn (hl hs) i
      simp [hr] at this

lemma op_one {y : Y4 τ} {i : τ.Pa} {ct : τ.Ct} (ha : y.addr 𝒜 = some (i, ct)) (hop : y.op P 𝒜 = 1) :
    y.b.can2 P i ct ∧ y.b.liveLast P i ct := by
  unfold Y4.addr at ha
  unfold Y4.op at hop
  cases hq : 𝒜.next y.b.view <;> simp only [hq] at ha hop
  all_goals first | (exact absurd hop (by decide)) | skip
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
    by_contra e
    rw [if_neg e] at hop
    exact absurd hop (by decide)
  · split_ifs at hop <;> exact absurd hop (by decide)
  · split_ifs at hop <;> exact absurd hop (by decide)

lemma op_one_addr {y : Y4 τ} (hop : y.op P 𝒜 = 1) : ∃ i ct, y.addr 𝒜 = some (i, ct) := by
  unfold Y4.op at hop
  unfold Y4.addr
  cases hq : 𝒜.next y.b.view <;> simp only [hq] at hop ⊢
  all_goals first | (exact absurd hop (by decide)) | exact ⟨_, _, rfl⟩

lemma chal_sel (S : L.Sound) (y : Y4 τ) (i : τ.Pa) {ct : τ.Ct} (cts : Fin τ.K2 → τ.CT) (om : τ.G)
    (hs : P.isSel ct) (k : L.Slot) :
    L.specO (y.chal P L.fit ct (y.pick P i ct cts om) cts) k ≤ L.Bc := by
  unfold Y4.chal Y4.pick
  cases h : P.Pick ct y.b.view.1.1 (y.b.Wat P i ct (P.whOf y.df ct i om)) fun j => P.SIB (cts j) with
  | none => exact S.Bc_pos.le
  | some j =>
    simp only [Option.bind_some, hs, true_or, if_true]
    exact S.filter ct _ _ _ j hs h k

lemma chal_flat (S : L.Sound) {y : Y4 τ} (I : Inv L y) {ct : τ.Ct} (J : Option (Fin τ.K2))
    (cts : Fin τ.K2 → τ.CT) (hs : ¬ P.isSel ct) (k : L.Slot) :
    L.flatA y k + L.wgt ct * L.specO (y.chal P L.fit ct J cts) k ≤
      L.flatN y + L.wgt ct * L.FL + L.slack := by
  have h0 : L.flatA y k + L.wgt ct * L.specO none k ≤ L.flatN y + L.wgt ct * L.FL + L.slack := by
    have := I.flat k
    have := mul_nonneg (wgt_nonneg S ct) S.FL_nonneg
    simp only [Led.specO, mul_zero]; linarith
  unfold Y4.chal
  cases J with
  | none => exact h0
  | some j =>
    simp only [Option.bind_some, hs, false_or]
    split_ifs with hf
    · exact hf k
    · exact h0

lemma Inv.open (S : L.Sound) {y : Y4 τ} (I : Inv L y) {i : τ.Pa} {ct : τ.Ct}
    (h : y.b.can2 P i ct) (hl : y.b.liveLast P i ct) (cts : Fin τ.K2 → τ.CT) (om om' : τ.G) :
    Inv L (y.afterOpen P i ct (y.chal P L.fit ct (y.pick P i ct cts om') cts) cts om) := by
  have B := I.bind S h (P.whOf y.df ct i om) 0 y.df
  have all : ∀ j ∈ P.HS ct, ((y.b.bind2 P i ct (P.whOf y.df ct i om) 0).opn j ct).isSome := fun j hj => by
    by_cases e : j = i
    · simp [Base.bind2, upd2_apply, e]
    · simpa [Base.bind2, Base.say, upd2_apply, e] using hl.1 j hj e
  have cs := chal_sel S y i (ct := ct) cts om'
  have cf := chal_flat S I (ct := ct) (y.pick P i ct cts om') cts
  generalize y.chal P L.fit ct (y.pick P i ct cts om') cts = c0 at cs cf ⊢
  refine ⟨B.opn, fun ct' ho => ?_, fun ct' hv => ?_, fun ct' hc => ?_, fun ct' hc hs c hr j hj => ?_,
    fun ct' hc hs j hj => ?_, fun ct' hc hv j => ?_, B.ans, B.led, fun k => ?_⟩
  · by_cases e : ct' = ct
    · subst e
      refine ⟨h.2.2.2.1, fun j hj => (B.opn j ct' (all j hj)).1, ?_⟩
      simp only [Y4.afterOpen, Function.update_self]
      exact cs
    · have := B.opened ct' (by simpa [Y4.afterOpen, e] using ho)
      exact ⟨this.1, this.2.1, by simpa [Y4.afterOpen, e] using this.2.2⟩
  · by_cases e : ct' = ct
    · simp [Y4.afterOpen, e]
    · simpa [Y4.afterOpen, e] using I.live ct' (by simpa [Y4.afterOpen, e] using hv)
  · by_cases e : ct' = ct
    · simp [Y4.afterOpen, e]
    · simpa [Y4.afterOpen, e] using I.cnt ct' (by simpa [Y4.afterOpen, e] using hc)
  · by_cases e : ct' = ct
    · subst e
      exact Or.inl ((B.opn j ct' (all j hj)).2.2.trans (if_pos hs))
    · exact B.entry ct' (by simpa [Y4.afterOpen, e] using hc) hs c
        (by simpa [Y4.afterOpen, e] using hr) j hj
  · by_cases e : ct' = ct
    · subst e
      exact (B.opn j ct' (all j hj)).2.2.trans (if_neg hs)
    · exact B.entryF ct' (by simpa [Y4.afterOpen, e] using hc) hs j hj
  · by_cases e : ct' = ct
    · simp [Y4.afterOpen, e] at hv
    · exact B.done ct' (by simpa [Y4.afterOpen, e] using hc) (by simpa [Y4.afterOpen, e] using hv) j
  · have no := I.not_opened h
    have eA : L.flatA (y.afterOpen P i ct c0 cts om) k =
        L.flatA y k + if ¬ P.isSel ct then L.wgt ct * L.specO c0 k else 0 := by
      unfold Led.flatA
      rw [sum_change (f := fun x => if y.opened x ∧ ¬ P.isSel x then L.wgt x * L.specO (y.rcd x).1 k else 0)
        ct (fun x hx => by simp [Y4.afterOpen, hx]) (by simp [no])]
      simp [Y4.afterOpen]
    have eN : L.flatN (y.afterOpen P i ct c0 cts om) =
        L.flatN y + if ¬ P.isSel ct then L.wgt ct * L.FL else 0 := by
      unfold Led.flatN
      rw [sum_change (f := fun x => if y.opened x ∧ ¬ P.isSel x then L.wgt x * L.FL else 0)
        ct (fun x hx => by simp [Y4.afterOpen, hx]) (by simp [no])]
      simp [Y4.afterOpen]
    rw [eA, eN]
    by_cases hs : P.isSel ct
    · simpa [hs] using I.flat k
    · simpa [hs] using cf hs k

lemma Inv.reveal (S : L.Sound) {y : Y4 τ} (I : Inv L y) (hop : y.op P 𝒜 = 2) (z : τ.Z) :
    Inv L (y.afterReveal P 𝒜 z) := by
  unfold Y4.afterReveal
  split
  · rename_i i ct whs hq
    have hc : (y.b.opn i ct).isSome ∧ y.b.chk3 P ct whs ∧ y.live ct ∧ (y.rcd ct).1.isSome ∧
        y.a.last P ct i := by
      by_contra e
      simp only [Y4.op, hq, if_neg e] at hop
      exact absurd hop (by decide)
    split
    · rename_i r c hr hrc
      refine I.shut hc.1 (b' := y.b.close P i ct whs (some c) _) (e := P.entryOf ct (some c))
        rfl rfl rfl rfl (put_ans _ _ _ _ _)
        (fun ct' h => ?_) (fun _ h => h) (fun ct' _ h => ?_) (val_entryOf S ct _ ?_) (entryOf_flat _)
        fun _ hs c' hr' => ?_
      · by_cases e : ct' = ct
        · simp [e] at h
        · exact I.live ct' (by simpa [e] using h)
      · by_cases e : ct' = ct
        · refine Or.inr ⟨e, fun j hj => ?_⟩
          by_contra hn
          have hs : (y.b.opn j ct).isSome := Option.isSome_iff_ne_none.2 hn
          exact hn (I.ans ct j (hc.2.2.2.2 j (I.opn j ct hs).2.1 hj)).1
        · left; simpa [e] using h
      · rw [← hrc]
        exact (I.opened ct (I.cnt ct (I.live ct hc.2.2.1))).2.2
      · rw [hrc] at hr'
        obtain rfl : c = c' := by injection hr'
        exact entryOf_some _ hs
    · exact I
  · exact I

lemma Inv.withdraw (S : L.Sound) {y : Y4 τ} (I : Inv L y) (hop : y.op P 𝒜 = 3) :
    Inv L (y.afterWithdraw P 𝒜) := by
  unfold Y4.afterWithdraw
  split
  · rename_i i ct hq
    have hc : (y.b.opn i ct).isSome ∧ y.live ct ∧ P.isSel ct := by
      by_contra e
      simp only [Y4.op, hq, if_neg e] at hop
      exact absurd hop (by decide)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hc.1
    refine I.shut hc.1 (e := P.entryOf ct none) (a' := y.a) (by simp [Base.ex, hr, Base.say])
      (by simp [Base.ex, hr, Base.say]) (by simp [Base.ex, hr]) (by simp [Base.ex, hr])
      (fun _ _ h => Or.inl h) (fun ct' h => ?_) (fun ct' h => ?_) (fun ct' h h' => ?_)
      (val_entryOf S ct none (none_le S ct)) (entryOf_flat _) fun h => by simp at h
    · by_cases e : ct' = ct
      · simp [e] at h
      · simpa [e] using I.live ct' (by simpa [e] using h)
    · by_cases e : ct' = ct
      · simp [e] at h
      · simpa [e] using h
    · by_cases e : ct' = ct
      · simp [e] at h
      · left; simpa [e] using h'
  · exact I

lemma inv_start (S : L.Sound) (p : Pub τ) : Inv L (Y4.start p) where
  opn j ct h := by simp [Y4.start, Base.start] at h
  opened _ h := h.elim
  live _ h := h
  cnt _ h := h
  entry _ h := h.elim
  entryF _ h := h.elim
  done _ h := h.elim
  ans ct j h := by simp [Y4.start, Ans.start] at h
  led k i := by simpa [Y4.start, Base.start, Led.val] using S.Bsig_nonneg
  flat k := by simpa [Led.flatA, Led.flatN, Y4.start] using S.slack_nonneg

lemma inv_plainX (S : L.Sound) {x x' : X4 τ} (I : Inv L x.1) (hop : x.1.op P 𝒜 ≠ 3)
    (h : x' ∈ (plainX P 𝒜 x).support) : Inv L x'.1 := by
  simp only [plainX, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
  obtain ⟨t', -, y', hy, rfl⟩ := h
  exact I.plain 𝒜 S hop hy

lemma inv_step (S : L.Sound) (s : τ.Z) {p p' : X4 τ × (τ.Ct → τ.Z)} (I : Inv L p.1.1)
    (h : p' ∈ (step4 P 𝒜 L.fit s p).support) : Inv L p'.1.1 := by
  unfold step4 at h
  simp only at h
  split at h
  · rename_i ha
    simp only [PMF.support_map, Set.mem_image] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine inv_plainX 𝒜 S I (fun hop => ?_) hx
    unfold Y4.addr at ha
    unfold Y4.op at hop
    cases hq : 𝒜.next p.1.1.b.view <;> simp only [hq] at ha hop
    all_goals first | (exact absurd hop (by decide)) | simp at ha
  · rename_i i ct ha
    split_ifs at h with h1 h2 h3
    · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
      obtain ⟨cts, -, R, -, rfl⟩ := h
      exact I.open S (op_one 𝒜 ha h1).1 (op_one 𝒜 ha h1).2 cts _ _
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact I.reveal 𝒜 S h2 _
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at h
      subst h
      exact I.withdraw 𝒜 S h3
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact inv_plainX 𝒜 S I h3 hx

theorem inv_run (S : L.Sound) (s : τ.Z) (n : ℕ) : ∀ p ∈ (run4 P 𝒜 L.fit s n).support, Inv L p.1.1 := by
  induction n with
  | zero =>
    intro p h
    simp only [run4, run, startX, PMF.support_map, Set.mem_image] at h
    obtain ⟨x, ⟨sc, -, rfl⟩, rfl⟩ := h
    exact inv_start S _
  | succ n ih =>
    intro p' h
    simp only [run4, run, PMF.support_bind, Set.mem_iUnion] at h
    obtain ⟨p, hp, h⟩ := h
    exact inv_step 𝒜 S s (ih p hp) h

lemma he_ratio {ct : τ.Ct} (ha : P.allowed ct.kc ct.2.1.card) :
    1 ≤ (P.he ct : ℝ) ∧ 0 < (P.Cᶜ.card : ℝ) ∧
      (P.he ct : ℝ) * P.Cᶜ.card ≤ (P.HS ct).card * ((Fintype.card τ.Pa : ℝ) - P.f) := by
  have h1 := P.allowed_ge _ _ ha
  have h2 := P.f_le
  have h3 := P.card_C
  have h4 : ct.2.1.card ≤ Fintype.card τ.Pa := Finset.card_le_univ _
  have h5 : ct.2.1.card - P.C.card ≤ (P.HS ct).card := Finset.le_card_sdiff _ _
  have e1 : (P.he ct : ℝ) = ct.2.1.card - P.f := by unfold Par.he; rw [Nat.cast_sub (by omega)]
  have e2 : (P.Cᶜ.card : ℝ) = Fintype.card τ.Pa - P.C.card := by
    rw [Finset.card_compl, Nat.cast_sub (by omega)]
  have e3 : (ct.2.1.card : ℝ) - P.C.card ≤ (P.HS ct).card := by
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast h5
  have r1 : (P.f : ℝ) + 1 ≤ ct.2.1.card := by exact_mod_cast (by omega : P.f + 1 ≤ ct.2.1.card)
  have r3 : (P.C.card : ℝ) ≤ P.f := by exact_mod_cast h3
  have r4 : (ct.2.1.card : ℝ) ≤ Fintype.card τ.Pa := by exact_mod_cast h4
  rw [e1, e2]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.2 r3) (sub_nonneg.2 r4),
    mul_nonneg (sub_nonneg.2 e3) (by linarith : (0 : ℝ) ≤ (Fintype.card τ.Pa : ℝ) - P.f)]

def Held (L : Led P) (led : τ.Pa → τ.Ct → Entry τ.Ch) (k : L.Slot) (ct : τ.Ct) (T : ℝ) : Prop :=
  T = 0 ∨ (P.allowed ct.kc ct.2.1.card ∧ ∃ X, 0 ≤ X ∧ T = L.wgt ct * X ∧
    ∀ i ∈ P.HS ct, L.wt ct * X ≤ L.val ct k (led i ct))

lemma held_le (S : L.Sound) {led : τ.Pa → τ.Ct → Entry τ.Ch} {k : L.Slot}
    (hl : ∀ i, ∑ ct, L.val ct k (led i ct) ≤ L.Bsig) {T : τ.Ct → ℝ} (hT : ∀ ct, Held L led k ct (T ct)) :
    ∑ ct, T ct ≤ ((Fintype.card τ.Pa : ℝ) - P.f) * L.Bsig := by
  have hN : (0 : ℝ) ≤ (Fintype.card τ.Pa : ℝ) - P.f := sub_nonneg.2 (by exact_mod_cast S.f_le_N)
  by_cases hz : ∀ ct, T ct = 0
  · simpa [hz] using mul_nonneg hN S.Bsig_nonneg
  obtain ⟨ct0, h0⟩ := not_forall.1 hz
  have hpos := (he_ratio ((hT ct0).resolve_left h0).1).2.1
  have key : ∀ ct, T ct * P.Cᶜ.card ≤
      ((Fintype.card τ.Pa : ℝ) - P.f) * ∑ i ∈ P.Cᶜ, L.val ct k (led i ct) := fun ct => by
    have hs : 0 ≤ ∑ i ∈ P.Cᶜ, L.val ct k (led i ct) := Finset.sum_nonneg fun i _ => val_nonneg S _ _ _
    rcases hT ct with e | ⟨ha, X, hX, e, hh⟩
    · rw [e, zero_mul]; exact mul_nonneg hN hs
    · obtain ⟨r1, -, r2⟩ := he_ratio ha
      have a1 : ((P.HS ct).card : ℝ) * (L.wt ct * X) ≤ ∑ i ∈ P.Cᶜ, L.val ct k (led i ct) := by
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := P.HS ct)
          (fun j hj => Finset.mem_compl.2 (Finset.mem_sdiff.1 hj).2) fun i _ _ => val_nonneg S _ _ _)
        simpa using Finset.card_nsmul_le_sum (P.HS ct) _ _ hh
      have a2 : L.wgt ct = P.he ct * L.wt ct := by
        unfold Led.wgt Led.wt; field_simp
      have a3 : 0 ≤ L.wt ct * X := mul_nonneg (wt_nonneg S _) hX
      rw [e, a2]
      nlinarith [mul_le_mul_of_nonneg_right r2 a3, mul_le_mul_of_nonneg_left a1 hN]
  refine le_of_mul_le_mul_right ?_ hpos
  calc (∑ ct, T ct) * P.Cᶜ.card = ∑ ct, T ct * P.Cᶜ.card := Finset.sum_mul _ _ _
    _ ≤ ∑ ct, ((Fintype.card τ.Pa : ℝ) - P.f) * ∑ i ∈ P.Cᶜ, L.val ct k (led i ct) :=
        Finset.sum_le_sum fun ct _ => key ct
    _ = ((Fintype.card τ.Pa : ℝ) - P.f) * ∑ i ∈ P.Cᶜ, ∑ ct, L.val ct k (led i ct) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ((Fintype.card τ.Pa : ℝ) - P.f) * (P.Cᶜ.card * L.Bsig) := by
        refine mul_le_mul_of_nonneg_left ?_ hN
        simpa using Finset.sum_le_card_nsmul P.Cᶜ _ _ fun i _ => hl i
    _ = _ := by ring

noncomputable def nom (L : Led P) (y : Y4 τ) (k : L.Slot) (ct : τ.Ct) : ℝ :=
  (if y.cnt ct ∧ P.isSel ct then L.wgt ct * L.specO (y.rcd ct).1 k else 0) +
    if y.opened ct ∧ ¬ P.isSel ct then L.wgt ct * L.FL else 0

lemma Inv.held (S : L.Sound) {y : Y4 τ} (I : Inv L y) (k : L.Slot) (ct : τ.Ct) :
    Held L y.b.led k ct (nom L y k ct) := by
  unfold nom
  by_cases hs : P.isSel ct
  · by_cases hc : y.cnt ct
    · cases hr : (y.rcd ct).1 with
      | none => left; simp [hs, Led.specO]
      | some c =>
        have ho := I.opened ct (I.cnt ct hc)
        refine Or.inr ⟨ho.1, L.spec c k, S.spec_nonneg _ _, by simp [hs, hc, Led.specO], fun i hi => ?_⟩
        rcases I.entry ct hc hs c hr i hi with e | e
        · have := ho.2.2 hs k
          rw [hr] at this
          rw [e]; exact mul_le_mul_of_nonneg_left this (wt_nonneg S _)
        · rw [e]; exact le_rfl
    · left; simp [hs, hc]
  · by_cases ho : y.opened ct
    · refine Or.inr ⟨(I.opened ct ho).1, L.FL, S.FL_nonneg, by simp [hs, ho], fun i hi => ?_⟩
      rw [I.entryF ct ho hs i hi]; exact le_rfl
    · left; simp [hs, ho]

lemma Inv.TmS_le (S : L.Sound) {y : Y4 τ} (I : Inv L y) (k : L.Slot) :
    L.TmS y k + L.flatN y ≤ ∑ ct, nom L y k ct + L.flatA y k := by
  unfold Led.TmS Led.flatN Led.flatA nom
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ct _ => ?_
  have := mul_nonneg (wgt_nonneg S ct) (specO_nonneg S (y.rcd ct).1 k)
  have := I.cnt ct
  by_cases hs : P.isSel ct <;> by_cases hc : y.cnt ct <;> by_cases ho : y.opened ct <;>
    simp_all [add_comm]

lemma Inv.room (S : L.Sound) {y : Y4 τ} (I : Inv L y) {i : τ.Pa} {ct : τ.Ct} (h : y.b.can2 P i ct)
    (hl : y.b.liveLast P i ct) (k : L.Slot) :
    ∑ x, nom L y k x + L.wgt ct * (if P.isSel ct then L.Bc else L.FL) ≤
      ((Fintype.card τ.Pa : ℝ) - P.f) * L.Bsig := by
  have B := I.bind S h (Classical.arbitrary _) 0 y.df
  have no := I.not_opened h
  have nc : ¬ y.cnt ct := fun hc => no (I.cnt ct hc)
  have := held_le S (B.led k) (T := fun x => if x = ct then
      L.wgt ct * (if P.isSel ct then L.Bc else L.FL) else nom L y k x) fun x => by
    by_cases e : x = ct
    · subst e
      refine Or.inr ⟨h.2.2.2.1, if P.isSel x then L.Bc else L.FL, ?_, by simp, fun j hj => ?_⟩
      · split_ifs
        · exact S.Bc_pos.le
        · exact S.FL_nonneg
      · have : ((y.b.bind2 P i x (Classical.arbitrary _) 0).opn j x).isSome := by
          by_cases e : j = i
          · simp [Base.bind2, upd2_apply, e]
          · simpa [Base.bind2, Base.say, upd2_apply, e] using hl.1 j hj e
        rw [(B.opn j x this).2.2, Par.resv]
        split_ifs <;> exact le_rfl
    · simp only [if_neg e]
      exact B.held S k x
  rw [sum_change (f := nom L y k) ct (fun x hx => by simp [hx]) (by simp [nom, no, nc])] at this
  simpa using this

theorem ledgerInv (P : Par τ) (𝒜 : Adv τ) (L : Led P) : LedgerInv P 𝒜 L := fun S s n p hp => by
  have I := inv_run 𝒜 S s n p hp
  refine ⟨I.live, fun k => ?_, fun ct h => ⟨(I.opened ct (I.cnt ct h)).1, (I.opened ct (I.cnt ct h)).2.2⟩,
    fun hop i ct ha => ?_⟩
  · have := I.TmS_le S k
    have := held_le S (I.led k) (I.held S k)
    have := I.flat k
    unfold Led.B0; linarith
  · obtain ⟨h1, h2⟩ := op_one 𝒜 ha hop
    refine ⟨fun hc => I.not_opened h1 (I.cnt ct hc), fun hs k => ?_, fun hs c hf k => ?_⟩
    · have := I.TmS_le S k
      have := I.flat k
      have r := I.room S h1 h2 k
      rw [if_pos hs] at r
      unfold Led.B0; linarith
    · have := I.TmS_le S k
      have := hf k
      have r := I.room S h1 h2 k
      rw [if_neg hs] at r
      unfold Led.B0; linarith

end Whiteout.General.Clock
