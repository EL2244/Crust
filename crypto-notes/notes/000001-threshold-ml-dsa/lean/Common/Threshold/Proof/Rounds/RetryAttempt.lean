import Common.Threshold.Proof.Rounds.RetryMeans
/-! # One attempt of the coordinator that tries again is one session of the inner coordinator -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {M : Model S} {B : Cheaters S}

/-- Some frame holds this request to this card. -/
def Has (fs : List (Frame S)) (c : τ.Card) (x : Input S) : Prop := ∃ f ∈ fs, f.card = c ∧ f.input = x
/-- Some frame is for this card. -/
def Live (fs : List (Frame S)) (c : τ.Card) : Prop := ∃ f ∈ fs, f.card = c
/-- The first task asks no more than the second. -/
def Sub (t' t : Task τ) : Prop := t'.parties ⊆ t.parties ∧ ∀ y, t'.Covers y → t.Covers y
theorem fits_mono {s t t' past past' c x} (a : Sub t' t) (b : ∀ c x, Has past c x → Has past' c x) (h : K.Fits s t' past' c x) :
    K.Fits s t past c x := ⟨a.1 h.1, h.2.1, fun y e => ⟨a.2 y (h.2.2 y e).1, fun f hf e₁ e₂ => by
      obtain ⟨f', hf', q₁, q₂⟩ := b _ _ ⟨f, hf, e₁, rfl⟩
      rw [← q₂]; exact (h.2.2 y e).2 f' hf' q₁ (by rw [q₂, e₂])⟩⟩
theorem Has.left {a b : List (Frame S)} {c x} (h : Has a c x) : Has (a ++ b) c x := h.imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩
theorem Has.right {a b : List (Frame S)} {c x} (h : Has b c x) : Has (a ++ b) c x := h.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩
theorem has_append {a b : List (Frame S)} {c x} : Has (a ++ b) c x ↔ Has a c x ∨ Has b c x :=
  ⟨fun ⟨f, h, e⟩ => (List.mem_append.1 h).imp (⟨f, ·, e⟩) (⟨f, ·, e⟩), fun h => h.elim .left .right⟩
theorem live_append {a b : List (Frame S)} {c} : Live (a ++ b) c ↔ Live a c ∨ Live b c :=
  ⟨fun ⟨f, h, e⟩ => (List.mem_append.1 h).imp (⟨f, ·, e⟩) (⟨f, ·, e⟩),
    fun h => h.elim (fun ⟨f, h, e⟩ => ⟨f, List.mem_append_left _ h, e⟩) fun ⟨f, h, e⟩ => ⟨f, List.mem_append_right _ h, e⟩⟩

variable (B) (t t' : Task τ) (lR lK : List (Record S)) (past : List (Frame S)) (rs₀ : List (List (Frame S))) (k : ℕ) (pub : τ.Pub)
/-- How the outer session, the notes of the attempt and the inner session stand to each other. -/
structure Rel (mine : List (Frame S)) (b : B.σ) (zR : Place S) (z : Outer B) (zK : Place S) : Prop where
  game : zK.2.2 = zR.2.2
  state : ∃ rs, z = ⟨b, zR.2.2.log.pub, k, zR.1, lR, some (t, rs)⟩ ∧ rs.flatten = zR.2.1.flatten ∧ (t.isSign → rs = zR.2.1)
  mail : Below (Live mine) zR.1 zK.1
  liveK : ∀ c, Live mine c ↔ Live zK.2.1.flatten c
  liveR : ∀ c, Live mine c → Live zR.2.1.flatten c
  hasK : ∀ c x, Has (mine ++ past) c x ↔ Has (zK.2.1.flatten ++ lK.flatMap (·.frames)) c x
  hasR : ∀ c x, Has (zR.2.1.flatten ++ lR.flatMap (·.frames)) c x → Has (mine ++ past) c x
  hasM : ∀ c x, zR.1 c = some x → Has (mine ++ past) c x.1
  sub : ∀ f ∈ zK.2.1.flatten, f ∈ zR.2.1.flatten
  grow : ∀ f ∈ rs₀.flatten, f ∈ zR.2.1.flatten
  same : t' = t → rs₀ = [] → zK.2.1 = zR.2.1
  pub_eq : zR.2.2.log.pub = pub
variable {B t t' lR lK past rs₀ k pub}

theorem Rel.round (sub : Sub t' t) {mine b uR rsR z uK rsK c} (h : Rel B t t' lR lK past rs₀ k pub mine b (uR, rsR, c) z (uK, rsK, c))
    (ask : τ.Card → Option (Input S)) :
    let a (d : τ.Card) := (ask d).filter fun x => decide (K.Fits B.name t' (mine ++ past) d x)
    let mine' : List (Frame S) := t'.parties.toList.filterMap (fun d => (a d).map fun x => ⟨d, x, none, none⟩) ++ mine
    sent K B.name t' lK ask rsK = a ∧ sent K B.name t lR a rsR = a ∧
    Below (Live mine') (opened K B.name t lR a rsR uR) (opened K B.name t' lK ask rsK uK) ∧
    ∀ rs, rs.flatten = rsR.flatten → (t.isSign → rs = rsR) → ∀ said b' v v' c', Plays g K B.name M (opened K B.name t lR a rsR uR, c) (v, c') → Below (Live mine') v v' →
      let o := heard K B.name t lR a rsR v said
      heard K B.name t' lK ask rsK v' o = (fun d => if mine'.any (·.card = d) then o d else none) ∧
      Rel B t t' lR lK past rs₀ k pub mine' b' (after K B.name t lR a rsR v said c')
        ⟨b', c.log.pub, k, closed K B.name t lR a rsR v said, lR, some (t, framesOf K B.name t lR a rsR v said :: rs)⟩
        (after K B.name t' lK ask rsK v' o c') := by
  intro a mine'
  have fa : ∀ {d x}, a d = some x → K.Fits B.name t' (mine ++ past) d x := fun e => by
    simpa using (Option.filter_eq_some_iff.1 e).2
  have e₁ : sent K B.name t' lK ask rsK = a := funext fun d => congrArg (Option.filter · (ask d)) (funext fun x => by
    rw [decide_eq_decide]
    exact ⟨fits_mono ⟨subset_rfl, fun _ => id⟩ fun c x => (h.hasK c x).1, fits_mono ⟨subset_rfl, fun _ => id⟩ fun c x => (h.hasK c x).2⟩)
  have e₂ : sent K B.name t lR a rsR = a := funext fun d => by
    cases q : a d with
    | none => simp [sent, q]
    | some x => exact sent_some.2 ⟨q, fits_mono sub h.hasR (fa q)⟩
  have live : ∀ d, Live mine' d ↔ (a d).isSome ∨ Live mine d := fun d => live_append.trans (or_congr_left
    ⟨fun ⟨f, hf, e⟩ => by
      simp only [List.mem_filterMap, Option.map_eq_some_iff] at hf
      obtain ⟨d', -, x, hx, rfl⟩ := hf
      subst e; simp [hx],
    fun e => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 e
      exact ⟨⟨d, x, none, none⟩, List.mem_filterMap.2 ⟨d, mem_toList.2 (fa hx).1, by simp [hx]⟩, rfl⟩⟩)
  have has : ∀ d x, Has (mine' ++ past) d x ↔ a d = some x ∨ Has (mine ++ past) d x := fun d x => by
    rw [List.append_assoc, has_append]
    refine or_congr_left ⟨fun ⟨f, hf, e, e'⟩ => ?_, fun hx => ⟨⟨d, x, none, none⟩,
      List.mem_filterMap.2 ⟨d, mem_toList.2 (fa hx).1, by simp [hx]⟩, rfl, rfl⟩⟩
    simp only [List.mem_filterMap, Option.map_eq_some_iff] at hf
    obtain ⟨d', -, x', hx, rfl⟩ := hf
    subst e e'; exact hx
  refine ⟨e₁, e₂, ⟨fun d x e => ?_, fun d e => ?_⟩, fun rs fl ex said b' v v' c' pl bl => ?_⟩
  · unfold opened at e ⊢; rw [e₂] at e; rw [e₁]
    cases q : a d with
    | none => rw [q] at e; exact h.mail.1 d x e
    | some x' => rw [q] at e; exact e
  · unfold opened; rw [e₁, e₂]
    cases q : a d with
    | none => exact h.mail.2 d (((live d).1 e).resolve_left (by simp [q]))
    | some x' => rfl
  intro o
  have dK : ∀ d, due K B.name t' lK ask rsK v' d = if Live mine' d then v d else none := fun d => by
    unfold due; rw [e₁]
    have : ((a d).isSome ∨ ∃ f ∈ rsK.flatten, f.card = d) ↔ Live mine' d := ((live d).trans (or_congr_right (h.liveK d))).symm
    by_cases q : Live mine' d
    · rw [if_pos (this.2 q), if_pos q, bl.2 d q]
    · rw [if_neg (mt this.1 q), if_neg q]
  have dR : ∀ d, Live mine' d → due K B.name t lR a rsR v d = v d := fun d q => by
    unfold due; rw [e₂]; exact if_pos (((live d).1 q).imp_right (h.liveR d))
  have oR : ∀ d, Live mine' d → o d = (v d).bind fun _ => said d := fun d q => by simp only [o, heard, dR d q]
  have hK : ∀ d, heard K B.name t' lK ask rsK v' o d = if Live mine' d then o d else none := fun d => by
    unfold heard; rw [dK]
    split_ifs with q
    · rw [oR d q]; cases v d <;> rfl
    · rfl
  have mailHas : ∀ d x, v d = some x → Has (mine' ++ past) d x.1 := fun d x e => by
    have : ∃ x', opened K B.name t lR a rsR uR d = some x' ∧ x'.1 = x.1 := by
      rcases pl.mail d with r | ⟨x', y, r, r'⟩
      · exact ⟨x, r.symm.trans e, rfl⟩
      · exact ⟨_, r, by have := r'.symm.trans e; cases this; rfl⟩
    obtain ⟨x', p, q⟩ := this
    unfold opened at p; rw [e₂] at p; rw [has, ← q]
    cases r : a d with
    | none => rw [r] at p; exact .inr (h.hasM d x' p)
    | some y => rw [r] at p; cases p; exact .inl rfl
  have newK : ∀ f ∈ framesOf K B.name t' lK ask rsK v' o, Live mine' f.card ∧ f ∈ framesOf K B.name t lR a rsR v said := by
    intro f hf
    obtain ⟨p, q, r⟩ := mem_framesOf.1 hf
    rw [dK] at q
    split_ifs at q with lv
    exact ⟨lv, mem_framesOf.2 ⟨sub.1 p, (dR _ lv).trans q, by rw [r, oR _ lv, q]; rfl⟩⟩
  have made : ∀ d x, a d = some x → ∃ f ∈ framesOf K B.name t' lK ask rsK v' o, f.card = d ∧ f.input = x := by
    intro d x e
    obtain ⟨y, p, -⟩ := frame_of_sent (said := said) ((congrFun e₂ d).trans e) pl
    exact ⟨⟨d, x, y, o d⟩, mem_framesOf.2 ⟨(fa e).1, by rw [dK, if_pos ((live d).2 (.inl (by simp [e]))), p], rfl⟩, rfl, rfl⟩
  refine ⟨funext fun d => by rw [hK]; congr 1; simp [Live], rfl,
    ⟨_, by simp only [after]; rw [show c'.log.pub = c.log.pub from pl.pub], by simp only [after, List.flatten_cons, fl],
      fun q => by rw [ex q]; rfl⟩,
    ⟨fun d x e => ?_, fun d q => ?_⟩, fun d => ?_, fun d q => ?_, fun d x => ?_, fun d x e => ?_,
    fun d x e => mailHas d x (closed_sub e), fun f hf => ?_, fun f hf => ?_, fun p q => ?_, pl.pub.trans h.pub_eq⟩
  · simp only [after, closed, hK] at e ⊢
    split_ifs at e with q
    have : ¬ (if Live mine' d then o d else none).isSome := by split_ifs; exacts [q, by simp]
    rw [if_neg this]; exact bl.1 d x e
  · simp only [after, closed, hK, if_pos q, bl.2 d q]; rfl
  · simp only [after, List.flatten_cons]
    rw [live, live_append, h.liveK]
    refine ⟨fun q => q.imp_left fun q => ?_, fun q => q.elim (fun ⟨f, hf, e⟩ => ?_) .inr⟩
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 q
      exact (made d x hx).imp fun _ p => ⟨p.1, p.2.1⟩
    · exact ((live d).1 (e ▸ (newK f hf).1)).imp_right (h.liveK d).1
  · simp only [after, List.flatten_cons]
    rw [live_append]
    refine ((live d).1 q).imp (fun q => ?_) (h.liveR d)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨f, hf, e, -⟩ := made d x hx
    exact ⟨f, (newK f hf).2, e⟩
  · simp only [after, List.flatten_cons, List.append_assoc]
    rw [has_append (a := framesOf ..), ← h.hasK]
    refine ⟨fun q => ((has d x).1 q).imp_left (made d x), fun q => ?_⟩
    refine q.elim (fun ⟨f, hf, e, e'⟩ => ?_) fun q => (has d x).2 (.inr q)
    rw [← e, ← e']; exact mailHas _ (f.input, f.step) (due_sub (mem_framesOf.1 (newK f hf).2).2.1)
  · simp only [after, List.flatten_cons, List.append_assoc] at e
    refine (has_append.1 e).elim (fun ⟨f, hf, e, e'⟩ => ?_) fun q => (has d x).2 (.inr (h.hasR d x q))
    rw [← e, ← e']; exact mailHas _ (f.input, f.step) (due_sub (mem_framesOf.1 hf).2.1)
  · simp only [after, List.flatten_cons, List.mem_append] at hf ⊢
    exact hf.imp (fun hf => (newK f hf).2) (h.sub f)
  · simp only [after, List.flatten_cons, List.mem_append]; exact .inr (h.grow f hf)
  · have e : rsK = rsR := h.same p q
    subst p e
    simp only [after, List.cons.injEq, and_true, framesOf]
    refine List.filterMap_congr fun d _ => ?_
    rw [dK]
    split_ifs with lv
    · rw [dR d lv, oR d lv]; cases v d <;> rfl
    · have : due K B.name t' lR a rsK v d = none := by
        unfold due; rw [e₂]; exact if_neg fun q => lv ((live d).2 (q.imp_right (h.liveK d).2))
      rw [this]; rfl

theorem host_flat {t l pub ask b u} {rs rs' : List (List (Frame S))} (e : rs'.flatten = rs.flatten) :
    K.host B pub t l (.round ask) (b, u, rs') =
    (fun y => (heard K B.name t l ask rs y.2 y.1.1, y.1.2, closed K B.name t l ask rs y.2 y.1.1,
      framesOf K B.name t l ask rs y.2 y.1.1 :: rs')) <$> (B.answer (sent K B.name t l ask rs) b).serve
        (K.guard B.name pub (rs.flatten ++ l.flatMap (·.frames))) (opened K B.name t l ask rs u) := by
  rw [host_round_eq]
  unfold framesOf closed heard due opened sent
  rw [e]
/-- An attempt inside the outer session runs as a session of the inner coordinator. -/
theorem attempt_le (need : Need τ) (R n : ℕ) (sub : Sub t' t) (p : Prog (Act S) Act.Reply α)
    (quiet : t.isSign → p.Calls (· matches .net _) 0) {mine b zR z zK}
    (h : Rel B t t' lR lK past rs₀ k pub mine b zR z zK) {φ φ'}
    (i : ∀ a mine b zR z zK, Rel B t t' lR lK past rs₀ k pub mine b zR z zK → φ (a, mine) b zR ≤ φ' a z zK) :
    expect g K M B t lR (p.serve (K.within B.name t' past) mine) b zR φ ≤ expect g K M (K.inner B need R n) t' lK p z zK φ' := by
  induction p generalizing mine b zR z zK with
  | ret a => exact (expect_ret ..).le.trans ((i _ _ _ _ _ _ h).trans (expect_ret (B := K.inner B need R n) ..).ge)
  | draw q f ih => exact (expect_draw ..).le.trans ((mean_mono _ fun a _ => ih a (fun q => quiet q a) h).trans (expect_draw (B := K.inner B need R n) ..).ge)
  | ask x f ih =>
    obtain ⟨uR, rsR, c⟩ := zR
    obtain ⟨uK, rsK, c'⟩ := zK
    obtain rfl : c' = c := h.game
    refine (expect_bind (K.within B.name t' past x mine) (fun r => (f r.1).serve (K.within B.name t' past) r.2) ..).le.trans
      (le_trans ?_ (expect_bind (B := K.inner B need R n) (call x) f ..).ge)
    replace ih := fun a => @ih a fun q => by simpa using (quiet q).2 a
    cases x with
    | oracle x =>
      refine (expect_bind (call (Act.oracle x)) (fun r => pure (r, mine)) ..).le.trans ?_
      rw [expect_oracle, expect_oracle]
      exact (expect_ret ..).le.trans (ih _ h)
    | net x =>
      refine (expect_bind (call (Act.net x)) (fun r => pure (r, mine)) ..).le.trans ?_
      rw [expect_net, expect_net]
      split_ifs
      · exact mean_mono _ fun r _ => (expect_ret ..).le.trans (ih _ { h with
          game := rfl, pub_eq := h.pub_eq, same := fun a b => congrArg (List.cons []) (h.same a b)
          state := h.state.imp fun _ e => ⟨e.1, e.2.1, fun q => absurd (quiet q).1 (by simp)⟩ })
      · exact (expect_ret ..).le.trans (ih _ h)
    | round ask =>
      obtain ⟨e₁, e₂, bl, next⟩ := h.round (g := g) (K := K) (M := M) sub ask
      refine (expect_bind (call (Act.round _)) (fun o => pure _) ..).le.trans ?_
      obtain ⟨rs, st, fl, ex⟩ := h.state
      rw [expect_round, expect_round, st]
      dsimp only [Coordinator.inner]
      rw [e₁, host_flat fl, mean_guarded_map, mean_guarded_map]
      refine mean_nested (fun f hf => (h.hasK _ _).1 (h.hasR _ _ ⟨f, hf, rfl, rfl⟩)) _ _ _ _ bl fun y v v' c'' pl bl' => ?_
      obtain ⟨e, rel⟩ := next rs fl ex y.1 y.2 v v' c'' pl bl'
      dsimp only at e rel ⊢
      rw [e]
      exact (expect_ret ..).le.trans (ih _ rel)
end Common.Threshold.Rounds
