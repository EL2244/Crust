import MoulinCores.Proof.Wire.Locks.RareBase

/-! # Each call of `Hash` and each message adds at most `ε` -/
noncomputable section
namespace MoulinCores.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {S : St R} {K : Cells R}

variable (C) in
/-- What holds along a run of the last board. -/
structure Kept (S : St R) : Prop where
  drawn : ∀ l, weightsIn S.T l ≠ none → S.B.fixed l.1 ≠ none
  lie : ∀ l w, S.shown l = some w → w.lie → Fooled (weightsIn S.T) S.B.fixed
  opened : ∀ l w, S.shown l = some w → ¬ w.lie → Opened S.B.set l w
  done : ∀ l, S.shown l ≠ none → ∃ J, S.B.jobs (.release l.1 l.2) = some J ∧ crowd C J ⊆ S.B.who (.release l.1 l.2)
variable (ε) in
/-- The potential. -/
def pot (S : St R) : ℝ≥0∞ := ind (Fooled (weightsIn S.T) S.B.fixed) + (S.log.map (share ε S.shown)).sum
theorem risk_le (F : Fine (R := R) C C' ε) (h : Kept C S) : risk C' (S, fun _ => none) ≤ pot ε S := by
  by_cases c : ∃ l w, S.shown l = some w ∧ w.lie
  · obtain ⟨l, w, e, lie⟩ := c
    exact (PMF.coe_le_one _ _).trans ((ind_pos (h.lie l w e lie)).symm.le.trans le_self_add)
  · exact (anyOf_le F S (fun l w e lie => c ⟨l, w, e, lie⟩) _).trans le_add_self

/-! ## A message of Release -/
variable (C C' S) in
def lastMsg (j : p.Party) (a : Name) (v : View) (J : Job R) (sχ : R.Secrets × R.Weights) (σ : Four R) (u : Last R) : Last R :=
  put (J.total C C' (merge (apart (R := R) C' J.setting.crew) sχ.1 σ 0, sχ.2) (.release a v) - theirs C C' J sχ a v -
    ∑ i ∈ (crowd C J).erase j, S.B.sent (.release a v) i) (hid u)
variable (C C' S) in
def lastBoard (j : p.Party) (a : Name) (v : View) (J : Job R) (sχ : R.Secrets × R.Weights) (σ : Four R) (m : Last R) : Board R :=
  let B := noted S.B j (.release a v) J m
  if J.True v then { B with
    toNotes := B.toNotes.unlock C C' J.setting (merge (apart (R := R) C' J.setting.crew) sχ.1 σ 0, sχ.2) a v (J.verdict C v) } else B
variable (C') in
def lastShown (J : Job R) (χ : R.Weights) (v : View) (σ : Four R) : Shown R :=
  ⟨lone C' J, σ, wiresOf J χ v, ¬ J.True v ∧ wiresOf J χ v .top = 0 ∧ wiresOf J χ v .low = 0 ∧ wiresOf J χ v .mask = 0⟩
theorem last_release {j a v J} (h : S.B.Allows C (.send j (.release a v) J)) :
    host C C' [] .last (.send j (.release a v) J) (S, K) = (secP (.release a v) S.T).bind fun r => (unif (Last R)).bind fun u =>
      if (crowd C J).erase j ⊆ S.B.who (.release a v) then (unif (Four R)).bind fun σ =>
        (covP C' J r.1.1 j a v (lastMsg C C' S j a v J r.1 σ u) r.2).map fun o => (o.1, { S with
          B := lastBoard C C' S j a v J r.1 σ (lastMsg C C' S j a v J r.1 σ u), T := o.2
          shown := update S.shown (a, v) (some (lastShown C' J r.1.2 v σ)) }, K)
      else (covP C' J r.1.1 j a v u r.2).map fun o => (o.1, { S with B := noted S.B j (.release a v) J u, T := o.2 }, K) := by
  refine ext_mean fun φ => ?_
  simp only [host, under, mid, List.foldr, core_release h, release, mean_map, mean_lawWith_sample_seq, mean_bind]
  refine congrArg _ (funext fun r => congrArg _ (funext fun u => ?_))
  by_cases c : (crowd C J).erase j ⊆ S.B.who (.release a v)
  · simp only [if_pos c, secretsAt, map_eq_pure_bind, bind_assoc, pure_bind, mean_lawWith_sample_seq, mean_bind, mean_map, reduceCtorEq,
      false_and, if_false, mean_lawWith_pure]
    rfl
  · simp only [if_neg c, mean_lawWith_sample_seq, mean_map, mean_lawWith_pure]

theorem lastBoard_fixed (j a v J sχ σ m) : (lastBoard C C' S j a v J sχ σ m).fixed = S.B.fixed := by unfold lastBoard; split_ifs <;> rfl
theorem lastBoard_jobs (j a v J sχ σ m) : (lastBoard C C' S j a v J sχ σ m).jobs = (noted S.B j (.release a v) J m).jobs := by
  unfold lastBoard; split_ifs <;> rfl
theorem lastBoard_who (j a v J sχ σ m) : (lastBoard C C' S j a v J sχ σ m).who = (noted S.B j (.release a v) J m).who := by
  unfold lastBoard; split_ifs <;> rfl
theorem lastBoard_keeps (j a v J sχ σ m) {y : Hash R} (h : S.B.set y ≠ none) : (lastBoard C C' S j a v J sχ σ m).set y ≠ none := by
  unfold lastBoard; split_ifs
  · exact unlock_keeps _ _ _ _ _ _ h
  · exact h
theorem lastBoard_opened (F : Fine (R := R) C C' ε) (j a v J sχ σ m) (h : ¬ (lastShown C' J sχ.2 v σ).lie) :
    Opened (lastBoard C C' S j a v J sχ σ m).set (a, v) (lastShown C' J sχ.2 v σ) := by
  have e := keys_merge F J.setting.crew sχ.1 σ 0 J.setting.marks
  refine ⟨fun c => ?_, fun c => ?_⟩
  · dsimp only [lastShown] at h c
    have t : J.True v := Classical.byContradiction fun t => h ⟨t, c⟩
    have := unlock_wrap (C := C) (C' := C') (noted S.B j (.release a v) J m).toNotes J.setting
      (merge (apart (R := R) C' J.setting.crew) sχ.1 σ 0, sχ.2) a v (J.verdict C v)
    rw [e] at this
    rw [lastBoard, if_pos t]; exact this
  · dsimp only [lastShown] at h c
    have t : J.True v := Classical.byContradiction fun t => h ⟨t, c .top, c .low, c .mask⟩
    have hz : (J.verdict C v).isSome := by
      have := c .pass
      rw [wire_pass (C := C)] at this
      by_contra n
      rw [if_neg n] at this; exact F.rings.one _ this
    have := unlock_lock (C := C) (C' := C') (noted S.B j (.release a v) J m).toNotes J.setting
      (merge (apart (R := R) C' J.setting.crew) sχ.1 σ 0, sχ.2) a v (J.verdict C v) hz
    rw [e] at this
    rw [lastBoard, if_pos t]; exact this

/-- No message follows a complete Release. -/
theorem Kept.unshown (k : Kept C S) {j a v J} (h : S.B.Allows C (.send j (.release a v) J)) : S.shown (a, v) = none := by
  by_contra e
  obtain ⟨J', e₁, e₂⟩ := k.done _ e
  rcases h.2.2.2.2 with e₃ | e₃ <;> rw [e₃] at e₁
  · cases e₁
  · cases e₁; exact h.2.1 (e₂ h.1)
theorem Kept.done_noted (k : Kept C S) {j l J} (hl : ∀ a v, l = .release a v → S.shown (a, v) = none) (m) (l' : Lab)
    (e : S.shown l' ≠ none) : ∃ J', (noted S.B j l J m).jobs (.release l'.1 l'.2) = some J' ∧
      crowd C J' ⊆ (noted S.B j l J m).who (.release l'.1 l'.2) := by
  have ne : Label.release l'.1 l'.2 ≠ l := fun c => e (hl _ _ c.symm)
  obtain ⟨J', e₁, e₂⟩ := k.done l' e
  exact ⟨J', by simpa only [noted, update_of_ne ne] using e₁, by simpa only [noted, update_of_ne ne] using e₂⟩
theorem drawn_update {W : Lab → Option R.Weights} {fx : Name → Option Fixed} (k : ∀ l, W l ≠ none → fx l.1 ≠ none) {a v χ}
    (h : fx a ≠ none) (l : Lab) (e : update W (a, v) (some χ) l ≠ none) : fx l.1 ≠ none := by
  by_cases c : l = (a, v)
  · subst c; exact h
  · rw [update_of_ne c] at e; exact k l e

theorem kept_step (F : Fine (R := R) C C' ε) (x : Post R) (k : Kept C S) :
    ∀ r ∈ (host C C' [] .last x (S, K)).support, Kept C r.2.1 ∧ r.2.2 = K := by
  intro r hr
  by_cases h : S.B.Allows C x
  swap
  · rw [mid_refuse h, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨k, rfl⟩
  cases x with
  | fix a y =>
    rw [mid_fix h, PMF.mem_support_pure_iff] at hr; subst hr
    have ne (l : Lab) (e : weightsIn S.T l ≠ none) : l.1 ≠ a := fun c => k.drawn l e (c ▸ h)
    refine ⟨⟨fun l e => ?_, fun l w e lie => ?_, k.opened, k.done⟩, rfl⟩
    · show update S.B.fixed a (some y) l.1 ≠ none
      rw [update_of_ne (ne l e)]; exact k.drawn l e
    · obtain ⟨l', χ, x, e₁, e₂, e₃⟩ := k.lie l w e lie
      exact ⟨l', χ, x, e₁, (update_of_ne (ne l' (by rw [e₁]; exact nofun)) _ _).trans e₂, e₃⟩
  | hash z =>
    rcases e : S.B.set z with _ | y
    · rw [mid_hash h e, PMF.mem_support_map_iff] at hr
      obtain ⟨o, ho, rfl⟩ := hr
      cases z with
      | weights a v =>
        have := ro_weights ho
        exact ⟨⟨fun l => by rw [this.1]; exact drawn_update k.drawn h l,
          fun l w e lie => by rw [this.1]; exact keeps_update this.2 (k.lie l w e lie), k.opened, k.done⟩, rfl⟩
      | _ =>
        have := ro_other (fun _ _ e => by cases e) ho
        exact ⟨⟨fun l => by rw [this]; exact k.drawn l, fun l => by rw [this]; exact k.lie l, k.opened, k.done⟩, rfl⟩
    · rw [mid_set h e, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨k, rfl⟩
  | send j l J =>
    by_cases hl : ∀ a v, l ≠ .release a v
    · rw [mid_plain hl h, PMF.mem_support_map_iff] at hr
      obtain ⟨m, -, rfl⟩ := hr
      exact ⟨⟨k.drawn, k.lie, k.opened, k.done_noted (fun a v e => absurd e (hl a v)) m⟩, rfl⟩
    push Not at hl
    obtain ⟨a, v, rfl⟩ := hl
    have un := k.unshown h
    have fx : S.B.fixed a = some J.fixed := h.2.2.1
    have only (a' v') (e : Label.release a v = .release a' v') : S.shown (a', v') = none := by cases e; exact un
    rw [last_release h] at hr
    obtain ⟨s, hs, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have w := secP_weights hs
    by_cases c : (crowd C J).erase j ⊆ S.B.who (.release a v)
    · rw [if_pos c] at hr
      obtain ⟨σ, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have e := (covP_weights ho).trans w.1
      refine ⟨⟨fun l => ?_, fun l y hy lie => ?_, fun l y hy lie => ?_, fun l hy => ?_⟩, rfl⟩ <;> dsimp only at *
      · rw [e, lastBoard_fixed]; exact drawn_update k.drawn (by rw [fx]; exact nofun) l
      · rw [e, lastBoard_fixed]
        by_cases el : l = (a, v)
        · subst el; rw [update_self] at hy; cases hy
          exact ⟨(a, v), s.1.2, J.fixed, update_self .., fx, hides_of_lie F lie.1 lie.2.1 lie.2.2.1 lie.2.2.2⟩
        · rw [update_of_ne el] at hy; exact keeps_update w.2 (k.lie l y hy lie)
      · by_cases el : l = (a, v)
        · subst el; rw [update_self] at hy; cases hy; exact lastBoard_opened F _ _ _ _ _ _ _ lie
        · rw [update_of_ne el] at hy
          have o := k.opened l y hy lie
          exact ⟨fun c => lastBoard_keeps _ _ _ _ _ _ _ (o.1 c), fun c => lastBoard_keeps _ _ _ _ _ _ _ (o.2 c)⟩
      · rw [lastBoard_jobs, lastBoard_who]
        by_cases el : l = (a, v)
        · subst el
          exact ⟨J, by simp only [noted, update_self], by simpa only [noted, update_self, subset_insert_iff] using c⟩
        · rw [update_of_ne el] at hy; exact k.done_noted only _ l hy
    · rw [if_neg c] at hr
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have e := (covP_weights ho).trans w.1
      refine ⟨⟨fun l => ?_, fun l y hy lie => ?_, k.opened, k.done_noted only u⟩, rfl⟩ <;> dsimp only at *
      · rw [e]; exact drawn_update k.drawn (by rw [fx]; exact nofun) l
      · rw [e]; exact keeps_update w.2 (k.lie l y hy lie)

theorem pot_step (F : Fine (R := R) C C' ε) (x : Post R) (k : Kept C S) :
    mean (host C C' [] .last x (S, K)) (fun r => pot ε r.2.1) ≤ pot ε S + (counted x).toNat * .ofReal ε := by
  by_cases h : S.B.Allows C x
  swap
  · rw [mid_refuse h, mean_pure]; exact le_self_add
  cases x with
  | fix a y =>
    rw [mid_fix h, mean_pure]
    refine le_trans (add_le_add_left (ind_mono ?_) _) le_self_add
    rintro ⟨l, χ, x, e₁, e₂, e₃⟩
    have ne : l.1 ≠ a := fun c => k.drawn l (by rw [e₁]; exact nofun) (c ▸ h)
    exact ⟨l, χ, x, e₁, (update_of_ne ne _ _).symm.trans e₂, e₃⟩
  | hash z =>
    rw [show ((counted (R := R) (.hash z)).toNat : ℝ≥0∞) = 1 by simp [counted], one_mul]
    rcases e : S.B.set z with _ | y
    · have hz := share_new F (k.opened _) e
      rw [mid_hash h e, mean_map]
      simp only [pot, List.map_cons, List.sum_cons, mean_add_const]
      cases z with
      | weights a v =>
        rw [nonpos_iff_eq_zero.1 hz, zero_add, add_right_comm]
        exact add_le_add_left (fooled_ro F a v S.T _) _
      | _ =>
        rw [mean_congr _ fun r hr => by rw [ro_other (fun _ _ e => by cases e) hr], mean_const, add_assoc, add_comm (List.sum _)]
        exact add_le_add_right (add_le_add_left (hz.trans (cap_le _)) _) _
    · rw [mid_set h e, mean_pure]; exact le_self_add
  | send j l J =>
    rw [show ((counted (R := R) (.send j l J)).toNat : ℝ≥0∞) = 1 by simp [counted], one_mul]
    by_cases hl : ∀ a v, l ≠ .release a v
    · rw [mid_plain hl h, mean_map]
      exact mean_le _ fun m _ => le_trans (le_rfl) le_self_add
    push Not at hl
    obtain ⟨a, v, rfl⟩ := hl
    have un := k.unshown h
    rw [last_release h, mean_bind, pot, add_right_comm]
    refine le_trans (mean_mono _ fun s _ => ?_) ((mean_add_const _ _ _).le.trans (add_le_add_left (fooled_secP F a v S.T S.B.fixed) _))
    rw [mean_bind]
    refine mean_le _ fun u _ => ?_
    by_cases c : (crowd C J).erase j ⊆ S.B.who (.release a v)
    · rw [if_pos c, mean_bind]
      refine le_trans (mean_mono (g' := fun σ => ind (Fooled (weightsIn s.2) S.B.fixed) +
        (S.log.map fun z => share ε (update S.shown (a, v) (some (lastShown C' J s.1.2 v σ))) z).sum) _ fun σ _ => ?_) ?_
      · rw [mean_map]
        refine mean_le _ fun o ho => ?_
        simp only [pot, covP_weights ho, lastBoard_fixed, le_refl]
      · rw [mean_add, mean_const, mean_list_sum]
        exact add_le_add_right (List.sum_le_sum fun z _ => share_drawn F un _ _ _ z) _
    · rw [if_neg c, mean_map]
      refine mean_le _ fun o ho => ?_
      simp only [pot, covP_weights ho]; exact le_rfl

theorem rare (F : Fine (R := R) C C' ε) : Rare (R := R) C C' ε := fun D n hD => by
  have k₀ : Kept C ({} : St R) := ⟨fun _ e => absurd rfl e, fun _ _ e => (nomatch e), fun _ _ e => (nomatch e), fun _ e => absurd rfl e⟩
  have inv := lawWith_inv (h := host C C' [] .last) (Inv := fun s => Kept C s.1 ∧ s.2 = fun _ => none)
    (fun x s hs r hr => (kept_step F x hs.1 r hr).imp_right (·.trans hs.2)) D (s := ({}, fun _ => none)) ⟨k₀, rfl⟩
  have := mean_lawWith_le_calls (h := host C C' [] .last) (o := counted) (c := fun _ => false) (Ψ := fun s => pot ε s.1) (δ := .ofReal ε)
    (Inv := fun _ s => Kept C s.1) (fun x s _ _ hs r hr => (kept_step F x hs r hr).1) (fun x s _ _ hs => pot_step F x hs) hD
    (Prog.Calls.none D 0).law (s := ({}, fun _ => none)) k₀
  have z : pot ε ({} : St R) = 0 := by
    rw [pot, ind_neg fun ⟨_, _, _, e, _⟩ => nomatch e]; simp
  rw [z, zero_add] at this
  refine le_trans (mean_mono _ fun r hr => ?_) this
  obtain ⟨k, e⟩ := inv r hr
  exact (congrArg (fun K => risk C' (r.2.1, K)) e).le.trans (risk_le F k)

end MoulinCores.Wire.Locks
