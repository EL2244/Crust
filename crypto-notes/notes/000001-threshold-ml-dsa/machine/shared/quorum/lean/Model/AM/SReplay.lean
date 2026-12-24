import Model.AM.SChain
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
namespace E2E.AD
open Lean.Grind MM Fields Classical Skel E2E.AD.UB
open E2E.PE (Inv Le mem_hon step_le NoPass IsPass PMach)
attribute [local irreducible] Par.step unifT
variable {R₀ R R₁ : Par} {ω ω' v : Om} {t t₀ T : RunSt} {i : Id} {C : Id → Bool} {m : List (RQ × EA)}

def Pass (e : RQ × EA) : Prop := ∃ o cs f, e.2 = .out (.pass o cs f)
theorem split_path (m : List (RQ × EA)) : (∀ e ∈ m, ¬ Pass e) ∨ ∃ m1 e m2, m = m1 ++ e :: m2 ∧ Pass e ∧ ∀ x ∈ m1, ¬ Pass x := by
  induction m with
  | nil => exact .inl nofun
  | cons e m ih =>
    by_cases p : Pass e
    · exact .inr ⟨[], e, m, rfl, p, nofun⟩
    · rcases ih with c | ⟨m1, y, m2, rfl, a, b⟩
      · exact .inl (List.forall_mem_cons.2 ⟨p, c⟩)
      · exact .inr ⟨e :: m1, y, m2, rfl, a, List.forall_mem_cons.2 ⟨p, b⟩⟩
theorem pT_wipe (hs : Sub R.C C) : pT C R (wipe R.C ω) t = pT C R ω t :=
  st_ext (funext fun j => by
    rw [pT_join, pT_join]; split
    · rfl
    · rename_i c
      rw [show frz C R.C (wipe R.C ω) j = frz C R.C ω j from funext fun J => by
        simp only [frz, UB.view_wipe (hs.false (Bool.eq_false_iff.2 c))]]) rfl rfl rfl
theorem finB_append (s : Par × RunSt) (m m') : finB s (m ++ m') = finB (finB s m) m' := by
  fun_induction finB s m <;> simp only [List.cons_append, List.nil_append, finB, *]
theorem runs_facts (h : R.Ok) (k : R.kind ≠ .reshare) (hi : Inv R ω t) (e : runs ((realM R₀).step ω) (R, t) m = some (R₁, t₀)) :
    R₁.Ok ∧ Inv R₁ ω t₀ ∧ (∀ T, R₁ = (finB (R, T) m).1) ∧ (Sub R₁.C C → Le (pT C R ω t) (pT C R₁ ω t₀)) ∧
      ((∀ x ∈ m, ¬ Pass x) → NoPass R t → NoPass R₁ t₀) ∧
      ∀ ω' z, runs ((realM R₀).step ω') (R, t) m = some z → z = (R₁, t₀) := by
  induction m generalizing R t with
  | nil => cases e; exact ⟨h, hi, fun _ => rfl, fun _ => .refl _, fun _ n => n, fun _ _ e => by cases e; rfl⟩
  | cons q m ih =>
    obtain ⟨u, e1, e2⟩ := runs_cons e
    obtain ⟨y | j, b⟩ := q
    · obtain ⟨_, rfl, rfl⟩ := real_act e1
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih h k (hi.step y) e2
      refine ⟨a1, a2, a3, fun s => Le.trans (dropT_le _ _ (step_le hi ω y)) (a4 s), fun c n => a5 (List.forall_mem_cons.1 c).2 ?_,
        fun ω' z e' => ?_⟩
      · have np : ∀ o cs f, (R.step ω t y).1 ≠ .pass o cs f := fun o cs f z => c _ List.mem_cons_self ⟨o, cs, f, congrArg EA.out z⟩
        by_cases p : R.pk
        · exact PP.noPass_step p n np
        · have : PE.Plain R := .of_ok h p
          exact n.step k np
      · obtain ⟨u, d1, d2⟩ := runs_cons e'
        obtain ⟨_, o, rfl⟩ := real_act d1
        rw [hopAdv, ← EA.out.inj o, ← hopAdv] at d2
        exact a6 ω' z d2
    · obtain ⟨f, rfl, rfl⟩ := real_corruption e1
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih f.2 k (hopRel R ω t j f.1 hi).1 e2
      refine ⟨a1, a2, fun _ => a3 _, fun s => ?_, fun c n => a5 (List.forall_mem_cons.1 c).2 fun l => ?_, fun ω' z e' => ?_⟩
      · have s1 : Sub (R.addC j).C C := fun l z => s l (a3 t ▸ (finB_par (R.addC j, t) m).1 l z)
        have := a4 s
        rwa [← pT_wipe s1, pT_expo (fun l z => s1 l (addC_sub R j l z)) (s1 j (addC_self R j))] at this
      · simp only [release, upd]; split
        · exact Nat.succ_pos _
        · exact n l
      · obtain ⟨u, d1, d2⟩ := runs_cons e'
        obtain ⟨_, o, rfl⟩ := real_corruption d1
        rw [← release_eqs (hon_of_inv hi) (EA.opened.inj o)] at d2
        exact a6 ω' z d2
theorem early {X : Explain} {Φ : Type} {nw : NwS Φ} (w) (h : R.Ok) (k : R.kind ≠ .reshare) (hi : Inv R ω t)
    (e : runs ((realM R₀).step ω) (R, t) m = some (R₁, t₀)) (c : ∀ x ∈ m, ¬ Pass x) (a : Agree R₁.C v ω)
    (E : ∀ R t y, R₁ = withC R R₁.C → Sub R.C R₁.C → Inv R ω t → Le (pT R₁.C R ω (R.step ω t y).2) (pT R₁.C R₁ ω t₀) →
      ¬ IsPass (R.step ω t y).1 → R.step v t y = R.step ω t y) :
    runs ((idealM X R₀ nw).step w) (some (R, v, t, none)) m = some (some (R₁, v, t₀, none)) := by
  induction m generalizing R t with
  | nil => cases e; rfl
  | cons q m ih =>
    obtain ⟨u, e1, e2⟩ := runs_cons e
    obtain ⟨y | j, b⟩ := q
    · obtain ⟨_, rfl, rfl⟩ := real_act e1
      obtain ⟨_, _, a3, a4, _⟩ := runs_facts (C := R₁.C) h k (hi.step y) e2
      have np : ¬ IsPass (R.step ω t y).1 := fun ⟨o, cs, f, z⟩ => c _ List.mem_cons_self ⟨o, cs, f, congrArg EA.out z⟩
      have fp := finB_par (R, t) m
      rw [← a3 t] at fp
      have s := E R t y fp.2 fp.1 hi (a4 fun _ z => z) np
      have g := ideal_act (X := X) (nw := nw) (R₀ := R₀) w (act_plain (fx := none) (s ▸ np) _)
      rw [s] at g
      rw [runs_step g]; exact ih h k (hi.step y) e2 (List.forall_mem_cons.1 c).2
    · obtain ⟨f, rfl, rfl⟩ := real_corruption e1
      have hi' := (hopRel R ω t j f.1 hi).1
      have cj : R₁.C j = true := (runs_facts (C := R₁.C) f.2 k hi' e2).2.2.1 t ▸ (finB_par (R.addC j, t) m).1 j (addC_self R j)
      have g := ideal_corruption (X := X) (nw := nw) (R₀ := R₀) w (s := (R, v, t, none)) f
      simp only [corruptionS, slice_agree a cj, release_agree a cj] at g
      rw [runs_step g]; exact ih f.2 k hi' e2 (List.forall_mem_cons.1 c).2
theorem first_good (h : R.Ok) (k : R.kind ≠ .reshare) (hi : Inv R ω t) (n : NoPass R t) {y o cs f} (e : (R.step ω t y).1 = .pass o cs f)
    (b : ¬ BadNow (R, ω, t) y) : Iv ω (cs.take (R.k + 6)) R (R.step ω t y).2 (R.step ω t y).2 := by
  obtain ⟨s, a⟩ := FB.first_passKB h k hi e
  have nr : ∀ j ∈ R.places, top R j = R.C j := fun j hj => top_near (.inl ((List.mem_append.1 hj).elim (h.S_old j) fun z =>
    if p : R.pk then (h.P_ok p).2.2.2 j z else by rw [h.N_nil k p] at z; cases z))
  have a' : top R (Par.actor y) = false := (nr _ (FB.S_places R (mem_hon.1 a).1)).trans (mem_hon.1 a).2
  have sn := seen_proj (R := R) (D := top R) (ω := ω) (sub_top R) fun j hj => ((s.facts h k).2 j hj).1
  have st := step_proj (ω := ω) (t := t) (sub_top R) y a'
  rw [trTo_pass ⟨o, cs, f, e⟩] at st
  have nb : ¬ BadAt (withC R (top R), wipe (top R) ω, pT (top R) R ω t) y := fun z => b ⟨by
    rw [step_wipe ω (hon_of_inv hi)]; exact ⟨o, cs, f, e⟩, ⟨sub_top R, ok_top h⟩, a', by
    rw [proj_eq, UB.wipe_wipe (sub_top R), pT_wipe (sub_top R)]; exact z⟩
  have np : NoPass (withC R (top R)) (pT (top R) R ω t) := fun j => by rw [pT_tr]; split; exact Nat.succ_pos _; exact n j
  refine ⟨h, k, hi.step y, .refl _, s, good_in (R := withC R (top R)) (D := R.C) (ω := wipe (top R) ω)
    (t := pT (top R) R ω (R.step ω t y).2) (ok_top h) h (fun j hj c => (nr j hj).trans c) (fun j hj c =>
      have z := sn j hj ((nr j hj).trans c); ⟨z.1.symm, z.2.1.symm, z.2.2.symm⟩) ?_⟩
  unfold BadAt at nb; unfold GoodKB
  simp only [wc_kind, if_neg k] at nb
  split
  · rename_i p; rw [if_pos p] at nb; rw [PP.k_eq (R := R) p]
    exact byContradiction fun z => nb ⟨o, cs, f, by rw [st]; exact e, np, by rw [st]; exact z⟩
  · rename_i p; rw [if_neg p] at nb
    exact byContradiction fun z => nb ⟨o, cs, f, by rw [st]; exact e, np, by rw [st]; exact z⟩
theorem cOld_addC (hi : R.C i = false) (h : i.val < 128) : (R.addC i).cOld.length = R.cOld.length + 1 :=
  Nat.le_antisymm ((cOld_nodup _).length_le_of_subset (l₂ := i :: R.cOld) fun _ z =>
      (mem_cOld_addC.1 z).elim (List.mem_cons_of_mem _) fun y => y.1 ▸ List.mem_cons_self)
    ((List.nodup_cons.2 ⟨fun z => (by rw [(mem_cOld_iff.1 z).2] at hi; cases hi), cOld_nodup R⟩).length_le_of_subset fun _ z =>
      mem_cOld_addC.2 ((List.mem_cons.1 z).elim (fun y => .inr ⟨y, h⟩) .inl))
theorem ideal_start {X : Explain} {Φ : Type} {nw : NwS Φ} {w h z}
    (e : runs ((idealM X R nw).step w) (some (R, w.1.1, .init, none)) h.reverse = some z) : (idealM X R nw).Agrees w h := by
  rw [agrees_iff]
  cases x : h.reverse with
  | nil => exact ⟨_, rfl⟩
  | cons q m => rw [x] at e; exact ⟨z, e⟩

attribute [local irreducible] Par.outAt secOf FitS kept fixS
theorem hopReplay : StReplayS := fun X sp qt R h k Φ _ _ nw spare reads => by
  have i0 : ∀ ω, Inv R ω .init := fun ω => PE.inv_st R ω []
  refine PMach.dom_of_pr _ _ (pr_pad _ _ (fun l => R.f - (finB (R, .init) l.reverse).1.cOld.length) fun l => ?_)
  by_cases ex : ∃ ω, (realM R).Agrees ω l
  case neg => exact .inl (Dist.E_le_const _ (Dist.E_nonneg _ fun _ => ind_nonneg _) fun ω _ => by
    dsimp only; rw [decide_eq_false fun z => ex ⟨ω, z⟩, ind_false]; exact Dist.E_nonneg _ fun _ => ind_nonneg _)
  obtain ⟨ω0, a0⟩ := ex
  obtain ⟨⟨F, tF⟩, r0⟩ := (agrees_iff _ _ _).1 a0
  obtain ⟨okF, -, eF, -, -, dF⟩ := runs_facts (C := R.C) h k (i0 ω0) r0
  have pF := finB_par (R, .init) l.reverse
  rw [← eF] at pF
  have fF : F.f = R.f := by rw [pF.2]; rfl
  by_cases full : F.cOld.length = R.f
  case neg =>
    have m := mem_hon.1 (PE.i0_mem okF)
    have c := cOld_addC m.2 (okF.S_old _ m.1)
    have := okF.S_cor
    refine .inr ⟨.inr F.i0, fun ω s e => ?_, fun a => ?_⟩
    · have z := at_runs (realM R) ω l.reverse []
      rw [List.reverse_reverse, List.append_nil, e] at z
      rw [dF ω s z.symm]
      have : Corruptible F F.i0 := ⟨m.2, okF.f_pos, okF.f_le, okF.S_sorted, okF.S_old, okF.S_len,
        show _ ≤ F.f by omega, okF.K_ok, okF.N_nil, okF.P_ok, fun z => absurd (show R.kind = _ by rw [pF.2] at z; exact z) k⟩
      simp only [realM, if_pos this]; rfl
    · rw [List.reverse_cons, finB_append]
      cases a <;> simp only [finB, ← eF] <;> omega
  refine .inl ?_
  rw [← pr_fst (β := Φ × (Ix → FP)), ← pr_fst (β := Raw), ← pr_fst (β := Om), ← pr_fst (β := Om) fun w => decide ((idealM X R nw).Agrees w l)]
  rcases split_path l.reverse with c | ⟨m1, ⟨q, b⟩, m2, el, ⟨o, cs, f, rfl⟩, c⟩
  · refine PE.pr_le_of_inj id (fun w a => ?_) fun _ _ _ _ e => e
    obtain ⟨⟨R₁, t₀⟩, r⟩ := (agrees_iff _ _ _).1 a
    exact ideal_start (early _ h k (i0 _) r c ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩ fun _ _ _ _ _ _ _ _ => rfl)
  have parts : ∀ ω, (realM R).Agrees ω l → ∃ R₁ t₀ y z, q = .inl y ∧ runs ((realM R).step ω) (R, .init) m1 = some (R₁, t₀) ∧
      (R₁.step ω t₀ y).1 = .pass o cs f ∧ Iv ω (cs.take (R₁.k + 6)) R₁ (R₁.step ω t₀ y).2 (R₁.step ω t₀ y).2 ∧
      runs ((realM R).step ω) (R₁, (R₁.step ω t₀ y).2) m2 = some z := fun ω a => by
    obtain ⟨z, r⟩ := (agrees_iff _ _ _).1 a
    rw [el, runs_append] at r
    obtain ⟨⟨R₁, t₀⟩, r1, r2⟩ := Option.bind_eq_some_iff.1 r
    obtain ⟨u, e1, e2⟩ := runs_cons r2
    obtain ⟨a1, a2, a3, -, a5, -⟩ := runs_facts (C := R.C) h k (i0 ω) r1
    have k1 : R₁.kind ≠ .reshare := by rw [a3 .init, (finB_par _ _).2]; exact k
    cases q with
    | inr j => cases (real_corruption e1).2.1
    | inl y =>
      obtain ⟨b1, b2, rfl⟩ := real_act e1
      exact ⟨R₁, t₀, y, z, rfl, r1, (EA.out.inj b2).symm, first_good a1 k1 a2 (a5 c fun _ => Nat.succ_pos _) (EA.out.inj b2).symm b1, e2⟩
  obtain ⟨R₁, t₀, y, z0, rfl, r1, p0, I0, r2⟩ := parts ω0 a0
  obtain ⟨-, -, e1, -, -, d1⟩ := runs_facts (C := R.C) h k (i0 ω0) r1
  generalize ht : (R₁.step ω0 t₀ y).2 = t₁ at I0 r2
  generalize hc : cs.take (R₁.k + 6) = c0 at I0
  have eE : (finB (R₁, t₁) m2).1 = F := by
    rw [← (runs_facts (C := R.C) I0.ok I0.k I0.inv (R₁ := z0.1) (t₀ := z0.2) r2).2.2.1, eF .init, el, finB_append,
      (runs_facts (C := R.C) I0.ok I0.k I0.inv (R₁ := z0.1) (t₀ := z0.2) r2).2.2.1 (finB (R, .init) m1).2, e1 .init]; rfl
  have w1 : R₁ = withC R R₁.C := by have := (finB_par (R, .init) m1).2; rwa [← e1] at this
  have IF := I0.fin r2
  generalize hT : (finB (R₁, t₁) m2).2 = TE at IF
  obtain ⟨D, rfl⟩ : ∃ D, F = withC R D := ⟨_, pF.2⟩
  obtain ⟨C, rfl⟩ : ∃ C, R₁ = withC R C := ⟨_, w1⟩
  rw [eE] at IF
  obtain ⟨Ψ, inj, mv⟩ := spare D TE c0 C (by have := (finB_par (withC R C, t₁) m2).1; rwa [eE] at this) IF.ok IF.st
  have key : ∀ w : ((Om × Φ × (Ix → FP)) × Raw) × Om, (realM R).Agrees w.1.1.1 l → GoodKB (withC R D) w.1.1.1 TE c0 ∧ ∃ v s,
      runs ((idealM X R nw).step ((v, (Ψ (w.1.1, w.2)).1.2), w.1.2)) (some (R, v, .init, none)) l.reverse = some (some s) ∧
        s.2.1 = (Ψ (w.1.1, w.2)).1.1 := fun w a => by
    obtain ⟨R', t', y', z, ey, r1, p, I, r2⟩ := parts _ a
    cases ey; cases d1 _ _ r1
    have et : ((withC R C).step w.1.1.1 t₀ y).2 = t₁ := by rw [hopAdv, p, ← p0, ← hopAdv, ht]
    rw [et] at r2; rw [et, hc] at I
    have g := (I.fin r2).gd
    rw [eE, hT] at g
    obtain ⟨m1', m2', m3, m4, m5⟩ := mv (w.1.1, w.2) g
    have sh := hopFix (withC R C) c0 _ _ w.1.2 I.ok m2'
    have hi := (runs_facts (C := R.C) h k (i0 _) r1).2.1
    unfold fixS at sh
    obtain ⟨v, l1, l2, l3, l4⟩ := chain (C := C) sp qt nw m2 I r2 sh (by rw [eE]; exact full) (fun _ z => z) (by rw [eE]; exact m4)
      (by rw [eE, hT]; exact m5) (by rw [eE, hT]; exact ⟨m1', rfl, rfl, fun _ => rfl⟩)
    have ag : Agree C v w.1.1.1 := agree_trans (fun _ z => z) ⟨fun x z => ⟨(l3.1 x z).1.symm, (l3.1 x z).2.symm⟩, fun x z => (l3.2 x z).symm⟩ m3
    obtain ⟨s, s1, s2⟩ := l4 ((v, (Ψ (w.1.1, w.2)).1.2), w.1.2) _ (kept_holds I.ok I.k I.st I.inv l1)
    refine ⟨g, v, s, ?_, s2⟩
    rw [el, runs_append, early _ h k (i0 _) r1 c ag fun R' t y' e hs hi' le np => hopEarly R' C t t₁ _ v _ y' (e ▸ I.ok) hs
      (by have := I.k; rw [e] at this; exact this) hi' (e ▸ I.st) (e ▸ le.trans (dropT_le _ _ (et ▸ step_le hi _ y))) ag (e ▸ l1) np,
      Option.bind_some]
    obtain ⟨o', cs', f', q1, q2, q3, q4⟩ := pass_link I.ok I.k I.st l1.same (kept_holds I.ok I.k I.st I.inv l1) hi (y := y) (.inl (et ▸ .refl _)) (et ▸ .refl _) ⟨_, _, _, p⟩
    rw [et] at q1 q4
    refine (runs_step (ideal_act _ (r := (.pass o cs f, _)) ?_) _).trans s1
    have q2 : cs'.take ((withC R C).k + 6) = c0 := q2
    simp only [actS, q1, q2, sec_of_fit I.ok l2.fit, if_pos (And.intro q4 l2.fit), wc_C]
    rw [reads C D v _ t₁ TE c0 _ _ _ _ _ l2 ⟨m1', rfl, rfl, fun _ => rfl⟩, ← p, ← q3]
    unfold fixS; rfl
  refine PE.pr_le_of_inj (fun w => if a : (realM R).Agrees w.1.1.1 l then
    (((choose (key w a).2, (Ψ (w.1.1, w.2)).1.2), w.1.2), (Ψ (w.1.1, w.2)).2) else w) (fun w a => ?_) fun w w' a a' e => ?_
  · rw [dif_pos a]
    obtain ⟨s, s1, _⟩ := choose_spec (key w a).2
    exact ideal_start s1
  · rw [dif_pos a, dif_pos a'] at e
    obtain ⟨s, s1, s2⟩ := choose_spec (key w a).2
    obtain ⟨s', s1', s2'⟩ := choose_spec (key w' a').2
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := e
    rw [x1, x2, x3, s1'] at s1
    cases s1
    have := inj _ _ (key w a).1 (key w' a').1 (Prod.ext (Prod.ext (s2.symm.trans s2') x2) x4)
    exact Prod.ext (Prod.ext (congrArg (·.1) this) x3) (congrArg (·.2) this)

end E2E.AD
