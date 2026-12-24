import Model.SO.Inv
namespace E2E.RO.Open
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK
variable {K : Kem1}

theorem task_eq (U : Pre) (cap : Caps) (E : Env) (np : Nat) (named : Bool) (s : RWorld K) (p hd name per seed) :
    rstep0 U cap E np named s (.task p hd name per seed) =
      taskStep np s p hd name (U.com p.1) (RAdmit0 U s p hd name) (U.par hd) fun t => rhello0 U t p hd name per seed := rfl
theorem fitted_par {W : Nat → Cmt} {hd : Head} (h : FitHd W hd) : (ofW W).par hd = (ofW (fitted W).com).par hd := by
  show parOf W hd = parOf _ hd
  unfold parOf; rw [fitted_com h.1, fitted_com h.2]

def const (R : Par) : Pre := ⟨fun _ => dummy, fun _ => R⟩
section
attribute [local irreducible] Par.step
variable {U V : Pre} (cap : Caps) (E : Env) (s : RWorld K) (h : Nat) (P : RProc K) (e : U.par P.hd = V.par P.hd)
include e
theorem first_cong (ns cts rc) : rfirst0 U cap s h P ns cts rc = rfirst0 V cap s h P ns cts rc := by
  have a : ∀ X : Pre, rfirst0 X cap s h P ns cts rc = rfirst0 (const (X.par P.hd)) cap s h P ns cts rc := fun _ => rfl
  rw [a U, a V, e]
theorem run_cong (rid x sum rc) : rrun0 U cap E s h P rid x sum rc = rrun0 V cap E s h P rid x sum rc := by
  have a : ∀ X : Pre, rrun0 X cap E s h P rid x sum rc = rrun0 (const (X.par P.hd)) cap E s h P rid x sum rc := fun _ => rfl
  rw [a U, a V, e]
theorem keygen_cong (rid cs x sum rc) : rkeygen0 U E s h P rid cs x sum rc = rkeygen0 V E s h P rid cs x sum rc := by
  have a : ∀ X : Pre, rkeygen0 X E s h P rid cs x sum rc = rkeygen0 (const (X.par P.hd)) E s h P rid cs x sum rc := fun _ => rfl
  rw [a U, a V, e]
theorem batch_cong (rid cs x sum rc) : rbatch0 U s h P rid cs x sum rc = rbatch0 V s h P rid cs x sum rc := by
  have a : ∀ X : Pre, rbatch0 X s h P rid cs x sum rc = rbatch0 (const (X.par P.hd)) s h P rid cs x sum rc := fun _ => rfl
  rw [a U, a V, e]
theorem last_cong (x sum rc) : rlast0 U s h P x sum rc = rlast0 V s h P x sum rc := by
  have a : ∀ X : Pre, rlast0 X s h P x sum rc = rlast0 (const (X.par P.hd)) s h P x sum rc := fun _ => rfl
  rw [a U, a V, e]
theorem fin_cong (rid) : rfin0 U s h P rid = rfin0 V s h P rid := by
  have a : ∀ X : Pre, rfin0 X s h P rid = rfin0 (const (X.par P.hd)) s h P rid := fun _ => rfl
  rw [a U, a V, e]
theorem handed_cong (tags) : rhanded0 U s h P tags = rhanded0 V s h P tags := by
  have a : ∀ X : Pre, rhanded0 X s h P tags = rhanded0 (const (X.par P.hd)) s h P tags := fun _ => rfl
  rw [a U, a V, e]
theorem begin_cong (rid cs k nm J M) : rbegin0 U E s h P rid cs k nm J M = rbegin0 V E s h P rid cs k nm J M := by
  have a : ∀ X : Pre, rbegin0 X E s h P rid cs k nm J M = rbegin0 (const (X.par P.hd)) E s h P rid cs k nm J M := fun _ => rfl
  rw [a U, a V, e]
theorem online_cong (cs k nm t φ x sum) : ronline0 U E s h P cs k nm t φ x sum = ronline0 V E s h P cs k nm t φ x sum := by
  have a : ∀ X : Pre, ronline0 X E s h P cs k nm t φ x sum = ronline0 (const (X.par P.hd)) E s h P cs k nm t φ x sum := fun _ => rfl
  rw [a U, a V, e]
end
theorem hello_cong {U V : Pre} {hd : Head} (e : U.par hd = V.par hd) (s : RWorld K) (p name per seed) :
    rhello0 U s p hd name per seed = rhello0 V s p hd name per seed := by
  have a : ∀ X : Pre, rhello0 X s p hd name per seed = rhello0 (const (X.par hd)) s p hd name per seed := fun _ => rfl
  rw [a U, a V, e]

theorem loads_mem {s : RWorld K} {p hd name} (h : (rloads s p hd name).isSome = true) :
    p.1 = hd.desc ∧ ∃ d ∈ s.disk p, some d.name = name := by
  obtain ⟨d, c⟩ := Option.isSome_iff_exists.1 h
  unfold rloads at c
  split at c
  · next z =>
    have y := List.find?_some c
    exact ⟨z.1, d, List.mem_of_find?_eq_some c, (decide_eq_true_eq.mp y).1⟩
  · cases c
theorem task_stops {np : Nat} {s : RWorld K} {p hd name c} {A : Prop} {R f} (hb : A → hd.kind ≠ .batch)
    (hg : A → ∀ x ∈ s.okRun, x.1 = p → ¬ RGrants p hd name x.2) :
    taskStep np s p hd name c A R f = still s ∨ taskStep np s p hd name c A R f = Prog.fail := by
  unfold taskStep
  generalize (if hd.kind = Kind.reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = i
  by_cases a : p.2.val < c.N ∧ c.cor p.2 = false ∧ A ∧ ∀ j ∈ keyPlaces R i, R.C j → s.eks (partyAt hd j) ≠ none
  · rw [if_neg (not_not_intro a)]
    by_cases b : np ≤ s.procs.length
    · exact .inr (if_pos b)
    · rw [if_neg b, if_neg (hb a.2.2.1)]
      cases e : s.okRun.find? fun x => x.1 = p ∧ RGrants p hd name x.2 with
      | none => exact .inl rfl
      | some x =>
        have y := List.find?_some e
        obtain ⟨y1, y2⟩ := decide_eq_true_eq.mp y
        exact absurd y2 (hg a.2.2.1 x (List.mem_of_find?_eq_some e) y1)
  · exact .inl (if_pos a)
theorem task_refused {np : Nat} {s : RWorld K} {p hd name c} {A : Prop} {R f} (h : ¬ A) :
    taskStep np s p hd name c A R f = still s := if_pos fun x => h x.2.2.1
theorem admit_cases (U : Pre) (s : RWorld K) (p hd name) : (RAdmit1 U s p hd name ↔ RAdmit0 U s p hd name) ∨
    (¬ RAdmit0 U s p hd name ∧ hd.kind = .reshare ∧ p.1 = hd.newDesc ∧ ¬ ∃ p', ∃ d ∈ s.disk p', some d.name = name) := by
  by_cases c : hd.kind = .reshare ∧ p.1 = hd.newDesc ∧ ¬ ∃ p', ∃ d ∈ s.disk p', some d.name = name
  · refine .inr ⟨fun a => ?_, c⟩
    have b := a.2.2.2
    rw [c.1] at b
    rcases b.2.2 with l | ⟨_, e⟩
    · exact c.2.2 ⟨p, (loads_mem l).2⟩
    · exact c.2.2 e
  · refine .inl ?_
    unfold RAdmit1 RAdmit0
    cases hk : hd.kind with
    | keygen => exact Iff.rfl
    | batch => exact Iff.rfl
    | reshare =>
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => or_congr_right ⟨fun n => ⟨n, ?_⟩, fun a => a.1⟩
      exact Classical.byContradiction fun x => c ⟨hk, n, x⟩

section
variable {W : Nat → Cmt} (cap : Caps) (E : Env) (np : Nat) (named : Bool) {s : RWorld K} (I : WInv W s)
include I
theorem pass_eq (q : RCmd K) (hq : Pass W q) : xstep W cap E np named s q = Prog.fail ∨
    (xstep W cap E np named s q = rstep (fitted W) cap E np named s q ∧ ∀ p a, q = .okRun p a → Allowed W p a ∧ Src s.disk p a) := by
  rw [← copy_step]
  have pe : ∀ {h : Nat} {P : RProc K}, s.procs[h]? = some P → (ofW W).par P.hd = (ofW (fitted W).com).par P.hd :=
    fun e => fitted_par (I.procs _ (List.mem_of_getElem? e)).1.1
  cases q with
  | okRun p a =>
    have e : xstep W cap E np named s (.okRun p a) =
        if Allowed W p a ∧ Src s.disk p a then rstep0 (ofW W) cap E np named s (.okRun p a) else Prog.fail := if_neg (not_not_intro hq)
    by_cases c : Allowed W p a ∧ Src s.disk p a
    · exact .inr ⟨e.trans (if_pos c), fun _ _ x => by cases x; exact c⟩
    · exact .inl (e.trans (if_neg c))
  | task p hd name per seed =>
    have e1 : (ofW (fitted W).com).com p.1 = W p.1 := fitted_com hq.2.2
    have e2 : (ofW (fitted W).com).com hd.desc = (ofW W).com hd.desc := fitted_com hq.2.1.1
    have e3 : (ofW (fitted W).com).com hd.newDesc = (ofW W).com hd.newDesc := fitted_com hq.2.1.2
    have e4 : (ofW (fitted W).com).par hd = parOf W hd := (fitted_par hq.2.1).symm
    have e5 : RAdmit0 (ofW (fitted W).com) s p hd name = RAdmit0 (ofW W) s p hd name := by unfold RAdmit0; rw [e2, e3]
    have e6 : (fun t : RWorld K => rhello0 (ofW (fitted W).com) t p hd name per seed) = fun t => rhello0 (ofW W) t p hd name per seed :=
      funext fun t => hello_cong e4 t p name per seed
    have e7 : xstep W cap E np named s (.task p hd name per seed) =
        taskStep np s p hd name (W p.1) (Forms W hd ∧ RAdmit1 (ofW W) s p hd name) (parOf W hd) fun t => rhello0 (ofW W) t p hd name per seed :=
      if_pos hq.1
    rw [task_eq, e1, e5, e4, e6, e7, show (Forms W hd ∧ RAdmit1 (ofW W) s p hd name) = RAdmit1 (ofW W) s p hd name from
      propext (and_iff_right ⟨hq.2.1.1.form, hq.2.1.2.form⟩)]
    rcases admit_cases (ofW W) s p hd name with e | ⟨no, k, n, x⟩
    · exact .inr ⟨by rw [propext e], nofun⟩
    · rw [task_refused no]
      refine (task_stops (fun _ => by rw [k]; decide) fun _ y m y1 gr => x ?_).symm.imp_right fun z => ⟨z, nofun⟩
      unfold RGrants at gr
      rw [if_neg (by rw [k]; decide)] at gr
      obtain ⟨_, g2, g3⟩ := gr.2.2 n
      have a := (I.ok y m).2 (by rw [y1]; exact n.trans gr.2.1.symm) (by rw [g2]; exact g3)
      rw [gr.1] at a
      exact a
  | first h ns cts rc =>
    refine .inr ⟨?_, nofun⟩
    simp only [xstep, rstep0]
    cases hP : s.procs[h]? with
    | none => rfl
    | some P => simp only [first_cong cap s h P (pe hP)]
  | fin h =>
    refine .inr ⟨?_, nofun⟩
    simp only [xstep, rstep0]
    cases hP : s.procs[h]? with
    | none => rfl
    | some P => simp only [fin_cong s h P (pe hP)]
  | handed h tags =>
    refine .inr ⟨?_, nofun⟩
    simp only [xstep, rstep0]
    cases hP : s.procs[h]? with
    | none => rfl
    | some P => simp only [handed_cong s h P (pe hP)]
  | reply h x sum rc =>
    refine .inr ⟨?_, nofun⟩
    simp only [xstep, rstep0]
    cases hP : s.procs[h]? with
    | none => rfl
    | some P =>
      simp only [run_cong cap E s h P (pe hP), keygen_cong E s h P (pe hP), batch_cong s h P (pe hP), last_cong s h P (pe hP)]
  | request h J M =>
    refine .inr ⟨?_, nofun⟩
    simp only [xstep, rstep0]
    cases hP : s.procs[h]? with
    | none => rfl
    | some P => simp only [begin_cong E s h P (pe hP)]
  | phase h t x sum =>
    refine .inr ⟨?_, nofun⟩
    simp only [xstep, rstep0]
    cases hP : s.procs[h]? with
    | none => rfl
    | some P => simp only [online_cong E s h P (pe hP)]
  | _ => exact .inr ⟨rfl, nofun⟩

theorem stop_eq (q : RCmd K) (hq : ¬ Pass W q) : xstep W cap E np named s q = still s ∨ xstep W cap E np named s q = Prog.fail := by
  cases q with
  | okRun p a => exact .inl (if_pos hq)
  | task p hd name per seed =>
    by_cases pl : Plain hd
    case neg => exact .inl (if_neg pl)
    have no : ¬ (FitHd W hd ∧ (W p.1).Fit2) := fun c => hq ⟨pl, c⟩
    have ld : (rloads s p hd name).isSome = true → (W hd.desc).Fit2 ∧ (W p.1).Fit2 := fun l =>
      let ⟨a, d, m, _⟩ := loads_mem l; ⟨a ▸ I.disk p d m, I.disk p d m⟩
    have e7 : xstep W cap E np named s (.task p hd name per seed) =
        taskStep np s p hd name (W p.1) (Forms W hd ∧ RAdmit1 (ofW W) s p hd name) (parOf W hd) fun t => rhello0 (ofW W) t p hd name per seed :=
      if_pos pl
    rw [e7]
    refine task_stops (fun ⟨_, a⟩ k => no ?_) fun ⟨fm, a⟩ x m x1 gr => no ?_
    · have ad := a.2.2.2
      rw [k] at ad
      have e := pl (by rw [k]; decide)
      exact ⟨⟨(ld ad.1).1, by rw [e]; exact (ld ad.1).1⟩, (ld ad.1).2⟩
    · have ad := a.2.2.2
      have al := (I.ok x m).1
      unfold RGrants at gr
      cases hk : hd.kind with
      | batch =>
        rw [hk] at ad
        have e := pl (by rw [hk]; decide)
        exact ⟨⟨(ld ad.1).1, by rw [e]; exact (ld ad.1).1⟩, (ld ad.1).2⟩
      | keygen =>
        rw [hk] at ad; rw [if_pos hk] at gr
        have f : (W hd.desc).Fit2 := Cmt.Within.fit (by rw [← gr.2]; exact al.1) fm.1
        have e := pl (by rw [hk]; decide)
        have e' : p.1 = hd.desc := ad.1
        exact ⟨⟨f, by rw [e]; exact f⟩, by rw [e']; exact f⟩
      | reshare =>
        rw [hk] at ad; rw [if_neg (by rw [hk]; decide)] at gr
        have f : (W hd.newDesc).Fit2 := Cmt.Within.fit (by rw [← gr.2.1]; exact al.1) fm.2
        rcases ad.2.2 with l | n
        · exact ⟨⟨(ld l).1, f⟩, (ld l).2⟩
        · obtain ⟨g1, g2, g3⟩ := gr.2.2 n
          have a3 := al.2 (by rw [x1]; exact n.trans gr.2.1.symm) (by rw [g2]; exact g3)
          rw [g1] at a3
          exact ⟨⟨a3.fit fm.1, f⟩, by rw [n]; exact f⟩
  | _ => exact absurd trivial hq
end

end E2E.RO.Open
