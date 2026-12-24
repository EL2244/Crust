import Sylvanite.Proof.Math.Final.PoprfAim
/-! The steps of the POPRF proof that use the random oracle: the last query and false positives. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}
  {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {twin : Q → Bool} {H : ∀ q, R q}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {ε : ℝ≥0∞}
  {pv : S.SK → Bytes → Bytes → Option Q} {K : List (Option S.Key)} {ok : (∀ q, R q) → Prop}

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Aims.inj (h : Aims L pv K H) {p p' q} (e : pt pv K p = some q) (e' : pt pv K p' = some q) :
    p = p' := by simpa using (h.self p q e).symm.trans (h.self p' q e')

theorem tab_parse {q} (h : (L.parse q).isSome) (T) :
    tab (L.parse · |>.isSome) H q T = ro (unif R) q T := if_pos h

theorem ite_ind {β : Type 1} {P : β → Prop} {c : Prop} {_ : Decidable c} {a b : β} (h : P a)
    (h' : P b) : P (if c then a else b) := by split_ifs; exacts [h, h']

/-! ### The last query -/

variable (L pv K) in
/-- The answer to a last query on the left is the answer on the right with the value of the random
function patched in. -/
structure Patched (f : Fn) (T : Log Q R) (f' : Fn) (T' : Log Q R) : Prop where
  used : f'.used = f.used
  refused : f'.refused = f.refused
  free : ∀ p, pt pv K p = none → f.table.get p = f'.table.get p
  plain : ∀ q, (∀ p, pt pv K p ≠ some q) → T.get q = T'.get q
  tied : ∀ p q, pt pv K p = some q → (T.get q = none ∧ T'.get q = none ∧ f'.table.get p = none) ∨
    ∃ r y, y ∈ S.out.support ∧ T'.get q = some r ∧ f'.table.get p = some y ∧
      T.get q = some (L.patch q r y)

variable {f f' : Fn} {T T' : Log Q R}

theorem Patched.joint (hP : S.Patch L ε) (h : Aims L pv K H) (t : Patched L pv K f T f' T') {p q}
    (e : pt pv K p = some q) :
    Lift (fun o o' => o.1 = L.patch q o'.1.1 o'.2.1 ∧ o'.2.1 ∈ S.out.support ∧
      Patched L pv K f o.2 o'.2.2 o'.1.2) 0 (ro (unif R) q T)
      ((ro (unif R) q T').bind fun a => (S.rand p f').map (a, ·)) := by
  rcases t.tied p q e with ⟨a, b, c⟩ | ⟨r, y, hy, a, b, c⟩
  · rw [ro_of_none _ a, ro_of_none _ b, rand, ro_of_none _ c, PMF.bind_map]
    have := hP.law q (parse_of_aim (h.self p q e))
    nth_rewrite 1 [← this]
    rw [PMF.map_bind]
    refine Lift.bind_same _ fun r _ => ?_
    simp only [Function.comp, PMF.map_comp]
    refine Lift.of_map _ _ _ fun y hy => ⟨rfl, hy, t.used, t.refused, fun p' e' => ?_, fun q' e' => ?_,
      fun p' q' e' => ?_⟩
    · exact (t.free p' e').trans (Log.get_cons_ne (by rintro rfl; simp [e] at e') ..).symm
    · have : q' ≠ q := by rintro rfl; exact e' p e
      exact (Log.get_cons_ne this ..).trans ((t.plain q' e').trans (Log.get_cons_ne this ..).symm)
    · by_cases x : q' = q
      · subst x; obtain rfl := h.inj e e'
        exact .inr ⟨r, y, hy, Log.get_cons_self .., Log.get_cons_self .., Log.get_cons_self ..⟩
      · have z : p' ≠ p := by rintro rfl; exact x (Option.some.inj (e'.symm.trans e))
        have := t.tied p' q' e'
        rwa [← Log.get_cons_ne x (L.patch q r y) T, ← Log.get_cons_ne x r T',
          ← Log.get_cons_ne (R := fun _ => Bytes) z y f'.table] at this
  · rw [ro_of_some _ a, ro_of_some _ c, rand, ro_of_some _ b, PMF.pure_bind, PMF.pure_map,
      PMF.pure_map]
    exact Lift.pure ⟨rfl, hy, t⟩

theorem Patched.plain_lift (t : Patched L pv K f T f' T') {q} (e : ∀ p, pt pv K p ≠ some q) :
    Lift (fun o o' => o.1 = o'.1 ∧ Patched L pv K f o.2 f' o'.2) 0
      (tab (L.parse · |>.isSome) H q T) (tab (L.parse · |>.isSome) H q T') := by
  unfold tab; split_ifs
  · refine ro_lift id (PMF.map_id _).symm (by simp [t.plain q e]) (fun _ _ => ⟨rfl, t⟩)
      fun _ r _ => ⟨rfl, t.used, t.refused, t.free, fun q' e' => ?_, fun p q' e' => ?_⟩
    · simp only [id, get_cons, t.plain q' e']
    · have x : q' ≠ q := by rintro rfl; exact e p e'
      have := t.tied p q' e'
      rwa [← Log.get_cons_ne x r T, ← Log.get_cons_ne x r T'] at this
  · exact Lift.pure ⟨rfl, t⟩

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Patched.free_lift (t : Patched L pv K f T f' T') {p} (e : pt pv K p = none) :
    Lift (fun o o' => o.1 = o'.1 ∧ Patched L pv K o.2 T o'.2 T') 0 (S.rand p f) (S.rand p f') := by
  refine Lift.map_iff (ro_lift (D := fun _ => S.out) (D' := fun _ => S.out) (q := p) (q' := p)
    (L := f.table) (L' := f'.table) id (PMF.map_id _).symm (by simp [t.free p e]) (fun _ _ => ⟨rfl, t⟩)
    fun _ r _ => ⟨rfl, t.used, t.refused, fun p' e' => ?_, t.plain, fun p' q e' => ?_⟩)
  · simp only [id, get_cons, t.free p' e']
  · have x : p' ≠ p := by rintro rfl; simp [e] at e'
    have := t.tied p' q e'
    rwa [← Log.get_cons_ne (R := fun _ => Bytes) x r f'.table] at this

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Patched.pay {s : S.World X} (t : Patched L pv K s.fn T f' T') (p) :
    Patched L pv K (S.pay s p).2 T (S.pay { s with fn := f' } p).2 T' := by
  simp only [Scheme.pay, t.used]
  split_ifs
  exacts [⟨rfl, rfl, t.free, t.plain, t.tied⟩, t, ⟨rfl, t.refused, t.free, t.plain, t.tied⟩,
    ⟨rfl, rfl, t.free, t.plain, t.tied⟩]

theorem val_tied (hA : S.Apart L X twin) (hP : S.Patch L ε) {all} (h : Aims L pv K H) (p f T f' T')
    (t : Patched L pv K f T f' T') : Lift (SameVal (Patched L pv K)) 0
      ((S.valW (S.strict L) (S.ahead .real false all) K p f).run (tab (L.parse · |>.isSome) H) T)
      ((S.valW (S.strict L) (S.ahead .inf false all) K p f').run (tab (L.parse · |>.isSome) H) T') := by
  rw [run_valW hA h, run_valW hA h]
  rcases e : pt pv K p with _ | q
  · simp only [Option.elim, run_coin]
    exact Lift.map_iff (t.free_lift e)
  · have hq := parse_of_aim (h.self p q e)
    simp only [Option.elim, ahead, reduceCtorEq, ↓reduceIte, run_bind, run_ask, tab_parse hq,
      run_coin, pure_def, run_pure]
    have := Lift.map_iff (u := fun o : R q × Log Q R => ((L.out q o.1, f), o.2))
      (v := fun o : (R q × Log Q R) × Bytes × Fn => (o.2, o.1.2)) (Φ := SameVal (Patched L pv K))
      ((t.joint hP h e).mono (fun o o' x => ⟨by
        rw [x.1]; exact hP.out q _ hq _ x.2.1, x.2.2⟩) le_rfl)
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind,
      PMF.pure_bind] using this

theorem hash_tied (hA : S.Apart L X twin) (hP : S.Patch L ε) {all}
    (h : Aims L pv (all.map Prod.snd) H) (q) (s : S.World X) (f' T T')
    (t : Patched L pv (all.map Prod.snd) s.fn T f' T') :
    Lift (SameW (Patched L pv (all.map Prod.snd)) s.fp) 0
      ((S.hashW (S.strict L) X (S.ahead .real false all) q s).run (tab (L.parse · |>.isSome) H) T)
      ((S.hashW (S.strict L) X (S.ahead .inf false all) q { s with fn := f' }).run
        (tab (L.parse · |>.isSome) H) T') := by
  rw [run_hashW hA h, run_hashW hA h]
  have plain : (∀ p, pt pv (all.map Prod.snd) p ≠ some q) →
      Lift (SameW (Patched L pv (all.map Prod.snd)) s.fp) 0
      (((·, s) <$> ask q).run (tab (L.parse · |>.isSome) H) T)
      (((·, { s with fn := f' }) <$> ask q).run (tab (L.parse · |>.isSome) H) T') := fun e => by
    rw [run_map, run_map, run_ask, run_ask]
    exact Lift.map_iff ((t.plain_lift e).mono (fun _ _ x => ⟨x.1, rfl, rfl, x.2⟩) le_rfl)
  rcases e : aim L pv (all.map Prod.snd) q with _ | ⟨p, q'⟩
  · exact plain fun p x => by simp [h.self p q x] at e
  by_cases x : q' = q
  · subst x
    have hq := parse_of_aim e
    simp only [Option.elim, aimedW, reduceCtorEq, ↓reduceIte, run_bind, run_ask, tab_parse hq,
      pure_def, Bool.false_eq_true, pure_bind', ne_eq, not_true, false_and, decide_false,
      Bool.or_false, true_or, or_self, run_map, run_coin, run_pure]
    have := Lift.map_iff
      (u := fun o : R q' × Log Q R => ((o.1, { s with fn := (S.pay s p).2 }), o.2))
      (v := fun o : (R q' × Log Q R) × Bytes × Fn =>
        ((L.patch q' o.1.1 o.2.1, { s with fn := o.2.2 }), o.1.2))
      (Φ := SameW (Patched L pv (all.map Prod.snd)) s.fp)
      (((t.pay p).joint hP h (pt_of_aim e)).mono (fun o o' x => ⟨x.1, rfl, rfl, x.2.2⟩) le_rfl)
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map, PMF.bind_bind,
      PMF.pure_bind] using this
  · have := plain fun p' y => x (by simpa [h.self p' q y] using congrArg (Option.map Prod.snd) e.symm)
    simpa only [Option.elim, aimedW, reduceCtorEq, ↓reduceIte, pure_def, Bool.false_eq_true,
      pure_bind', x, and_false, decide_false, Bool.or_false, not_false_eq_true, map_def] using this

/-- **The last query.** Reading outputs from the hash function is the same as patching in the
values of a random function. -/
theorem real_inf (hM : M.Pointwise ok) (hD : M.Local (L.parse · |>.isSome) twin)
    (hA : S.Apart L X twin) (hP : S.Patch L ε) (hL : ∀ H, ok H → S.LastLaws L H) (u)
    {A : M.Adv Srv (Srv.Ans Leak) α} (h : Avoids A twin) :
    S.outcome L X .real false u A = S.outcome L X .inf false u A := by
  rw [outcome, outcome, guarded_eq hM hD hA hL _ _ _ h, guarded_eq hM hD hA hL _ _ _ h, ← run_map',
    ← run_map']
  refine hM.run_eq fun H hH τ e t => ?_
  refine (run_map' (M := M.at H e t) ..).trans (.trans ?_ (run_map' (M := M.at H e t) ..).symm)
  rw [at_onTable hA, at_onTable hA, PMF.map_bind, PMF.map_bind]
  refine bind_congr_support _ fun all ha => ?_
  split_ifs with hd
  swap; · rfl
  obtain ⟨pv, hv⟩ := exists_aims (hL H hH) ha hd
  have := serve_lift (M := M) (H := H) e t (h := tstep L X .real false all)
    (h' := tstep L X .inf false all) (fun s s' => s'.1 = { s.1 with fn := s'.1.fn } ∧
      Patched L pv (all.map Prod.snd) s.1.fn s.2 s'.1.fn s'.2) ?_ (expose (M := M) A)
    (s := ({}, [])) (s' := ({}, []))
    ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => .inl ⟨rfl, rfl, rfl⟩⟩
  · rw [at_serve_eq, at_serve_eq] at this
    rw [PMF.map_comp, PMF.map_comp]
    exact close_zero (this.close fun a b x => by simp [x.1, x.2.2.refused])
  · rintro q ⟨s, T⟩ ⟨s', T'⟩ ⟨x, y⟩
    rw [eval_tstep, eval_tstep]
    dsimp only at x y ⊢
    rw [x]
    refine Lift.map_iff ?_
    cases q with
    | inl q => exact (hash_tied hA hP hv q s _ T T' y).mono (fun _ _ z => ⟨z.1, z.2.1, z.2.2.2⟩) le_rfl
    | inr q =>
      refine lift_map (callW_tab (L := S.strict L) (pt := (S.strict L).point) hA.strict
        (passes_tab (L := L) H) (val_tied hA hP hv) q s _ T T' y) fun o o' z => ?_
      exact ⟨z.1, by rw [z.2.1, z.1], z.2.2.2⟩

/-! ### False positives -/

variable (L pv K) in
/-- Each recorded query that names a point but is not its last query has another output. -/
def Clean (T : Log Q R) : Prop := ∀ q r p q', T.get q = some r → aim L pv K q = some (p, q') →
  q' ≠ q → ∃ r', T.get q' = some r' ∧ L.out q' r' ≠ L.out q r

theorem Clean.ro (c : Clean L pv K T) {q o} (ho : o ∈ (ro (unif R) q T).support)
    (h : ∀ p q', aim L pv K q = some (p, q') → q' ≠ q →
      ∃ r', T.get q' = some r' ∧ L.out q' r' ≠ L.out q o.1) : Clean L pv K o.2 := by
  intro b r p q' e1 e2 e3
  by_cases x : b = q
  · subst x
    obtain rfl : o.1 = r := Option.some.inj ((ro_get _ ho).symm.trans e1)
    exact (h p q' e2 e3).imp fun _ y => ⟨ro_le _ ho _ _ y.1, y.2⟩
  · have : T.get b = some r := by
      cases e : T.get q with
      | some a => rw [ro_of_some _ e, PMF.mem_support_pure_iff] at ho; subst ho; exact e1
      | none =>
        rw [ro_of_none _ e, PMF.mem_support_map_iff] at ho
        obtain ⟨a, -, rfl⟩ := ho
        rwa [Log.get_cons_ne x] at e1
    exact (c b r p q' this e2 e3).imp fun _ y => ⟨ro_le _ ho _ _ y.1, y.2⟩

theorem val_clean (hA : S.Apart L X twin) (h : Aims L pv K H) (c p f) (hT : Clean L pv K T) :
    ∀ o ∈ ((S.valW (S.strict L) c K p f).run (tab (L.parse · |>.isSome) H) T).support,
      Clean L pv K o.2 := by
  rw [run_valW hA h]
  rcases e : pt pv K p with _ | q
  · simp only [Option.elim, run_coin, PMF.support_map]
    rintro _ ⟨a, -, rfl⟩; exact hT
  · simp only [Option.elim, run_bind, run_ask, tab_parse (parse_of_aim (h.self p q e)),
      PMF.mem_support_bind_iff]
    rintro o ⟨a, ha, ho⟩
    have := hT.ro ha fun p' q' x y => absurd (by simpa [h.self p q e] using congrArg (Option.map Prod.snd) x.symm) y
    split_ifs at ho
    · cases (PMF.mem_support_pure_iff _ _).1 ho; exact this
    · rw [run_coin, PMF.support_map] at ho
      obtain ⟨b, -, rfl⟩ := ho; exact this

theorem hash_clean (hA : S.Apart L X twin) (hP : S.Patch L ε) {all}
    (h : Aims L pv (all.map Prod.snd) H) (m q) {s : S.World X} (hs : s.fp = false)
    (hT : Clean L pv (all.map Prod.snd) T) :
    Pr ((S.hashW (S.strict L) X (S.ahead m true all) q s).run (tab (L.parse · |>.isSome) H) T)
      (fun o => o.1.2.fp = true ∨ ¬ Clean L pv (all.map Prod.snd) o.2) ≤ ε := by
  rw [run_hashW hA h]
  rcases e : aim L pv (all.map Prod.snd) q with _ | ⟨p, q'⟩
  · refine (pr_eq_zero fun o ho => ?_).trans_le zero_le
    simp only [Option.elim, run_map, run_ask, PMF.support_map] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    simp only [hs, Bool.false_eq_true, false_or, not_not]
    unfold tab at ha; split_ifs at ha
    · exact hT.ro ha (by simp [e])
    · cases (PMF.mem_support_pure_iff _ _).1 ha; exact hT
  have hq := parse_of_aim e
  have e' := h.self p q' (pt_of_aim e)
  simp only [Option.elim, aimedW, ↓reduceIte, bind_map_left]
  rw [run_bind, run_ask, tab_parse (parse_of_aim e')]
  refine Privacy.Pr_bind_le _ _ _ fun a ha => ?_
  have ca := hT.ro ha fun p' b x y =>
    absurd (by simpa [e'] using congrArg (Option.map Prod.snd) x.symm) y
  rw [run_bind, run_ask, tab_parse hq, pr_bind_ex]
  classical
  refine (ex_mono (g := fun b => if q' ≠ q ∧ L.out q' a.1 = L.out q b.1 then 1 else 0) _
    fun b hb => ?_).trans ?_
  · by_cases x : q' ≠ q ∧ L.out q' a.1 = L.out q b.1
    · rw [if_pos x]; exact Privacy.Pr_le_one ..
    rw [if_neg x]
    have cb := ca.ro hb fun p' c y z => by
      obtain ⟨-, rfl⟩ : p = p' ∧ q' = c := by simpa [e] using y
      exact ⟨_, ro_get _ ha, fun w => x ⟨z, w⟩⟩
    refine (pr_eq_zero fun o ho => ?_).le
    have x' : ¬ (q' ≠ q ∧ some (L.out q' a.1) = some (L.out q b.1)) := by simpa using x
    suffices o.1.2.fp = false ∧ o.2 = b.2 by simp [this.1, this.2, cb]
    simp only [x', hs, decide_false, Bool.or_false] at ho
    revert ho
    refine ite_ind (P := fun c : Comp Q R (R q × S.World X) =>
      o ∈ (c.run (tab (L.parse · |>.isSome) H) b.2).support → o.1.2.fp = false ∧ o.2 = b.2) ?_
      (ite_ind (P := fun c : Comp Q R (R q × S.World X) =>
      o ∈ (c.run (tab (L.parse · |>.isSome) H) b.2).support → o.1.2.fp = false ∧ o.2 = b.2) ?_ ?_)
    · intro ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩
    · intro ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩
    · intro ho
      rw [run_map, run_coin, PMF.map_comp, PMF.support_map] at ho
      obtain ⟨c, -, rfl⟩ := ho; exact ⟨rfl, rfl⟩
  · refine le_trans (b := Pr (ro (unif R) q a.2) fun b => q' ≠ q ∧ L.out q' a.1 = L.out q b.1)
      (le_of_eq (by rw [pr_eq_ex]; congr; funext b; congr)) ?_
    cases g : a.2.get q with
    | some r =>
      refine (pr_eq_zero fun b hb x => ?_).trans_le zero_le
      rw [ro_of_some _ g, PMF.mem_support_pure_iff] at hb
      subst hb
      obtain ⟨r', y, z⟩ := ca q r p q' g e x.1
      obtain rfl : a.1 = r' := Option.some.inj ((ro_get _ ha).symm.trans y)
      exact z x.2
    | none =>
      rw [ro_of_none _ g, Privacy.Pr_map]
      exact (Privacy.Pr_mono _ fun r _ x => x.2.symm).trans (hP.rare q hq _)

/-- **False positives**: each hash query has at most one chance. -/
theorem fp_le (hM : M.Pointwise ok) (hD : M.Local (L.parse · |>.isSome) twin)
    (hA : S.Apart L X twin) (hP : S.Patch L ε) (hL : ∀ H, ok H → S.LastLaws L H) (m u)
    {A : M.Adv Srv (Srv.Ans Leak) α} (h : Avoids A twin) {qH : ℕ} (hq : Hashes A qH) :
    S.fpAdv L X m u A ≤ qH * ε := by
  rw [fpAdv, guarded_eq hM hD hA hL _ _ _ h]
  refine hM.pr_le_const fun H hH τ e t => ?_
  rw [at_onTable hA]
  refine Privacy.Pr_bind_le _ _ _ fun all ha => ?_
  split_ifs with hd
  swap; · exact (pr_eq_zero (by simp)).trans_le zero_le
  obtain ⟨pv, hv⟩ := exists_aims (hL H hH) ha hd
  rw [← at_serve_eq H e t, serve_eq_drive, at_run, run_drive, PMF.map_comp, PMF.map_comp, Privacy.Pr_map]
  have hc : Calls (expose (M := M) A) (Sum.elim (fun _ => 1) fun _ => 0) qH :=
    cost_expose (fun _ => le_rfl) (fun _ => le_rfl) hq
  refine le_trans (Privacy.Pr_mono _ ?_) (run_hazard
    (h := exec (M := M.at H e t) fun q s => hon (tstep L X m true all q s)) (fun _ _ => True)
    (fun x => x.1.1.fp = true ∨ ¬ Clean L pv (all.map Prod.snd) x.1.2) (by simp) ?_ hc (Cost.zero _)
    (({}, []), t) trivial (by simp [Clean]))
  · rintro o - ⟨_, x, y⟩
    cases Option.some.inj x
    exact .inl y
  rintro (q | q) - ⟨⟨s, T⟩, t'⟩ - hb
  · refine (pr_eq_zero fun o ho => ?_).trans_le zero_le
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact hb
  simp only [not_or, not_not, Bool.not_eq_true] at hb
  simp only [exec]
  rw [at_hon', eval_tstep, PMF.map_comp, PMF.map_comp, Privacy.Pr_map]
  cases q with
  | inl q => exact (hash_clean hA hP hv m q hb.1 hb.2).trans (by simp)
  | inr q =>
    have := callW_tab (L := S.strict L) (pt := (S.strict L).point) (m := m) (m' := m) (b := true)
      (b' := true) (all := all)
      (P := fun f T f' T' => f = f' ∧ T = T' ∧ Clean L pv (all.map Prod.snd) T) hA.strict
      (passes_tab (L := L) H) (by
        rintro p f T _ _ ⟨rfl, rfl, c⟩
        exact Lift.refl _ fun o ho => ⟨rfl, rfl, rfl, val_clean hA hv _ p f c o ho⟩)
      q s s.fn T T ⟨rfl, rfl, hb.2⟩
    have := this.pr_le (E := fun o => o.1.2.fp = true ∨ ¬ Clean L pv (all.map Prod.snd) o.2)
      (E' := fun _ => False) fun a b x y => y.elim (by simp [x.2.2.1, hb.1]) fun z => z x.2.2.2.2.2
    rw [Privacy.Pr_false, add_zero] at this
    rw [stepW, run_map, Privacy.Pr_map]
    exact this.trans zero_le

end Sylvanite.Final.Scheme
