import Refine.Freshet.Proof.Raw.Local
import Refine.Freshet.Proof.Carry.Top
/-! # Oracles that give the same steps give the same game -/
noncomputable section
namespace Refine.Freshet.Whole.Raw
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label padOfStream first)
open Refine.Nilas.Code (value)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (Vals zeros seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
open Aeneas.Std.WP Oracle Refine.Freshet.Whole.Frame
variable [Lock] {Y : Setting} {T t : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {g : Group} {grp : prepare.shape.Group}
  {s s' : State Y} {S : Seats Y} {R : Fresh Y} {p p' q q' : Proc} {r : Told} {π π' : Oracles → Oracles} {𝒯 𝒯' : Seats Y → Y.Table} {B : Seats Y → Spot → Block} {b : Spot → Block} {f : Prop}

/-- The hall as the specification reads it. -/
def view (H : Hall Y Proc) : Hall Y Local := ⟨fun κ l => (H.proc κ l).read, H.pool.map fun e => (e.1, e.2.read), H.names⟩
theorem enter_view (H : Hall Y Proc) : (H.enter Proc.read .idle .gone κ l c).read = (view H).enter id .idle .gone κ l c := by
  cases c <;> try rfl
  simp only [Hall.enter, view, id, List.getElem?_map]
  split
  · next n _ _ =>
    cases H.pool[n]? with
    | none => rfl
    | some e => by_cases c : e.1 = l <;> simp [Option.filter, c, Proc.read]
  · rfl
theorem put_view (H : Hall Y Proc) : view (H.put κ l p) = (view H).put κ l p.read := by
  simp only [view, Hall.put, Hall.mk.injEq, and_true]
  funext κ' j
  by_cases e : κ' = κ
  · subst e; by_cases e : j = l
    · subst e; simp
    · simp [e]
  · simp [e]
theorem leave_view (H : Hall Y Proc) : view (H.leave Proc.read .gone κ l p c) = (view H).leave id .gone κ l p.read c := by
  cases c <;> try exact put_view H
  · simp [Hall.leave, view]
  next n _ =>
  have e : (∃ e ∈ (view H).pool[n]?, e.1 = l) ↔ ∃ e ∈ H.pool[n]?, e.1 = l := by
    rw [view, List.getElem?_map]; cases H.pool[n]? <;> simp
  have set : view { H with pool := H.pool.set n (l, .gone) } = { view H with pool := (view H).pool.set n (l, .gone) } := by
    simp only [view, List.map_set]; rfl
  simp only [Hall.leave, id, e, show (view H).proc κ l = (H.proc κ l).read from rfl]
  split
  · split
    · next y hy =>
      rw [← set, ← put_view]; rfl
    · exact set
  · rfl
/-- The states differ in processes alone, which read alike. -/
def Twin (s s' : State Y) : Prop := s' = { s with hall := s'.hall } ∧ view s'.hall = view s.hall
def Well (a : Rho × Mat) (s : State Y) : Prop := (s.group = none → s.hall.pool = [] ∧ ∀ κ l, s.hall.proc κ l = .idle) ∧
  ∀ grp ∈ s.group, let g := groupOf Y a grp; GroupIs grp g ∧ g.m.Fit g.s ∧ (∀ e ∈ s.hall.pool, e.2.Good g ∧ ¬ Live e.2.read) ∧
    ∀ κ l, let p := s.hall.proc κ l; p.Good g ∧ (Live p.read → s.hall.names κ = some (s.notes κ l).sid) ∧
      ∀ y ∈ session p.read, y.sid = (s.notes κ l).sid ∧ y.shape = shapeOf (Y.sh κ)
theorem closed_twin (h : Twin s s') (e : q.read = p.read) (e' : q'.read = p'.read) : closed g T a s' κ l c R q q' r =
    ((closed g T a s κ l c R p p' r).1, { (closed g T a s κ l c R p p' r).2 with hall := s'.hall.leave Proc.read .gone κ l q' c }) := by
  obtain ⟨h1, h⟩ := h
  generalize s'.hall = H at *; subst h1
  have pr (κ j) : (H.proc κ j).read = (s.hall.proc κ j).read := congrArg (·.proc κ j) h
  have sole (τ) : Sole { s with hall := H } κ τ = Sole s κ τ := by simp only [Sole, pr]
  have alone : Alone { s with hall := H } κ l c = Alone s κ l c := by
    cases c <;> try rfl
    next n lives =>
    have po : H.pool[n]?.map (fun e => (e.1, e.2.read)) = s.hall.pool[n]?.map fun e => (e.1, e.2.read) := by
      rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (·.pool[n]?) h
    simp only [Alone, pr, show H.names = s.hall.names from congrArg (·.names) h]
    cases e1 : H.pool[n]? <;> cases e2 : s.hall.pool[n]? <;> rw [e1, e2] at po
    · cases po
    · cases po
    · have po := Prod.mk.inj (Option.some.inj po)
      simp only [Option.mem_def, Option.some.injEq, forall_eq', po.1, po.2]
  unfold closed Whole.Frame.moved noted
  simp only [e, e', sole, alone]
  split <;> rfl
theorem names_leave {α : Type} {H : Hall Y α} {rd o} {p : α} (ad : H.Admits κ c (rd p)) (κ') :
    (∀ x, H.names κ' = some x → (H.leave rd o κ l p c).names κ' = some x) ∧ (κ' ≠ κ ∨ c = .hello → (H.leave rd o κ l p c).names κ' = H.names κ') := by
  cases c <;> try exact ⟨fun _ h => h, fun _ => rfl⟩
  simp only [Hall.leave]
  split
  · split
    · next y hy =>
      rw [hy] at ad
      refine ⟨fun x h => ?_, fun h => update_of_ne (h.resolve_right nofun) ..⟩
      by_cases e : κ' = κ
      · subst e; rw [ad.2 x h]; exact update_self ..
      · exact (update_of_ne e ..).trans h
    · exact ⟨fun _ h => h, fun _ => rfl⟩
  · exact ⟨fun _ h => h, fun _ => rfl⟩
/-- What a later step keeps of the session. -/
theorem step_later {O sh me seed lasting} {x : Local} (hc : Later c) : let y := (step O g sh me seed lasting x c).1
    (Live y → Live x) ∧ ∀ z ∈ session y, z ∈ session x := by
  have nx {α : Type} {u : Local} {r : Except Spec.Abort α} {f} (hx : Live x) (hu : ∀ z ∈ session u, z ∈ session x)
      (hf : ∀ v, r = .ok v → ∀ z ∈ session (f v).1, z ∈ session x) : (Live (next u r f).1 → Live x) ∧ ∀ z ∈ session (next u r f).1, z ∈ session x :=
    ⟨fun _ => hx, by cases r; exacts [hu, hf _ rfl]⟩
  unfold step
  split
  · exact hc.elim
  · exact hc.elim
  · exact nx trivial nofun fun v e z h => by rw [← Option.some.inj h, Run.deal_session e]; rfl
  · exact nx trivial (fun _ h => h) fun v e z h => by rw [← Option.some.inj h, Run.take_session e]; rfl
  · exact ⟨fun _ => trivial, fun _ h => h⟩
  · exact nx trivial nofun fun v e z h => by rw [← Option.some.inj h, Run.echo_session e]; rfl
  · exact nx trivial nofun fun v e z h => by rw [← Option.some.inj h, Run.spares_earlier e]; rfl
  · exact nx trivial (fun _ h => h) fun v e z h => h
  · exact nx trivial nofun fun v e z h => by rw [← Option.some.inj h, Run.plan_earlier e]; rfl
  · exact nx trivial nofun fun v e z h => by rw [← Option.some.inj h, Run.open_session e]; rfl
  · exact nx trivial nofun fun v e => nofun
  · exact nx trivial nofun fun v e => nofun
  · exact nx trivial nofun fun v e => nofun
  · exact nx trivial nofun fun v e => nofun
  · exact ⟨id, fun _ h => h⟩
theorem well_enter (w : Well a s) (hg : s.group = some grp) : let p := s.hall.enter Proc.read .idle .gone κ l c
    p.Good (groupOf Y a grp) ∧ (¬ Later c → ¬ Live p.read) := by
  obtain ⟨-, -, h1, h2⟩ := w.2 grp hg
  cases c <;> try exact ⟨(h2 κ l).1, fun c => (c trivial).elim⟩
  · exact ⟨trivial, fun _ => id⟩
  simp only [Hall.enter]
  split
  · next n _ _ =>
    cases e : s.hall.pool[n]? with
    | none => exact ⟨trivial, fun _ => id⟩
    | some y =>
      by_cases c : y.1 = l
      · simp only [Option.filter, c, decide_true, if_true, Option.map_some, Option.getD_some]
        exact (h1 y (List.mem_of_getElem? e)).imp id fun h _ => h
      · simp only [Option.filter, c, decide_false, Bool.false_eq_true, if_false, Option.map_none, Option.getD_none]; exact ⟨trivial, fun _ => id⟩
  · exact ⟨trivial, fun _ => id⟩
theorem well_closed {O me seed lasting} (w : Well a s) (hg : s.group = some grp) (hp : p = s.hall.enter Proc.read .idle .gone κ l c)
    (good : p'.Good (groupOf Y a grp)) (e : (p'.read, r) = step O (groupOf Y a grp) (shapeOf (Y.sh κ)) me seed lasting p.read c)
    (ad : s.hall.Admits κ c p'.read) : Well a (closed (groupOf Y a grp) T a s κ l c R p p' r).2 := by
  obtain ⟨e1, e2, -, e3, -⟩ := closed_same (g := groupOf Y a grp) (T := T) (a := a) (s := s) (κ := κ) (l := l) (c := c) (R := R) (p := p) (p' := p') (r := r)
  obtain ⟨h1, h2, h3, h4⟩ := w.2 grp hg
  refine ⟨fun c => (by rw [e1, hg] at c; cases c), fun grp' hg' => ?_⟩
  rw [e1, hg] at hg'; cases hg'
  rw [e2, e3]
  have e' := congrArg Prod.fst e
  dsimp only at e'
  have away {P : Proc} {κ' j} (n : (κ', j) ≠ (κ, l)) {β : Type} (f : Fin Y.U → Party Y → β) (v : β) : update f κ (update (f κ) l v) κ' j = f κ' j := by
    by_cases c : κ' = κ
    · subst c; rw [update_self, update_of_ne fun d => n (by rw [d])]
    · rw [update_of_ne c]
  have keep (κ') := (names_leave (l := l) (o := Proc.gone) ad κ').1
  -- a process that stays
  have stay (κ' j) (h : (s.hall.leave Proc.read .gone κ l p' c).proc κ' j = s.hall.proc κ' j) (n : (update s.notes κ (update (s.notes κ) l
      (noted (groupOf Y a grp) T a s κ l c R p.read p'.read r)) κ' j).sid = (s.notes κ' j).sid) : let p₁ := (s.hall.leave Proc.read .gone κ l p' c).proc κ' j
      p₁.Good (groupOf Y a grp) ∧ (Live p₁.read → (s.hall.leave Proc.read .gone κ l p' c).names κ' = some (update s.notes κ (update (s.notes κ) l
        (noted (groupOf Y a grp) T a s κ l c R p.read p'.read r)) κ' j).sid) ∧ ∀ y ∈ session p₁.read, y.sid = (update s.notes κ (update (s.notes κ) l
        (noted (groupOf Y a grp) T a s κ l c R p.read p'.read r)) κ' j).sid ∧ y.shape = shapeOf (Y.sh κ') := by
    rw [h, n]; exact ⟨(h4 κ' j).1, fun c => keep _ _ ((h4 κ' j).2.1 c), (h4 κ' j).2.2⟩
  by_cases hc : Later c
  · rw [enter_later hc] at hp
    obtain ⟨l1, l2⟩ := step_later (O := O) (g := groupOf Y a grp) (sh := shapeOf (Y.sh κ)) (me := me) (seed := seed) (lasting := lasting) (x := p.read) hc
    rw [← e'] at l1 l2
    refine ⟨h1, h2, by rw [leave_later hc]; exact h3, fun κ' j => ?_⟩
    by_cases n : (κ', j) = (κ, l)
    swap
    · exact stay _ _ (by rw [leave_later hc]; exact away (P := p) n _ _) (by rw [away (P := p) n])
    cases n
    have sid (d : Live p.read) : (noted (groupOf Y a grp) T a s κ l c R p.read p'.read r).sid = (s.notes κ l).sid :=
      (after_joined fun z e => by rw [e] at d; exact d).1
    simp only [leave_later hc, Hall.put, update_self]
    refine ⟨good, fun c => by rw [sid (l1 c)]; exact (h4 κ l).2.1 (hp ▸ l1 c), fun y hy => ?_⟩
    have := l2 y hy
    rw [sid (by cases h : p.read <;> rw [h] at this <;> first | trivial | cases this)]
    exact (h4 κ l).2.2 y (hp ▸ this)
  have dead := (well_enter (κ := κ) (l := l) (c := c) w hg).2 hc
  rw [← hp] at dead
  have quiet (h : ∀ y, p'.read ≠ .joined y) : update s.notes κ (update (s.notes κ) l (noted (groupOf Y a grp) T a s κ l c R p.read p'.read r)) = s.notes := by
    have : noted (groupOf Y a grp) T a s κ l c R p.read p'.read r = s.notes κ l := by
      unfold noted Notes.after
      split <;> first | rfl | exact absurd ‹_› (h _) | exact (hc trivial).elim | (rename_i e _; rw [e] at dead; exact (dead trivial).elim)
    rw [this, update_eq_self, update_eq_self]
  cases c <;> try exact (hc trivial).elim
  · have d : ¬ Live p'.read := by
      rw [e', hp]; simp only [Hall.enter, Proc.read, step, next]; split <;> exact id
    refine ⟨h1, h2, fun x hx => (List.mem_append.1 hx).elim (h3 x) fun hx => List.mem_singleton.1 hx ▸ ⟨good, d⟩, fun κ' j => stay _ _ rfl ?_⟩
    rw [quiet fun y e => d (e ▸ trivial)]
  next n lives =>
  have pool : ∀ x ∈ s.hall.pool.set n (l, .gone), x.2.Good (groupOf Y a grp) ∧ ¬ Live x.2.read :=
    fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h3 x) fun hx => hx ▸ ⟨trivial, id⟩
  by_cases j : ∃ y, p'.read = .joined y
  swap
  · have lv : (s.hall.leave Proc.read .gone κ l p' (.join n lives)).proc = s.hall.proc ∧
        ∀ x ∈ (s.hall.leave Proc.read .gone κ l p' (.join n lives)).pool, x.2.Good (groupOf Y a grp) ∧ ¬ Live x.2.read := by
      simp only [Hall.leave]; split
      · split
        · exact absurd ⟨_, ‹_›⟩ j
        · exact ⟨rfl, pool⟩
      · exact ⟨rfl, h3⟩
    exact ⟨h1, h2, lv.2, fun κ' i => stay _ _ (by rw [lv.1]) (by rw [quiet (not_exists.1 j)])⟩
  obtain ⟨y, j⟩ := j
  obtain ⟨x, ex⟩ : ∃ x, p.read = .greeted x := by
    cases h : p.read <;> rw [h] at e' dead <;> first | exact ⟨_, rfl⟩ | exact (dead trivial).elim | (rw [j] at e'; cases e')
  have sh : y.session.shape = shapeOf (Y.sh κ) := by
    rw [ex, j] at e'
    simp only [step, next] at e'
    split at e' <;> cases e'
    next z hz => unfold Greeted.join at hz; split_ifs at hz; cases hz; rfl
  have en : (s.hall.proc κ l).read = .idle ∧ ∃ e ∈ s.hall.pool[n]?, e.1 = l := by
    rw [hp] at ex; simp only [Hall.enter] at ex
    split at ex
    · refine ⟨‹_›, ?_⟩
      cases h : s.hall.pool[n]? with
      | none => rw [h] at ex; cases ex
      | some z =>
        by_cases c : z.1 = l
        · exact ⟨z, rfl, c⟩
        · simp [h, Option.filter, c, Proc.read] at ex
    · cases ex
  have lv : s.hall.leave Proc.read .gone κ l p' (.join n lives) = { Hall.put { s.hall with pool := s.hall.pool.set n (l, .gone) } κ l p' with
      names := update s.hall.names κ (some y.session.sid) } := by simp only [Hall.leave, if_pos en, j]
  refine ⟨h1, h2, by rw [lv]; exact pool, fun κ' i => ?_⟩
  by_cases m : (κ', i) = (κ, l)
  swap
  · exact stay _ _ (by rw [lv]; exact away (P := p) m _ _) (by rw [away (P := p) m])
  cases m
  simp only [update_self]
  have sid : (noted (groupOf Y a grp) T a s κ l (.join n lives) R p.read p'.read r).sid = y.session.sid := by rw [ex, j]; rfl
  rw [sid, lv]
  simp only [Hall.put, update_self, j]
  exact ⟨good, fun _ => trivial, fun z hz => Option.some.inj hz ▸ ⟨rfl, sh⟩⟩

/-! ## One move -/
/-- A session bears another name than that at its seat, or a table was not claimed. -/
def Lost (e : Stage Y) : Prop := (∃ κ n, e.2.1.name κ = some n ∧ ∃ x ∈ e.1.hall.names κ, x ≠ .ofFn n) ∨ ¬ e.2.2
/-- A number without a name at its seat has no session. -/
def Marked (s : State Y) (S : Seats Y) : Prop := ∀ κ, S.name κ = none → s.hall.names κ = none
theorem not_seated {e : Stage Y} (h : Lost e) : ¬ Seated e := fun c => h.elim (fun ⟨κ, n, d, x, hx, ne⟩ => ne (by
  have := c.1 κ x hx; rw [d] at this; exact (Option.some.inj this).symm)) (· c.2)
theorem seated_of (m : Marked s S) (h : ¬ Lost (s, S, f)) : Seated (s, S, f) := ⟨fun κ x hx => by
  cases e : S.name κ with
  | none => rw [m κ e] at hx; cases hx
  | some n => exact congrArg some (by_contra fun c => h (.inl ⟨κ, n, e, x, hx, fun d => c d.symm⟩)), by_contra fun c => h (.inr c)⟩
theorem host_hall (x : Whole.Move Y) (hx : ∀ κ l c, x ≠ .ask κ l c) (H : Hall Y Proc) :
    Whole.host T a k x { s with hall := H } = (fun e => (e.1, { e.2 with hall := H })) <$> Whole.host T a k x s := by
  cases x with
  | point z => rfl
  | parcel κ i l pc => rfl
  | guess x => rfl
  | ask κ l c => exact absurd rfl (hx κ l c)
  | sign i m => simp only [Whole.host]; split <;> simp only [Functor.map_map, map_pure]
  | enrol keys =>
    simp only [Whole.host, map_pure]
    split
    · split <;> rfl
    · rfl
theorem host_well (ok : Y.Ok) (x : Whole.Move Y) (hx : ∀ κ l c, x ≠ .ask κ l c) (w : Well a s) :
    ∀ e ∈ (Common.fixed (fun _ => ()) (Whole.host T a k x s)).support, Well a e.2 := by
  have done {v : x.Reply × State Y} (hv : Well a v.2) : ∀ e ∈ (Common.fixed (fun _ => ()) (pure v : Play _)).support, Well a e.2 :=
    fun e he => by rw [Fix.pure, PMF.mem_support_pure_iff] at he; exact he ▸ hv
  cases x with
  | point z => exact done w
  | parcel κ i l pc => exact done w
  | guess x => exact done w
  | ask κ l c => exact absurd rfl (hx κ l c)
  | sign i m =>
    rw [Whole.host]; split
    · intro e he
      rw [Fix.map, PMF.mem_support_map_iff] at he
      obtain ⟨_, -, rfl⟩ := he; exact w
    · exact done w
  | enrol keys =>
    refine done ?_
    split
    swap; · exact w
    next c =>
    have n : (⟨.ofNat _ Y.s.n⟩ : Usize).val = Y.s.n := by
      have := ok.size.2
      show Y.s.n % 2 ^ System.Platform.numBits = _
      exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [*] <;> omega)
    obtain ⟨x, ex, hx⟩ := spec_imp_exists (setting_new_spec ⟨.ofNat _ Y.s.n⟩)
    rw [n, if_pos ok.size] at hx
    obtain ⟨x, rfl, hx⟩ := hx
    have U : Under (Y.X (based Y a)) (based Y a) x Y.s := ⟨ok.wide, runs_based ok a, hx⟩
    obtain ⟨res, er, post⟩ := spec_imp_exists ((@lists (based Y a) Y.s (Y.X (based Y a)) x U).1 (arr 61#usize Y.frame) keys)
    rw [ex]
    cases res with
    | Err z => simp only [bind_tc_ok, er, Refine.Nilas.Code.value_ok rfl]; exact w
    | Ok mb =>
      obtain ⟨grp, eg, hg, -⟩ := spec_imp_exists ((groups (based Y a)).1 (X := Y.X (based Y a)) x Y.s mb Y.domain U)
      simp only [Oracle.based_rho, Oracle.based_mat] at hg
      have f := post.1
      simp only [bind_tc_ok, er, eg, map_eq_pure_bind, pure, Refine.Nilas.Code.value_ok rfl]
      rw [newMembers] at f
      split_ifs at f with h1 h2
      obtain ⟨i1, i2⟩ := w.1 c.1
      have e : membersOf grp.members = membersOf mb := hg.members
      refine ⟨nofun, fun grp' c' => ?_⟩
      obtain rfl : grp = grp' := Option.some.inj c'
      refine ⟨by rw [groupOf, e]; exact hg, by rw [groupOf, e, ← Except.ok.inj f]; exact not_not.1 h1, by rw [show s.hall.pool = [] from i1]; simp, fun κ j => ?_⟩
      rw [show s.hall.proc κ j = .idle from i2 κ j]
      exact ⟨trivial, False.elim, nofun⟩
/-- Names stay, and only the session of a request gets one. -/
theorem serve_names (x : Whole.Move Y) : ∀ e ∈ (Common.fixed (fun _ => ()) (serve π T a k x s)).support, ∀ κ',
    (∀ y, s.hall.names κ' = some y → e.2.hall.names κ' = some y) ∧ ((∀ l c, x = .ask κ' l c → c = .hello) → e.2.hall.names κ' = s.hall.names κ') := by
  have done {v : x.Reply × State Y} (hv : v.2.hall = s.hall) : ∀ e ∈ (Common.fixed (fun _ => ()) (pure v : Play _)).support, ∀ κ',
      (∀ y, s.hall.names κ' = some y → e.2.hall.names κ' = some y) ∧ ((∀ l c, x = .ask κ' l c → c = .hello) → e.2.hall.names κ' = s.hall.names κ') :=
    fun e he κ' => by rw [Fix.pure, PMF.mem_support_pure_iff] at he; rw [he, hv]; exact ⟨fun _ h => h, fun _ => rfl⟩
  by_cases hx : ∀ κ l c, x ≠ .ask κ l c
  · intro e he κ'
    rw [show serve π T a k x s = Whole.host T a k x { s with hall := s.hall } by cases x <;> first | rfl | exact absurd rfl (hx _ _ _), host_hall x hx,
      Fix.map, PMF.mem_support_map_iff] at he
    obtain ⟨_, -, rfl⟩ := he
    exact ⟨fun _ h => h, fun _ => rfl⟩
  obtain ⟨κ, l, c, rfl⟩ : ∃ κ l c, x = .ask κ l c := by simpa using hx
  rw [serve]; split
  · split
    · exact done rfl
    · intro e he
      rw [Fix.bind, PMF.mem_support_bind_iff] at he
      obtain ⟨R, -, he⟩ := he
      revert e
      dsimp only
      generalize value _ = v
      rcases v with _ | ⟨p', r⟩
      · exact done rfl
      rw [Option.elim_some, Whole.Frame.closes_eq]; split
      · exact done rfl
      next ad =>
      intro e he κ'
      rw [Fix.map, PMF.mem_support_map_iff] at he
      obtain ⟨_, -, rfl⟩ := he
      dsimp only
      rw [closed_same.2.1]
      exact (names_leave (not_not.1 ad) κ').imp id fun h c => h (or_iff_not_imp_left.2 fun d => c l _ (by rw [not_not.1 d]))
  · exact done rfl
/-- The oracles keep all functions but the hashes, the tables agree where moves read them, and the steps are the same in seated sessions. -/
structure Match (π : Oracles → Oracles) (𝒯 : Seats Y → Y.Table) (π' : Oracles → Oracles) (𝒯' : Seats Y → Y.Table) : Prop where
  rest : ∀ O, Rest (π O) O ∧ Rest (π' O) O
  near : ∀ S κ, S.name κ ≠ none → Near κ (𝒯 S) (𝒯' S)
  free : ∀ S z, ¬ Coded z → 𝒯 S z = 𝒯' S z
  same : ∀ a S κ (g : Group), g.s = Y.s → ∀ (s : State Y) j R x c me seed lasting, S.name κ ≠ none ∨ x = .idle → (Live x → (S.name κ).map .ofFn = some (s.notes κ j).sid) →
    (∀ y ∈ session x, y.sid = (s.notes κ j).sid ∧ y.shape = shapeOf (Y.sh κ)) → (∀ τ u, x = .voter τ u → τ.s = Y.s) →
    (∀ y req columns, x = .opened y → c = .vouch req columns → Wants (𝒯 S) a S κ (s.notes κ j) g y (bytes req.val)) →
    step (π (oraclesFor g (𝒯 S) a s κ j R x c)) g (shapeOf (Y.sh κ)) me seed lasting x c =
      step (π' (oraclesFor g (𝒯' S) a s κ j R x c)) g (shapeOf (Y.sh κ)) me seed lasting x c
theorem match_bytes (ok : Y.Ok) : Match (onto Y b) (read t b) id (read t b) ∧ Match id (read t b) (onto Y b) (read t b) :=
  ⟨⟨fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .refl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ hg s j R x c me seed lasting _ => step_same ok hg s j R x c me seed lasting⟩,
   ⟨fun _ => ⟨.refl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ hg s j R x c me seed lasting _ h1 h2 h3 h4 => (step_same ok hg s j R x c me seed lasting h1 h2 h3 h4).symm⟩⟩
/-- A call returns, and gives the step of the specification. -/
theorem steady_run (ok : Y.Ok) (h : ∀ O, Rest (π O) O) (w : Well a s) (hg : s.group = some grp) (hc : c.Fits) (R : Fresh Y) :
    let g := groupOf Y a grp; let p := s.hall.enter Proc.read .idle .gone κ l c; let O := π (oraclesFor g T a s κ l R p.read c)
    ∃ p' r, value (@run (Y.X O) grp (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) p c) = some (p', r) ∧ p'.Good g ∧
      (p'.read, r) = step O g (shapeOf (Y.sh κ)) (l + 1) (.ofFn R.seed) (bytes (Y.lasting l).val) p.read c := by
  intro g p O
  have re : Rest O Y.O := (h _).trans (for_fixed s l R p.read c).rest
  obtain ⟨h1, h2, -⟩ := w.2 grp hg
  obtain ⟨⟨p', r⟩, e1, e2, e3⟩ := spec_imp_exists (Run.run_spec (X := Y.X O) ⟨ok.wide, Run.runs_of ok re.kemKey re.encaps re.decaps re.keygen re.sign
    re.verify re.score, h1, h2⟩ (Y.sh κ) ⟨.ofNat _ (l.val + 1)⟩ (arr 64#usize R.seed) (Y.lasting l) (well_enter w hg).1 hc)
  rw [me_val ok, show bytes (arr 64#usize R.seed).val = .ofFn R.seed from bytes_arr 64#usize R.seed] at e3
  exact ⟨p', r, Run.value_ok e1, e2, e3⟩
theorem plain_uncoded {z : Point Y.G} (h : ∀ κ sid own pd, form κ sid own pd z = none) : ¬ Coded z := fun c => by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨_, _, e, -⟩ := spot_some e
  rw [h] at e; cases e
theorem host_free (h : ∀ z, ¬ Coded z → T z = t z) {x : Whole.Move Y} (hx : ∀ κ l c, x ≠ .ask κ l c) (o : shut S x = none) :
    Whole.host T a k x s = Whole.host t a k x s := by
  cases x with
  | point z => rw [Whole.host, Whole.host, h z fun c => by rw [shut, if_pos c] at o; cases o]
  | parcel κ i l pc =>
    have e (g) : rootOf g T κ = rootOf g t κ := by
      funext i j n pc; rw [rootOf, rootOf, h (.salt ..) (plain_uncoded fun _ _ _ _ => rfl), h _ (plain_uncoded fun _ _ _ _ => rfl)]
    simp only [Whole.host, e]
  | ask κ l c => exact absurd rfl (hx κ l c)
  | _ => rfl
theorem serve_twin (ok : Y.Ok) (h : Match π 𝒯 π' 𝒯') (tw : Twin s s') (w : Well a s) (w' : Well a s') (hS : Seated (s, S, f)) (x : Whole.Move Y)
    (o : shut S x = none) (cl : Claimed (𝒯 S) a s S x) : Coupled (fun u v => u.1 = v.1 ∧ Twin u.2 v.2 ∧ Well a u.2 ∧ Well a v.2) 1 0
      (Common.fixed (fun _ => ()) (serve π (𝒯 S) a k x s)) (Common.fixed (fun _ => ()) (serve π' (𝒯' S) a k x s')) := by
  by_cases hx : ∀ κ l c, x ≠ .ask κ l c
  · have e (π T) (s : State Y) : serve π T a k x s = Whole.host T a k x s := by cases x <;> first | rfl | exact absurd rfl (hx _ _ _)
    have a1 := host_well (T := 𝒯 S) (k := k) ok x hx w; have a2 := host_well (T := 𝒯 S) (k := k) ok x hx w'
    have same := host_hall (T := 𝒯 S) (a := a) (k := k) (s := s) x hx s.hall
    rw [e, e, ← host_free (h.free S) hx o]
    refine (Top.coupled_support (S := fun u v => u.1 = v.1 ∧ Twin u.2 v.2) ?_).mono (fun u v r => ⟨r.1.1, r.1.2, a1 u r.2.1, a2 v r.2.2⟩) le_rfl le_rfl
    rw [tw.1, host_hall x hx s'.hall, Fix.map]
    conv => arg 4; rw [show Whole.host (𝒯 S) a k x s = _ from same, Fix.map]
    exact ((Coupled.refl _).mono (fun u v e => e ▸ ⟨rfl, rfl, tw.2⟩) le_rfl le_rfl).map
  obtain ⟨κ, l, c, rfl⟩ : ∃ κ l c, x = .ask κ l c := by simpa using hx
  have st : S.name κ ≠ none ∨ c = .hello := by_contra fun d => by rw [shut, if_pos ⟨not_not.1 (not_or.1 d).1, (not_or.1 d).2⟩] at o; cases o
  have cz (g) (s : State Y) (R p' r) : closes g (𝒯' S) a k s κ l c R (s.hall.enter Proc.read .idle .gone κ l c) p' r =
      closes g (𝒯 S) a k s κ l c R (s.hall.enter Proc.read .idle .gone κ l c) p' r := st.elim (fun st => by rw [(h.near S κ st).closes]) fun e => by subst e; rfl
  have gr : s'.group = s.group := by rw [tw.1]
  have nm : s'.hall.names = s.hall.names := congrArg (·.names) tw.2
  cases hg : s.group with
  | none => simp only [serve, gr, hg]; exact Coupled.pure ⟨rfl, tw, w, w'⟩
  | some grp =>
  simp only [serve, gr, hg, cz]
  split
  · exact Coupled.pure ⟨rfl, tw, w, w'⟩
  next hc =>
  rw [Fix.bind, Fix.bind, Fix.sample]
  refine ((Coupled.refl _).bind fun R _ e => e ▸ ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  obtain ⟨p', r, e1, e2, e3⟩ := steady_run (T := 𝒯 S) (κ := κ) (l := l) ok (fun O => (h.rest O).1) w hg (not_not.1 (not_or.1 hc).2) R
  obtain ⟨q', r', f1, f2, f3⟩ := steady_run (T := 𝒯' S) (κ := κ) (l := l) ok (fun O => (h.rest O).2) w' (gr.trans hg) (not_not.1 (not_or.1 hc).2) R
  have rd : (s'.hall.enter Proc.read .idle .gone κ l c).read = (s.hall.enter Proc.read .idle .gone κ l c).read := by rw [enter_view, enter_view, tw.2]
  obtain ⟨gd, dead⟩ := well_enter (κ := κ) (l := l) (c := c) w hg
  obtain ⟨-, -, -, h4⟩ := w.2 grp hg
  have later (d : Live (s.hall.enter Proc.read .idle .gone κ l c).read) : s.hall.enter Proc.read .idle .gone κ l c = s.hall.proc κ l :=
    enter_later (by_contra fun n => dead n d) ..
  have f4 := f3
  rw [rd, show ∀ x, oraclesFor (groupOf Y a grp) (𝒯' S) a s' κ l R x c = oraclesFor (groupOf Y a grp) (𝒯' S) a s κ l R x c from
    fun x => by rw [tw.1]; rfl, ← h.same a S κ _ rfl s l R _ c _ _ _ (st.imp_right fun e => by subst e; rfl) (fun d => hS.1 κ _ ((h4 κ l).2.1 (later d ▸ d)))
      (fun y hy => (h4 κ l).2.2 y (later (by generalize Proc.read _ = z at hy; cases z <;> first | trivial | cases hy) ▸ hy))
      (fun τ u e => by generalize Hall.enter .. = p at gd e; cases p <;> cases e; exact gd.2.1)
      (fun y req columns ex ec => by subst ec; exact cl grp hg y ex), ← e3] at f4
  have f5 := (Prod.mk.inj f4).2
  replace f4 := (Prod.mk.inj f4).1
  subst f5
  have ad : s'.hall.Admits κ c q'.read ↔ s.hall.Admits κ c p'.read := by
    rw [f4]; unfold Hall.Admits; rw [nm]
  simp only [e1, f1, Option.elim_some, Whole.Frame.closes_eq]
  by_cases d : s.hall.Admits κ c p'.read
  · rw [if_neg (not_not.2 d), if_neg (not_not.2 (ad.2 d)), Fix.map, Fix.map]
    have v1 := well_closed (T := 𝒯 S) (R := R) w hg rfl e2 e3 d
    have v2 := well_closed (T := 𝒯 S) (R := R) w' (gr.trans hg) rfl f2 f3 (ad.2 d)
    rw [closed_twin tw rd f4] at v2 ⊢
    refine ((Coupled.refl _).mono (fun u v e => e ▸ ⟨rfl, ⟨rfl, ?_⟩, v1, v2⟩) le_rfl le_rfl).map
    rw [closed_same.2.1, leave_view, leave_view, f4, tw.2]
  · rw [if_pos d, if_pos (mt ad.1 d)]
    refine Coupled.pure ⟨rfl, ⟨?_, tw.2⟩, w, w'⟩
    rw [rd, f4, nm]
    conv_lhs => rw [tw.1]
    rfl
theorem claimed_twin (ok : Y.Ok) (h : Match π 𝒯 π' 𝒯') (tw : Twin s s') {x : Whole.Move Y} (o : shut S x = none) (cl : Claimed (𝒯 S) a s S x) :
    Claimed (𝒯' S) a s' S x := by
  unfold Claimed at cl ⊢
  split
  swap; · trivial
  next κ l req columns =>
  intro grp hg y hy
  have := cl grp (by rw [tw.1] at hg; exact hg) y ((congrArg (·.proc κ l) tw.2).symm.trans hy)
  rw [tw.1]
  exact ((h.near S κ fun c => by rw [shut, if_pos ⟨c, nofun⟩] at o; cases o).wants ok ..).mpr this

/-! ## The whole run -/
/-- The host, with a table and bytes for each state of the seats. -/
def drive (π : Oracles → Oracles) (𝒯 : Seats Y → Y.Table) (B : Seats Y → Spot → Block) (a : Rho × Mat) (k : Pairs Y) : (x : Move Y) → Stage Y → Play (x.Reply × Stage Y)
  | .code x, (s, S, c) => (shut S x).elim ((fun e => (e.1, e.2, S, c ∧ Claimed (𝒯 S) a s S x)) <$> serve π (𝒯 S) a k x s) fun v => pure (v, s, S, c)
  | .seat i n, (s, S, c) => pure ((), s, S.take i n, c)
  | .hash y, (s, S, c) => pure (if ∃ z : Pts Y, place S z.1 = some y then some (B S y) else none, s, S, c)
theorem host_drive : host π t b a k = drive π (read t b) (fun _ => b) a k := funext₂ fun x _ => by cases x <;> rfl
theorem take_keeps {i j n n'} (h : S j = some n') : S.take i n j = some n' := by
  unfold Seats.take; split
  · next c => rw [update_of_ne fun e => by rw [e, c.1] at h; cases h]; exact h
  · exact h
theorem name_keeps {i n n'} (h : S.name κ = some n') : (S.take i n).name κ = some n' := name_some.2 (take_keeps (name_some.1 h))
theorem drive_keeps (x : Move Y) : ∀ e ∈ (Common.fixed (fun _ => ()) (drive π 𝒯 B a k x (s, S, f))).support,
    (Lost (s, S, f) → Lost e.2) ∧ (Marked s S → Marked e.2.1 e.2.2.1) := by
  intro e he
  cases x with
  | seat i n =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 he
    refine ⟨.imp (fun ⟨κ', n', h, r⟩ => ⟨κ', n', name_keeps h, r⟩) id, fun m κ' h => m κ' ?_⟩
    cases e : S.name κ' with
    | none => rfl
    | some n' => cases (name_keeps e).symm.trans h
  | hash y => obtain rfl := (PMF.mem_support_pure_iff ..).1 he; exact ⟨id, id⟩
  | code x =>
    rw [drive] at he
    cases hs : shut S x <;> rw [hs] at he
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 he; exact ⟨id, id⟩
    rw [Option.elim_none, Fix.map, PMF.mem_support_map_iff] at he
    obtain ⟨u, hu, rfl⟩ := he
    have := serve_names x u hu
    refine ⟨.imp (fun ⟨κ, n, h, y, hy, ne⟩ => ⟨κ, n, h, y, (this κ).1 y hy, ne⟩) fun c d => c d.1, fun m κ h => ((this κ).2 fun l c e => by_contra fun d => ?_).trans (m κ h)⟩
    rw [e, shut, if_pos ⟨h, d⟩] at hs; cases hs
theorem lost_run {α : Type} (p : Prog (Move Y) Move.Reply α) {e : Stage Y} (h : Lost e) :
    ∀ e' ∈ (Common.fixed (fun _ => ()) (p.serve (drive π 𝒯 B a k) e)).support, Lost e'.2 := by
  induction p using Prog.induction_do generalizing e with
  | hp v => intro r hr; rw [serve_pure, Fix.pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | hs β l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b h r hb
  | hc y f ih =>
    intro r hr
    rw [serve_seq, serve_call, Fix.bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ih _ ((drive_keeps y b hb).1 h) r hr
theorem twin_run (ok : Y.Ok) (h : Match π 𝒯 π' 𝒯') {α : Type} (p : Prog (Move Y) Move.Reply α) {s s' S f f'}
    (tw : Twin s s') (w : Well a s) (w' : Well a s') (m : Marked s S) (hf : f → f') :
    Coupled (fun u v => Lost u.2 ∨ u.1 = v.1 ∧ Twin u.2.1 v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ (u.2.2.2 → v.2.2.2)) 1 0
      (Common.fixed (fun _ => ()) (p.serve (drive π 𝒯 B a k) (s, S, f))) (Common.fixed (fun _ => ()) (p.serve (drive π' 𝒯' B a k) (s', S, f'))) := by
  induction p using Prog.induction_do generalizing s s' S f f' with
  | hp v => exact Coupled.pure (.inr ⟨rfl, tw, rfl, hf⟩)
  | hs β l f ih => exact ((Coupled.refl l).bind fun b _ e => e ▸ ih b tw w w' m hf).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  | hc y p ih =>
    by_cases hs : Lost (s, S, f)
    · exact Top.coupled_left _ fun x hx _ => .inl (lost_run _ hs x hx)
    have step : Coupled (fun u v => Lost u.2 ∨ u.1 = v.1 ∧ Twin u.2.1 v.2.1 ∧ Well a u.2.1 ∧ Well a v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ (u.2.2.2 → v.2.2.2)) 1 0
        (Common.fixed (fun _ => ()) (drive π 𝒯 B a k y (s, S, f))) (Common.fixed (fun _ => ()) (drive π' 𝒯' B a k y (s', S, f'))) := by
      cases y with
      | seat κ n => exact Coupled.pure (.inr ⟨rfl, tw, w, w', rfl, hf⟩)
      | hash y => exact Coupled.pure (.inr ⟨rfl, tw, w, w', rfl, hf⟩)
      | code x =>
        rw [drive, drive]
        cases o : shut S x
        swap; · exact Coupled.pure (.inr ⟨rfl, tw, w, w', rfl, hf⟩)
        rw [Option.elim_none, Option.elim_none, Fix.map, Fix.map]
        by_cases cl : Claimed (𝒯 S) a s S x
        · exact ((serve_twin ok h tw w w' (seated_of m hs) x o cl).mono (fun _ _ r => .inr ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, rfl,
            fun d => ⟨hf d.1, claimed_twin ok h tw o cl⟩⟩) le_rfl le_rfl).map
        · exact (Top.coupled_left _ fun _ _ _ => .inl (.inr fun d => cl d.2)).map
    rw [serve_seq, serve_call, serve_seq, serve_call, Fix.bind, Fix.bind]
    refine ((Top.coupled_support step).bind fun u v r => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
    obtain ⟨u1, u2, u3, u4⟩ := u; obtain ⟨v1, v2, v3, v4⟩ := v
    obtain ⟨r | ⟨rfl, r1, r2, r3, rfl, r4⟩, hu, -⟩ := r
    · exact Top.coupled_left _ fun x hx _ => .inl (lost_run _ r x hx)
    · exact ih _ r1 r2 r3 ((drive_keeps y _ hu).2 m) r4
/-- The chance of an event for one matrix and one list of keys. -/
def odds (π : Oracles → Oracles) (𝒯 : Seats Y → Y.Table) (B : Seats Y → Spot → Block) (t : Y.Table) (A : Adversary Y) (E : Prop × Prop × Prop → Prop) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean (each Y.s.n fun _ => Y.keygen) fun k =>
    mean (Common.fixed (fun _ => ()) ((A (a, fun i => (k i).1)).serve (drive π 𝒯 B a k) (.start, fun _ => none, True))) fun e =>
      ind (E (Forged t a e.1 e.2.1, ¬ e.2.1.sound, Seated e.2))
theorem game_odds (A : Adversary Y) (E) : Common.fixed (fun _ => ()) (E <$> game π t b A) True = odds π (read t b) (fun _ => b) t A E := by
  simp only [← mean_ind_true, game, Fix.bind, Fix.map, Fix.sample, Fix.pure, Fix.each, mean_bind, mean_map, mean_pure, host_drive, odds]
theorem odds_twin (ok : Y.Ok) (h : Match π 𝒯 π' 𝒯') (A : Adversary Y) {E : Prop × Prop × Prop → Prop} (hE : ∀ e, E e → e.2.2) : odds π 𝒯 B t A E ≤ odds π' 𝒯' B t A E := by
  refine mean_mono _ fun a _ => mean_mono _ fun k _ => ?_
  have w : Well a (.start : State Y) := ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, nofun⟩
  refine (twin_run ok h _ ⟨rfl, rfl⟩ w w (fun _ _ => rfl) id _ _ (fun _ => ind_le_one _) fun u v r => ?_).trans (by rw [one_mul, add_zero])
  by_cases c : Seated u.2
  swap; · rw [ind_neg fun d => c (hE _ d)]; exact zero_le
  rcases r with r | ⟨e, tw, e', f⟩
  · exact absurd c (not_seated r)
  have nm : v.2.1.hall.names = u.2.1.hall.names := congrArg (·.names) tw.2
  have d : Seated v.2 := ⟨by rw [nm, ← e']; exact c.1, f c.2⟩
  simp only [c, d, ← e]
  rw [tw.1]; exact le_rfl

end Refine.Freshet.Whole.Raw
