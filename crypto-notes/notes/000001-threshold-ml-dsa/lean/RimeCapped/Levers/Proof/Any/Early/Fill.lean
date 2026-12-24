import RimeCapped.Levers.Proof.Any.Early.Hosts
/-! # The early box is the host with hidden cells, and the late box is the host on public states -/
noncomputable section
namespace RimeCapped.Levers.Any.Early
open Classical Finset Function Common Levers.Row Any.Box
open RimeCapped.Early (pmf_map pmf_pure)
open RimeCapped.Any (veiled lawWith_abs_inv)
variable {G : Sharing} {S : Source G} (A : Mat) (s : Box.State S) (v : Spot G → Hid G)

theorem asked_fill (n : Name G) (c : Challenge) : asked (fill S (s, v)) n c = asked s n c := rfl
theorem ready_fill (n : Name G) (c : Challenge) (I : G.ρ.Places) :
    ready (fill S (s, v)) n c I = (ready s n c I).map fun y => (put (v (cell n)) y.1, y.2) := by
  rcases h : s.armed n with _ | x
  · simp [ready, fill, h]
  by_cases e : x.arm.c = c
  · simp only [ready, fill, h, Option.map_some, Option.filter_some, put, e, decide_true, if_true, Option.bind_some, Option.map_map]; rfl
  · simp [ready, fill, h, Option.filter_some, put, e]
theorem shows_fill (u : Entry G) : shows (fill S (s, v)) u = shows s u := by
  unfold shows
  congr 1; funext m
  rcases h : s.armed m with _ | x <;> simp only [fill, h] <;> rfl
theorem leader_fill (u : Entry G) : leader (fill S (s, v)) u = (leader s u).map fun y => (y.1, put (v (cell y.1)) y.2.1, y.2.2) := by
  unfold leader
  rcases u.lead with _ | m
  · rfl
  rcases h : s.armed m with _ | x
  · simp [fill, h]
  rcases h' : s.entries m with _ | x <;> simp [fill, h, h']
theorem fill_armed {m : Name G} (h : m.2 < G.ρ.Qa) (o : Option (Armed G)) (b : Hid G) :
    (fun n => (update s.armed m o n).map (put (update v (cell m) b (cell n)))) = update (fill S (s, v)).armed m (o.map (put b)) := by
  funext n
  by_cases e : n = m
  · subst e; simp
  · simp [e, cell_ne h e, fill]
theorem afterDraw_fill {i : Party G} (h : (s.books i).att < G.ρ.Qa) (ℓ : ℕ) (arm : Option (Arm G))
    (r : Option (G.ρ.Index × Pair)) : afterDraw (fill S (s, v)) i ℓ arm r =
      fill S (afterDraw s i ℓ arm (r.map fun r => (r.1, 0)), update v (cell (i, (s.books i).att)) ((r.map (·.2)).getD 0, none)) := by
  simp only [fill, afterDraw, Box.State.mk.injEq, true_and, and_true]
  rw [fill_armed s v h]
  rcases r with _ | r <;> rcases arm with _ | x <;> exact ⟨rfl, rfl⟩
theorem afterRespond_fill (n : Name G) (c : Challenge) (u : Entry G) (I : G.ρ.Places) (z : Option (Armed G × Pair)) :
    afterRespond (fill S (s, v)) n c u I (z.map fun y => (put (v (cell n)) y.1, y.2)) = fill S (afterRespond s n c u I z, v) := by
  rcases z with _ | ⟨x, z⟩
  · rfl
  simp only [fill, afterRespond, Box.State.mk.injEq, true_and, Option.map_some, Option.elim_some]
  refine ⟨funext fun m => ?_, rfl⟩
  by_cases e : m = n
  · subst e; simp [put]
  · simp [e]
theorem armed_of_ready {n : Name G} {c : Challenge} {I : G.ρ.Places} {y : Armed G × Vec 6 ℤ} (h : ready s n c I = some y) :
    s.armed n = some y.1 ∧ s.kept n y.1.arm I = some y.2 := by
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  exact ⟨(Option.filter_eq_some_iff.1 h1).1, h3⟩

/-- The cells of the late box. -/
def blank (G : Sharing) : Spot G → Hid G := fun _ => (0, none)
theorem answer_late (x : Call G) : ((late S A x s).map (fin S x s)).map (fun r => (r.1, fill S (r.2, blank G))) =
    Box.answer false S A x (fill S (s, blank G)) := by
  rw [PMF.map_comp]
  cases x with
  | books => exact PMF.pure_map _ _
  | slot | close =>
    simp only [late, Box.answer, pmf_pure, PMF.pure_map, comp_def, fin]
    split_ifs <;> first | rfl | contradiction
  | draw i ℓ arm =>
    rw [answer_draw]
    by_cases c : May s i ℓ arm
    · rw [if_pos (show May (fill S (s, blank G)) i ℓ arm from c)]
      rw [show (arm.filter fun _ => false) = none by cases arm <;> rfl]
      simp only [late, fin, if_pos c, comp_def, pmf_map, PMF.map_comp, Option.elim_none, afterDraw_fill s _ c.1.1]
      refine congrArg (PMF.map · _) (funext fun k => ?_)
      rw [show (((some (k, (0 : Pair))).map (·.2)).getD 0, none) = blank G (cell (i, (s.books i).att)) from rfl, update_eq_self]; rfl
    · rw [if_neg (show ¬ May (fill S (s, blank G)) i ℓ arm from c)]
      simp only [late, fin, if_neg c, comp_def, pmf_pure, PMF.pure_map]
  | refine n I =>
    rw [answer_refine, show unrefined (fill S (s, blank G)) n = unrefined s n from rfl]
    simp only [late, fin, comp_def]
    rcases unrefined s n with _ | u
    · exact PMF.pure_map _ _
    have : (u.lead.bind (fill S (s, blank G)).armed).bind (·.plan) = none := by
      rcases u.lead with _ | m
      · rfl
      rcases h : s.armed m with _ | x <;> simp [fill, h, put, blank]
    simp [this, pmf_pure, pmf_map]; rfl
  | respond n c =>
    rw [answer_respond, asked_fill]
    simp only [late, fin, comp_def]
    rcases asked s n c with _ | a
    · exact PMF.pure_map _ _
    simp only [Option.elim_some, ready_fill]
    rcases h : ready s n c a.2 with _ | y
    · simp only [Option.elim_none, Option.map_none, pmf_pure, pmf_map, PMF.pure_map, Option.bind_fun_none]
      rw [← shows_fill _ (blank G)]; rfl
    · simp only [Option.elim_some, Option.map_some, pmf_map, PMF.map_comp, comp_def, (armed_of_ready s h).1, Option.bind_some]
      refine congrArg (PMF.map · _) (funext fun z => ?_)
      rw [← shows_fill (afterRespond s ..) (blank G), ← afterRespond_fill]; rfl

theorem early_refine (t : Tidy S s) (n : Name G) (I : G.ρ.Places) :
    (veiled (touch S) (obs S A) (fin S) (.refine n I) (s, v)).map (fun r => (r.1, fill S r.2)) =
      Box.answer true S A (.refine n I) (fill S (s, v)) := by
  rw [answer_refine, show unrefined (fill S (s, v)) n = unrefined s n from rfl, veiled, PMF.map_comp]
  simp only [obs, fin]
  rcases hu : unrefined s n with _ | u
  · simp [pmf_pure, PMF.pure_map]
  have ht : touch S (.refine n I) s = u.lead.bind cell := by rw [touch, (Option.filter_eq_some_iff.1 hu).1]; rfl
  have second (b : Hid G) : (u.lead.bind (fill S (s, update v (u.lead.bind cell) b)).armed).bind (·.plan) = (u.lead.bind s.armed).bind fun _ => b.2 := by
    rcases u.lead with _ | m
    · rfl
    rcases h : s.armed m with _ | x <;> simp [fill, h, put]
  simp only [elim_some]
  rw [PMF.map_bind, ht, leader_fill]
  symm
  refine (congrArg (PMF.bind · _) (a₂ := (planned S s u I (v (u.lead.bind cell))).map fun b => fill S (s, update v (u.lead.bind cell) b)) ?_).trans ?_
  · rw [planned]
    rcases hl : leader s u with _ | ⟨m, x, w⟩
    · simp [pmf_pure, PMF.pure_map]
    obtain ⟨h1, h2⟩ : u.lead = some m ∧ s.armed m = some x := by
      simp only [leader, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨_, h1, _, h2, _, -, rfl, rfl, -⟩ := hl
      exact ⟨h1, h2⟩
    rw [h1, Option.bind_some]
    by_cases c : (v (cell m)).2 = none
    · simp only [Option.map_some, Option.filter_some, put, c, true_and, decide_true, if_true, elim_some, pmf_map, PMF.map_comp, comp_def]
      refine congrArg (PMF.map · _) (funext fun o => ?_)
      have := fill_armed s v (t m x h2) (some x) ((v (cell m)).1, some (planOf m x.arm I o))
      rw [← h2, update_eq_self, h2] at this
      simp only [fill, this]; rfl
    · simp [put, c, pmf_pure, PMF.pure_map, Option.filter_some]
  · rw [PMF.bind_map]
    congr; funext b
    simp only [comp_def, second, outcome, pmf_map, PMF.map_comp]; rfl
theorem answer_early (x : Call G) (u : Box.State S × (Spot G → Hid G)) (t : Tidy S u.1) :
    (veiled (touch S) (obs S A) (fin S) x u).map (fun r => (r.1, fill S r.2)) = Box.answer true S A x (fill S u) := by
  obtain ⟨s, v⟩ := u
  cases x with
  | books => simp [veiled, obs, Box.answer, fin, pmf_pure, PMF.pure_map, fill]
  | slot | close =>
    simp only [veiled, obs, Box.answer, fin, pmf_pure, PMF.pure_map, update_eq_self]
    split_ifs <;> first | rfl | contradiction
  | draw i ℓ arm =>
    rw [answer_draw, veiled, PMF.map_comp]
    by_cases c : May s i ℓ arm
    · rw [if_pos (show May (fill S (s, v)) i ℓ arm from c), RimeCapped.Early.filter_true]
      simp only [obs, fin, if_pos c, touch, comp_def, afterDraw_fill s v c.1.1]
      rcases arm with _ | x
      · simp only [Option.elim_none, pmf_map, PMF.map_comp, comp_def]; rfl
      · simp only [Option.elim_some, RimeCapped.Early.shown, pmf_map, PMF.map_comp, comp_def]
        exact congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)
    · rw [if_neg (show ¬ May (fill S (s, v)) i ℓ arm from c)]
      simp only [obs, fin, if_neg c, comp_def, pmf_pure, PMF.pure_map, update_eq_self]
  | refine n I => exact early_refine A s v t n I
  | respond n c =>
    rw [answer_respond, asked_fill, veiled, PMF.map_comp]
    simp only [obs, fin, pmf_pure, PMF.pure_map, comp_def, update_eq_self]
    rcases asked s n c with _ | a
    · rfl
    simp only [Option.elim_some, ready_fill, Option.bind_some]
    rcases h : ready s n c a.2 with _ | y
    · simp only [Option.elim_none, Option.map_none, pmf_map, PMF.pure_map, Option.bind_fun_none]
      rw [← shows_fill _ v]; rfl
    · simp only [Option.elim_some, Option.map_some, pmf_map, PMF.pure_map, (armed_of_ready s h).1, Option.bind_some, if_true]
      rw [← shows_fill _ v, ← afterRespond_fill]; rfl

theorem lawWith_early {α : Type} (p : Prog (Call G) Call.Reply α) (t : Tidy S s) :
    (lawWith (veiled (touch S) (obs S A) (fin S)) p (s, v)).map Prod.fst = (lawWith (Box.answer true S A) p (fill S (s, v))).map Prod.fst :=
  lawWith_abs_inv (fill S) (Inv := fun u => Tidy S u.1) (answer_early A) (fun x u h r hr => by
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact tidy_fin S x u.1 h a.1) p t
theorem lawWith_late {α : Type} (p : Prog (Call G) Call.Reply α) :
    (lawWith (fun x t => (late S A x t).map (fin S x t)) p s).map Prod.fst =
      (lawWith (Box.answer false S A) p (fill S (s, blank G))).map Prod.fst :=
  lawWith_abs_inv (fun s => fill S (s, blank G)) (Inv := fun _ => True) (fun x s _ => answer_late A s x) (fun _ _ _ _ _ => trivial) p trivial
end RimeCapped.Levers.Any.Early
