import MoulinMajority.Sealed.Adaptive.Keys.Witness
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Still
import MoulinMajority.Sealed.Adaptive.Proof.WorldSteps
import MoulinMajority.Sealed.Witness.Eval
/-! # What a fall shows -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Still)
variable {G : Setup} {α β : Type} {W : Gear G} {o : Tables G} {i : Party G}

/-! ## Steps draw nothing -/
theorem still_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (u : Still p)
    (v : ∀ x s, Still (h x s)) (s : σ) : Still (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact .ret _
  | draw q k ih => exact u.1.elim
  | ask x k ih => exact Still.bind (p := h x s) (v x s) fun y => ih y.1 ⟨u.1 _⟩ _
theorem still_key (spare j h) : Still (keyOf W i spare j h) := by
  cases h
  exacts [.ret _, ⟨fun _ _ _ _ => trivial⟩]
theorem still_real (spare hedge) (x : Wish G) : Still (x.real W i spare hedge) := by
  cases x with
  | old κ x =>
    exact Still.bind ⟨noDraw_mapM (fun j => ((still_key spare j (κ j)).map _).1) _⟩ fun _ => Still.via ⟨noDraw_real ..⟩ fun _ => ⟨fun _ => trivial⟩
  | flow j h rid out => exact (still_key spare j h).bind fun _ => by cases out <;> exact ⟨fun _ _ => trivial⟩
  | cts => exact ⟨fun _ => trivial⟩
  | send | wide => exact ⟨fun _ _ _ _ => trivial⟩
theorem still_use (x b) : Still (Purse.use W i x b) := by
  rcases x with z | _ | _
  exacts [⟨fun _ => trivial⟩, .ret _, .ret _]
theorem still_running (s x) : Still (running W i s x) := (still_serve ((still_desk i W s.2 x).via (still_real _ _)) still_use _).map _
theorem noDraw_rerun (s l) : NoDraw (rerun W i s l) := by
  unfold rerun; generalize ((s.1, { s.2 with made := [] }), ({} : Desk G)) = d
  induction l generalizing d with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact noDraw_bind ((still_running ..).map _).1 ih

/-! ## One step at a table -/
variable (W o i) in
/-- Code of machine i at the table, from the purse b. -/
def usedBy (p : Real G α) (b : Purse G) : α × Purse G := eval o (p.serve (Purse.use W i) b)
theorem usedBy_bind (p : Real G α) (f : α → Real G β) (b) : usedBy W o i (p >>= f) b = usedBy W o i (f (usedBy W o i p b).1) (usedBy W o i p b).2 := by
  unfold usedBy; exact (congrArg _ (Prog.serve_bind ..)).trans (eval_bind ..)
/-- The purse keeps its seed, its list of keys and its secrets. -/
theorem usedBy_keeps (p : Real G α) (b) : (usedBy W o i p b).2.seed = b.seed ∧ (usedBy W o i p b).2.pk = b.pk ∧ b.made ⊆ (usedBy W o i p b).2.made := by
  induction p generalizing b with
  | ret a => exact ⟨rfl, rfl, fun _ => id⟩
  | draw q k ih => exact ih _ b
  | ask x k ih =>
    rcases x with z | ⟨j, m⟩ | _
    · exact ih _ b
    · obtain ⟨a, c, d⟩ := ih (encaps W (b.pk j) m).1 { b with made := b.made ++ [((j, (encaps W (b.pk j) m).1), (encaps W (b.pk j) m).2)] }
      exact ⟨a, c, fun _ u => d (List.mem_append_left _ u)⟩
    · exact ih _ b
theorem usedBy_leaves {P : α → Prop} {p : Acts G α} (h : Leaves P p) (spare hedge b) : P (usedBy W o i (p.via (Wish.real W i spare hedge)) b).1 := by
  induction p generalizing b with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _) b
  | ask x k ih =>
    rw [show (Prog.ask x k).via (Wish.real W i spare hedge) = x.real W i spare hedge >>= fun y => (k y).via (Wish.real W i spare hedge) from rfl, usedBy_bind]
    exact ih _ (h _) _
theorem usedBy_sends (spare hedge u t) (l : List (Party G)) (b : Purse G) : let y (j) := encaps W (b.pk j) (coinsAt o hedge u t i j)
    usedBy W o i ((l.mapM fun j => wish (.send u t j)).via (Wish.real W i spare hedge)) b =
      (l.map fun j => (y j).1, { b with made := b.made ++ l.map fun j => ((j, (y j).1), (y j).2) }) := by
  induction l generalizing b with
  | nil => exact Prod.ext rfl (by simp; rfl)
  | cons j l ih =>
    intro y
    rw [List.mapM_cons, Hop.via_bind, usedBy_bind,
      show usedBy W o i ((wish (.send u t j)).via (Wish.real W i spare hedge)) b = ((y j).1, { b with made := b.made ++ [((j, (y j).1), (y j).2)] }) from rfl,
      Hop.via_bind, usedBy_bind, ih]
    exact Prod.ext rfl (by simp [y]; rfl)
variable (W o i) in
/-- The step of machine i in the state s. -/
def stepOf (s : Store G × Desk G) (x : Command (types G Unit) ⊕ Order G) : Said G × Store G × Desk G := eval o (running W i s x)
theorem stepOf_eq (s x) : stepOf W o i s x = let y := usedBy W o i ((s.2.step W i x).via (Wish.real W i s.1.1.1 s.1.1.2)) s.1.2
    (y.1.1, (s.1.1, y.2), y.1.2) := eval_map ..
theorem leaves_then {Q : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
/-- A step keeps each record, and records each share that it stores. -/
theorem step_records (d : Desk G) (x) : Leaves (fun y => d.records ⊆ y.2.records ∧ ∀ key ∈ y.1.stored, ∃ r ∈ y.2.records, r.1 = key) (d.step W i x) := by
  have idle : Leaves (fun y : Said G × Desk G => d.records ⊆ y.2.records ∧ ∀ key ∈ y.1.stored, ∃ r ∈ y.2.records, r.1 = key) (pure ({}, d) : Acts G _) :=
    ⟨fun _ => id, nofun⟩
  unfold Desk.step
  split
  · exact ⟨fun _ => id, nofun⟩
  · exact idle
  · split
    · split_ifs
      exacts [leaves_then _ fun _ => leaves_then _ fun _ => ⟨fun _ => id, nofun⟩, idle]
    · exact idle
  · exact ⟨by split_ifs <;> exact fun _ => id, nofun⟩
  · split
    swap; · exact idle
    refine leaves_then _ fun y => ?_
    split
    swap; · exact idle
    rename_i z
    refine ⟨fun _ => List.mem_append_left _, fun key u => ?_⟩
    obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 u
    exact ⟨r, List.mem_append_right _ (Option.mem_toList.2 e), rfl⟩
/-- The ciphertexts of a start, with their secrets. -/
theorem step_start (s : Store G × Desk G) (p t u) : let y := stepOf W o i s (.inr (.start p t u))
    ∀ c ∈ ((mates i t).sort (· ≤ ·)).zip y.1.cts, ∃ k, encaps W (s.1.2.pk c.1) (coinsAt o s.1.1.2 u t i c.1) = (c.2, k) ∧ (c, k) ∈ y.2.1.2.made := by
  rw [stepOf_eq, Desk.step]
  split
  swap; · simp [usedBy, Prog.via, Prog.serve, Pure.pure]
  split_ifs
  swap; · simp [usedBy, Prog.via, Prog.serve, Pure.pure]
  rename_i z _ _
  have e : (usedBy W o i ((wish (.old z.2 (.nonce u))).via (Wish.real W i s.1.1.1 s.1.1.2)) s.1.2).2 = s.1.2 := rfl
  rw [Hop.via_bind, usedBy_bind, e, Hop.via_bind, usedBy_bind, usedBy_sends]
  intro y c m
  replace m : c ∈ ((mates i t).sort (· ≤ ·)).zip (((mates i t).sort (· ≤ ·)).map fun j => (encaps W (s.1.2.pk j) (coinsAt o s.1.1.2 u t i j)).1) := m
  rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map] at m
  obtain ⟨j, mj, rfl⟩ := List.mem_map.1 m
  exact ⟨_, rfl, List.mem_append_right _ (List.mem_map.2 ⟨j, mj, rfl⟩)⟩
theorem fixed_link (bad) (p : Prog (Oracle G) (Oracle.Ans G) α) (z : (layered W).Shared) :
    fixed o ((onOracles p).serve ((layered W).link bad i) z) = (fixed o p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_step {g : Config (layered W)} {run x} : fixed o ((model W).answer (.step i run x) g) = .pure
    (if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then (some ((stepOf W o i (g.state i) x).1, []),
      ⟨g.log.add (.step i run x (stepOf W o i (g.state i) x).1 []), update g.state i (stepOf W o i (g.state i) x).2, g.shared⟩) else (none, g)) := by
  split_ifs with h
  · rw [Model.answer, if_pos ⟨h.1, trivial, h.2⟩, fixed_bind]
    show (PMF.bind (PMF.bind (PMF.pure ()) _) _) = _
    rw [PMF.pure_bind]
    show (PMF.bind (PMF.pure ()) _) = _
    rw [PMF.pure_bind, fixed_bind, fixed_link, fixed_map, fixed_eval o (still_running ..).1, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    exact congrArg PMF.pure (by unfold stepOf; congr; exact Subsingleton.elim ..)
  · rw [Model.answer, if_neg fun u => h ⟨u.1, u.2.2⟩]; rfl
theorem fall_answer {g : Config (layered W)} (h : ¬ g.log.Corrupt i) :
    (model W).answer (.corrupt i) g = pure (some (g.state i), { g with log := g.log.add (.corrupt i) }) := by rw [Model.answer, if_pos ⟨trivial, h⟩]
/-- A property that steps and falls keep holds on each path. -/
theorem kept_path {I : Config (layered W) → Prop} (fall : ∀ g i, I g → I { g with log := g.log.add (.corrupt i) })
    (step : ∀ g i run x, I g → I ⟨g.log.add (.step i run x (stepOf W o i (g.state i) x).1 []), update g.state i (stepOf W o i (g.state i) x).2, g.shared⟩)
    (p : Net W α) : ∀ g, I g → ∀ y ∈ outcomes o p g, I y.2 := by
  induction p with
  | ret a => intro g h y m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro g h y m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b g h y m
  | ask x k ih =>
    intro g h y m
    have m : y ∈ (fixed o ((model W).answer x g >>= fun r => (k r.1).serve (model W).answer r.2)).support := m
    rw [fixed_bind] at m
    obtain ⟨r, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine ih r.1 r.2 ?_ y m
    cases x with
    | oracle z => cases (PMF.mem_support_pure_iff ..).1 u; exact h
    | ideal c x =>
      rw [Model.answer] at u
      split_ifs at u <;> cases (PMF.mem_support_pure_iff ..).1 u <;> exact h
    | corrupt i =>
      cases (PMF.mem_support_pure_iff ..).1 u
      split_ifs; exacts [fall g i h, h]
    | step i run x =>
      rw [fixed_step] at u
      cases (PMF.mem_support_pure_iff ..).1 u
      split_ifs; exacts [step g i run x h, h]
/-- Each play starts from an opening state. -/
theorem play_opening {A : Threshold.Adversary (layered W) α} {y} : y ∈ (fixed o ((model W).play ∅ A)).support ↔
    ∃ K h x, y ∈ outcomes o (A (([], ()), fun _ => none)) (opening W K h x) := by
  rw [Model.play, fixed_bind, PMF.mem_support_bind_iff]
  refine ⟨fun ⟨z, ms, m⟩ => ?_, fun ⟨K, h, x, m⟩ => ⟨(([], ()), (opening W K h x).state, (opening W K h x).shared), ?_, by rw [toList_empty]; exact m⟩⟩
  · obtain ⟨K, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    obtain ⟨h, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    obtain ⟨x, -, ms⟩ := (PMF.mem_support_bind_iff ..).1 ms
    cases (PMF.mem_support_pure_iff ..).1 ms
    rw [toList_empty] at m
    exact ⟨K, h, x, m⟩
  · exact (PMF.mem_support_bind_iff ..).2 ⟨K, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨h, PMF.mem_support_uniformOfFintype _,
      (PMF.mem_support_bind_iff ..).2 ⟨x, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩

variable (o) in
/-- What holds of machine i on each path. -/
structure Shows (g : Config (layered W)) (i : Party G) : Prop where
  key : g.shared i = (W.K.gen (g.state i).1.2.seed).1 ∧ (g.state i).1.2.pk = g.shared
  again : eval o (rerun W i (g.state i).1 (inputs g.log i)) = g.state i
  coins : ∀ run p t u z n, .step i run (.inr (.start p t u)) z n ∈ g.log.events → ∀ c ∈ ((mates i t).sort (· ≤ ·)).zip z.cts,
    ∃ k, encaps W (g.shared c.1) (coinsAt o (g.state i).1.1.2 u t i c.1) = (c.2, k) ∧ (c, k) ∈ (g.state i).1.2.made
  shares : ∀ run x z n, .step i run x z n ∈ g.log.events → ∀ key ∈ z.stored, ∃ r ∈ (g.state i).2.records, r.1 = key
theorem Shows.step {g : Config (layered W)} {j run x} (h : Shows o g j) :
    Shows o ⟨g.log.add (.step i run x (stepOf W o i (g.state i) x).1 []), update g.state i (stepOf W o i (g.state i) x).2, g.shared⟩ j := by
  by_cases u : j = i
  swap
  · have e : inputs (g.log.add (.step i run x (stepOf W o i (g.state i) x).1 [])) j = inputs g.log j := by simp [inputs, Log.add, Ne.symm u]
    have old {run' x' z n} (m : Event.step j run' x' z n ∈ (g.log.add (.step i run x (stepOf W o i (g.state i) x).1 [])).events) : .step j run' x' z n ∈ g.log.events :=
      (List.mem_cons.1 m).resolve_left fun v => u (by injection v)
    exact ⟨by dsimp only; rw [update_of_ne u]; exact h.key, by dsimp only; rw [e, update_of_ne u]; exact h.again,
      fun _ _ _ _ _ _ m => by dsimp only; rw [update_of_ne u]; exact h.coins _ _ _ _ _ _ (old m),
      fun _ _ _ _ m => by dsimp only; rw [update_of_ne u]; exact h.shares _ _ _ _ (old m)⟩
  subst u
  have e : inputs (g.log.add (.step j run x (stepOf W o j (g.state j) x).1 [])) j = inputs g.log j ++ [x] := by simp [inputs, Log.add]
  obtain ⟨sd, pk, md⟩ := usedBy_keeps (W := W) (o := o) (i := j) (((g.state j).2.step W j x).via (Wish.real W j (g.state j).1.1.1 (g.state j).1.1.2)) (g.state j).1.2
  obtain ⟨rc, st⟩ := usedBy_leaves (W := W) (o := o) (i := j) (step_records (W := W) (i := j) (g.state j).2 x) (g.state j).1.1.1 (g.state j).1.1.2 (g.state j).1.2
  have sd : (stepOf W o j (g.state j) x).2.1.2.seed = (g.state j).1.2.seed := by rw [stepOf_eq]; exact sd
  have pk : (stepOf W o j (g.state j) x).2.1.2.pk = (g.state j).1.2.pk := by rw [stepOf_eq]; exact pk
  have md : (g.state j).1.2.made ⊆ (stepOf W o j (g.state j) x).2.1.2.made := by rw [stepOf_eq]; exact md
  have fx : (stepOf W o j (g.state j) x).2.1.1 = (g.state j).1.1 := by rw [stepOf_eq]
  have rc : (g.state j).2.records ⊆ (stepOf W o j (g.state j) x).2.2.records := by rw [stepOf_eq]; exact rc
  have st : ∀ key ∈ (stepOf W o j (g.state j) x).1.stored, ∃ r ∈ (stepOf W o j (g.state j) x).2.2.records, r.1 = key := by rw [stepOf_eq]; exact st
  refine ⟨?_, ?_, fun run' p t u z n m c mc => ?_, fun run' x' z n m key mk => ?_⟩ <;> dsimp only <;> rw [update_self]
  · rw [sd, pk]; exact h.key
  · have := h.again
    rw [rerun] at this
    rw [e, rerun, List.foldlM_append, eval_bind, fx]
    dsimp only at this ⊢
    rw [sd, pk, this]
    simp only [List.foldlM_cons, List.foldlM_nil, eval_bind, eval_map, eval_pure]; rfl
  · rw [fx]
    rcases List.mem_cons.1 m with v | m
    · cases v; rw [← h.key.2]; exact step_start _ p t u c mc
    · obtain ⟨k, a, b⟩ := h.coins _ _ _ _ _ _ m c mc; exact ⟨k, a, md b⟩
  · rcases List.mem_cons.1 m with v | m
    · cases v; exact st key mk
    · obtain ⟨r, a, b⟩ := h.shares _ _ _ _ m key mk; exact ⟨r, rc a, b⟩
theorem shows_path {p : Net W α} {K h x y} (m : y ∈ outcomes o p (opening W K h x)) (i) : Shows o y.2 i :=
  kept_path (I := fun g => ∀ i, Shows o g i) (fun g j u i => ⟨(u i).key, by simpa [inputs, Log.add] using (u i).again,
      fun _ _ _ _ _ _ m => (u i).coins _ _ _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun), fun _ _ _ _ m => (u i).shares _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun)⟩)
    (fun _ _ _ _ u i => (u i).step) p _ (fun _ => ⟨⟨rfl, rfl⟩, rfl, fun _ _ _ _ _ _ m => absurd m List.not_mem_nil, fun _ _ _ _ m => absurd m List.not_mem_nil⟩) y m i
theorem fallShows : FallShows := fun G W => ⟨fun _ _ => fall_answer, fun g i h => ⟨fun run x => by rw [Model.answer, if_neg fun u => u.1 h], fun _ _ u => u.1 h⟩, fun α o A y m i => by
  obtain ⟨K, h, x, m⟩ := play_opening.1 m
  have s := shows_path m i
  exact ⟨s.key, by rw [fixed_eval o (noDraw_rerun ..), s.again], s.coins, s.shares⟩⟩
end MoulinMajority.Adaptive.Sealed.Keys.Witness
