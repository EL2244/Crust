import Refine.Nunatak.Proof.Whole.Sem
/-! # The engine's state when a name is given, a run begins or a run gets its request -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 RState)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest)

variable {Y : Scene} {z : Z} {M : Names} {link : Bytes → Bytes} {st : MState} {rq : Request} {p q : Party} {B : Books}
  {x : nunatak.party.Party}

/-- z' has the runs of z at their places, but for one run of p that waits and has no name, which may get its request; it may
have one more run of p that waits, and more names. -/
structure Opens (p : Party) (z z' : Z) : Prop where
  fixed : z'.kept = z.kept ∧ z'.dropped = z.dropped ∧ z'.index = z.index ∧ z'.settled = z.settled
  names : ∀ y ∈ z.names, y ∈ z'.names
  keep : ∀ i : ℕ, ∀ r ∈ z.runs[i]?, z'.runs[i]? = some r ∨ r.party = p ∧ r.sid = none ∧ Waits r
  back : ∀ r ∈ z'.runs, r ∈ z.runs ∨ r.party = p ∧ Waits r
theorem Opens.mem {z' : Z} (o : Opens p z z') {r : ERun} (h : r ∈ z.runs) (s : r.sid ≠ none) : r ∈ z'.runs := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  exact (o.keep i r hi).elim List.mem_of_getElem? fun y => absurd y.2.1 s
theorem Opens.done {z' : Z} (o : Opens p z z') {sid} : Done z' q sid ↔ Done z q sid :=
  ⟨fun ⟨r, h, a, b, c⟩ => (o.back r h).elim (⟨r, ·, a, b, c⟩) fun y => absurd (y.2.2.1 ▸ c) (by simp),
    fun ⟨r, h, a, b, c⟩ => ⟨r, o.mem h (by simp [b]), a, b, c⟩⟩
theorem Opens.full {z' : Z} (o : Opens p z z') (h : ∀ r ∈ z.runs, Full r) : ∀ r ∈ z'.runs, Full r := fun r hr =>
  (o.back r hr).elim (h r) fun y => by
    unfold Full; rw [y.2.1]; simp [mineN, theirsN, Nunatak.Engine.Inputs.halvesOf, Ended]
theorem Opens.ground {z' : Z} (o : Opens p z z') (h : Ground Y z M link st)
    (old : ∀ r ∈ z'.runs, r ∉ z.runs → ∀ i : ℕ, ∀ y ∈ r.plan.old[i]?, y.1 ∈ z.settled ∧
      ∃ n ∈ st.nonces[M.nonce (b64Bytes y.1, y.2.val)]?, n.roles = r.plan.roles ∧ n.g = r.gOld (r.plan.fresh + i)) :
    Ground Y z' M link st := by
  obtain ⟨a, -, c, d⟩ := o.fixed
  refine ⟨h.listed, d ▸ h.settled, by simpa only [RState.indexOf, c] using h.index, fun sid hs => ?_,
    fun r hr rq' e sid s hs part => ?_, by simpa only [a, d] using h.kept, fun r hr => ?_⟩
  · obtain ⟨rq', u, v⟩ := h.seeds sid (d ▸ hs); exact ⟨rq', o.names _ u, v⟩
  · rcases o.back r hr with u | u
    · exact h.agrees r u rq' e sid s (d ▸ hs) part
    · rw [u.2.1] at part; cases part
  · rw [d]; exact if u : r ∈ z.runs then h.old r u else old r hr u
theorem Opens.runs {z' : Z} (o : Opens p z z') (h : Runs Y z) (g : ∀ sid ∈ z.settled, ∃ rq, (rq, sid) ∈ z.names)
    (new : ∀ r ∈ z'.runs, r ∉ z.runs → (r.party = r.plan.roles (roleOf r.me) ∧ Honest Y.c r.party ∧ r.plan.Ok) ∧
      (∀ sid ∈ r.sid, ∃ rq ∈ r.request, (rq, sid) ∈ z'.names) ∧ ∀ y ∈ r.plan.old, Done z r.party y.1)
    (own : (z'.runs.map (·.own)).Nodup)
    (names : (∀ y ∈ z'.names, y.2 = Y.T.1 (.sid y.1)) ∧ ∀ a ∈ z'.names, ∀ b ∈ z'.names, a.2 = b.2 → a.1 = b.1) : Runs Y z' := by
  obtain ⟨a, b, -, d⟩ := o.fixed
  refine ⟨fun r hr => if u : r ∈ z.runs then h.honest r u else (new r hr u).1, own, fun r hr sid s => ?_, names,
    fun r hr sid s c t => ?_, fun r hr e => ?_, fun y hy s i c => ?_,
    fun r hr => (o.back r hr).elim (h.parts r) fun u => by rw [u.2.1]; nofun,
    ⟨fun y hy => o.done.2 (h.delivered.1 y (a ▸ hy)),
    fun r hr y hy => o.done.2 (if u : r ∈ z.runs then h.delivered.2.1 r u y hy else (new r hr u).2.2 y hy),
    fun y hy => o.done.2 (h.delivered.2.2 y (b ▸ hy))⟩,
    fun r hr => (o.back r hr).elim (h.parted r) fun u t => by rw [u.2.1] at t; exact absurd rfl t⟩
  · by_cases u : r ∈ z.runs
    · obtain ⟨rq', e, v⟩ := h.named r u sid s; exact ⟨rq', e, o.names _ v⟩
    · exact (new r hr u).2.1 sid s
  · rcases o.back r hr with u | u
    · obtain ⟨r', v, w, rest⟩ := h.faithful r u sid s c t; exact ⟨r', o.mem v (by simp [w]), w, rest⟩
    · rw [u.2.1] at t; exact absurd rfl t
  · rcases o.back r hr with u | u
    · rw [d]; exact h.done r u e
    · rw [u.2.2.1] at e; cases e
  · obtain ⟨rq', v⟩ := g y.2 (d ▸ s)
    obtain rfl : rq' = y.1 := names.2 _ (o.names _ v) y hy rfl
    obtain ⟨r, w, e₁, e₂, e₃⟩ := h.served _ v (d ▸ s) i c
    exact ⟨r, o.mem w (by simp [e₂]), e₁, e₂, e₃⟩
theorem Opens.atStage {z' : Z} (o : Opens p z z') (d : q ≠ p) {w s} (h : AtStage Y q x z w s) : AtStage Y q x z' w s := by
  have k {i : ℕ} {r : ERun} (e : r ∈ z.runs[i]?) (a : r.party = q) : r ∈ z'.runs[i]? :=
    (o.keep i r e).resolve_right fun y => d (a.symm.trans y.1)
  unfold AtStage at *
  split at h
  · trivial
  · obtain ⟨a, b, c, r, e, f⟩ := h; exact ⟨a, b, c, r, k e f.1, f⟩
  · obtain ⟨a, b, c, r, e, f⟩ := h; exact ⟨a, b, c, r, k e f.1, f⟩
  · obtain ⟨a, b, c, c', r, e, f⟩ := h; exact ⟨a, b, c, c', r, k e f.1, f⟩
  · obtain ⟨a, b, c, r, e, f⟩ := h; exact ⟨a, b, c, r, k e f.1, f⟩
  · exact h.elim
/-- All of Placed but the stage, for any party and books that keep the names seen and kept and spend or keep the nonces. -/
theorem Opens.placed {z' : Z} (o : Opens p z z') (h : Placed Y q x B z) (coded : Injective b64Bytes) {x' B'}
    (stage : AtStage Y q x' z' x'.preparing (B'.stage q)) (seen : x'.seen = x.seen ∧ B'.seen q = B.seen q)
    (kept : B'.notes.kept = B.notes.kept)
    (nonces : ∀ m' ∈ (B'.notes.party q).nonces, m'.spent = false → m' ∈ (B.notes.party q).nonces) : Placed Y q x' B' z' := by
  obtain ⟨a, b, -, -⟩ := o.fixed
  refine ⟨stage, by rw [seen.1, seen.2]; exact h.seen, fun r hr e sid s => ⟨fun t => ?_, ?_⟩, fun y hy e => ?_,
    fun m hm s => by simpa only [a, b] using h.takes m (nonces m hm s) s⟩
  · rcases o.back r hr with u | u
    · exact seen.2 ▸ (h.runs r u e sid s).1 t
    · rw [u.2.1] at t; exact absurd rfl t
  · rw [kept]
    refine ⟨fun y => ?_, fun y => ?_⟩
    · obtain ⟨sid', -, v, w⟩ := h.kept _ y rfl
      obtain rfl := coded v
      exact o.done.2 w
    · obtain ⟨r', u, v, w, t⟩ := (o.done (q := q)).1 y
      exact (h.runs r' u v sid w).2.2 ⟨r', u, v, w, t⟩
  · obtain ⟨sid, u, v, w⟩ := h.kept y (kept ▸ hy) e
    exact ⟨sid, seen.2 ▸ u, v, o.done.2 w⟩

/-! ## The three changes -/

theorem Opens.refl (p) (z : Z) : Opens p z z := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => id, fun _ _ => .inl, fun _ => .inl⟩
theorem opens_name (p) (z : Z) (rq sd) : Opens p z (withName z rq sd) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => List.mem_append_left _, fun _ _ => .inl, fun _ => .inl⟩
theorem names_grow (h : Runs Y z) (u : Unclashed z rq (Y.name' rq)) :
    (∀ y ∈ z.names ++ [(rq, Y.name' rq)], y.2 = Y.T.1 (.sid y.1)) ∧
      ∀ a ∈ z.names ++ [(rq, Y.name' rq)], ∀ b ∈ z.names ++ [(rq, Y.name' rq)], a.2 = b.2 → a.1 = b.1 := by
  simp only [List.mem_append, List.mem_singleton]
  refine ⟨fun y hy => hy.elim (h.names.1 y) fun e => e ▸ rfl, fun a ha b hb e => ?_⟩
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  exacts [h.names.2 a ha b hb e, u a ha e, (u b hb e.symm).symm, rfl]
theorem Ground.named (h : Ground Y z M link st) : ∀ sid ∈ z.settled, ∃ rq, (rq, sid) ∈ z.names := fun sid s =>
  (h.seeds sid s).imp fun _ y => y.1
theorem name_runs (g : Ground Y z M link st) (h : Runs Y z) (u : Unclashed z rq (Y.name' rq)) :
    Ground Y (withName z rq (Y.name' rq)) M link st ∧ Runs Y (withName z rq (Y.name' rq)) :=
  ⟨(opens_name 0 z ..).ground g fun _ a b => absurd a b,
    (opens_name 0 z ..).runs h g.named (fun _ a b => absurd a b) h.own (names_grow h u)⟩
theorem opens_push {r : ERun} (a : r.party = p) (w : Waits r) (l) :
    Opens p z { z with names := z.names ++ l, runs := z.runs ++ [r] } :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => List.mem_append_left _,
    fun i _ e => .inl (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e),
    fun r' e => (List.mem_append.1 e).imp id fun y => by obtain rfl : r' = r := by simpa using y
                                                         exact ⟨a, w⟩⟩
/-- A new run on a plan that its party takes. -/
theorem push_runs (g : Ground Y z M link st) (h : Runs Y z) {r : ERun} {l} (w : Waits r)
    (role : r.party = r.plan.roles (roleOf r.me) ∧ Honest Y.c r.party) (takes : z.takes r.party r.plan)
    (old : r.gOld = z.gOf r.party r.plan) (own : ∀ r' ∈ z.runs, r'.own ≠ r.own)
    (named : ∀ sid ∈ r.sid, ∃ rq ∈ r.request, (rq, sid) ∈ z.names ++ l)
    (names : (∀ y ∈ z.names ++ l, y.2 = Y.T.1 (.sid y.1)) ∧ ∀ a ∈ z.names ++ l, ∀ b ∈ z.names ++ l, a.2 = b.2 → a.1 = b.1) :
    let z' : Z := { z with names := z.names ++ l, runs := z.runs ++ [r] }
    Ground Y z' M link st ∧ Runs Y z' := by
  have o := opens_push (z := z) rfl w l
  have one {r' : ERun} (a : r' ∈ z.runs ++ [r]) (b : r' ∉ z.runs) : r' = r := by simpa [b] using a
  refine ⟨o.ground g fun r' a b i y hy => ?_, o.runs h g.named (fun r' a b => ?_) ?_ names⟩
  · obtain rfl := one a b
    obtain ⟨⟨γ, k⟩, -⟩ := takes.2 y (List.mem_of_getElem? hy)
    obtain ⟨s, n, hn, e₁, e₂⟩ := g.kept _ k
    refine ⟨s, n, hn, e₁, ?_⟩
    have at' : r'.plan.oldAt (r'.plan.fresh + i) = some y := by
      simpa [Nunatak.Engine.Plan.oldAt] using hy
    rw [old, RState.gOf, at']
    cases f : z.kept.find? fun k => k.1 = r'.party ∧ k.2.1 = y.1 ∧ k.2.2.1 = y.2.val with
    | none => exact absurd (List.find?_eq_none.1 f _ k) (by simp)
    | some k' =>
      obtain ⟨-, b₁, b₂⟩ : k'.1 = r'.party ∧ k'.2.1 = y.1 ∧ k'.2.2.1 = y.2.val := by simpa using List.find?_some f
      obtain ⟨-, n', hn', -, e⟩ := g.kept _ (List.mem_of_find?_eq_some f)
      rw [b₁, b₂, Option.mem_def.1 hn] at hn'
      cases hn'; simp only [f, Option.map_some, Option.getD_some]; exact e
  · obtain rfl := one a b
    refine ⟨⟨role.1, role.2, takes.1⟩, named, fun y hy => ?_⟩
    obtain ⟨⟨γ, k⟩, -⟩ := takes.2 y hy
    exact h.delivered.1 _ k
  · simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨h.own, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨r', u, rfl⟩ := List.mem_map.1 ha
    exact own r' u (e.trans (by simpa using hb))
theorem opens_adopt {i : ℕ} {r : ERun} (e : z.runs[i]? = some r) (a : r.party = p) (s : r.sid = none) (w : Waits r) (o sd rq) :
    Opens p z ((withName z rq sd).setRun i { r with other := o, sid := some sd }) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => List.mem_append_left _, fun j r' e' => ?_, fun r' e' => ?_⟩
  · by_cases d : i = j
    · subst d; obtain rfl : r = r' := Option.some.inj (e.symm.trans e'); exact .inr ⟨a, s, w⟩
    · exact .inl (by simpa [RState.setRun, withName, List.getElem?_set, d] using e')
  · exact (List.mem_or_eq_of_mem_set e').imp id fun y => by rw [y]; exact ⟨a, w⟩
/-- The run of E₁ gets its request. -/
theorem adopt_runs (g : Ground Y z M link st) (h : Runs Y z) {i : ℕ} {r : ERun} (e : z.runs[i]? = some r) (me : r.me = 0)
    (s : r.sid = none) (w : Waits r) (n₂ : B32) (u : Unclashed z ⟨r.plan, r.own, n₂⟩ (Y.name' ⟨r.plan, r.own, n₂⟩)) :
    let rq : Request := ⟨r.plan, r.own, n₂⟩
    let z' := (withName z rq (Y.name' rq)).setRun i { r with other := some n₂, sid := some (Y.name' rq) }
    Ground Y z' M link st ∧ Runs Y z' := by
  intro rq z'
  have o : Opens r.party z z' := opens_adopt e rfl s w ..
  have m := List.mem_of_getElem? e
  have one {r' : ERun} (a : r' ∈ z'.runs) (b : r' ∉ z.runs) : r' = { r with other := some n₂, sid := some (Y.name' rq) } :=
    (List.mem_or_eq_of_mem_set a).resolve_left b
  refine ⟨o.ground g fun r' a b => ?_, o.runs h g.named (fun r' a b => ?_) ?_ (names_grow h u)⟩
  · obtain rfl := one a b; exact g.old r m
  · obtain rfl := one a b
    refine ⟨h.honest r m, fun sid y => ⟨rq, by simp [Nunatak.Engine.Run.request, me, rq], ?_⟩, h.delivered.2.1 r m⟩
    obtain rfl : Y.name' rq = sid := Option.some.inj y
    exact List.mem_append_right _ (by simp)
  · have : z'.runs.map (·.own) = z.runs.map (·.own) := by
      refine List.ext_getElem? fun j => ?_
      simp only [z', RState.setRun, withName, List.getElem?_map, List.getElem?_set]
      split
      · rename_i d; subst d; rw [e, if_pos (List.getElem?_eq_some_iff.1 e).1]; rfl
      · rfl
    rw [this]; exact h.own

end Refine.Nunatak.Whole
