import Refine.Yedoma.Proof.Pool.PassesBind
import Refine.Yedoma.Statement.Rules
/-! # What a pool holds after a pass -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List Pool
open yedoma.profile (Kind)
variable {α : Type} {p : Profile} {P : Pool} {o : Order} {made : Outputs}

theorem mem_named {g : Tag} {first : ℕ} {s : State} {l : List (Option α)} {z : Held α} :
    z ∈ named g first s l ↔ ∃ i x, l[i]? = some (some x) ∧ z = ⟨⟨g, first + i⟩, x, s⟩ := by
  simp only [named, mem_filterMap, mem_reverse, Prod.exists, mk_mem_zipIdx_iff_getElem?, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, i, e, x, ex, ez⟩ => ⟨i, x, ex ▸ e, ez.symm⟩, fun ⟨i, x, e, ez⟩ => ⟨_, i, e, x, rfl, ez.symm⟩⟩
theorem named_length (g : Tag) (first : ℕ) (s : State) (l : List (Option α)) : (named g first s l).length ≤ l.length :=
  (length_filterMap_le ..).trans (by simp)
theorem zipIdx_apart (l : List α) : l.zipIdx.Pairwise fun a b => a.2 ≠ b.2 := by
  rw [← pairwise_map (R := (· ≠ ·)) (f := Prod.snd), zipIdx_map_snd]; exact nodup_range'
theorem named_nodup (g : Tag) (first : ℕ) (s : State) (l : List (Option α)) : ((named g first s l).map (·.name)).Nodup := by
  rw [Nodup, pairwise_map, named, pairwise_filterMap, pairwise_reverse]
  refine (zipIdx_apart l).imp fun {a b} ne x hx y hy e => ne ?_
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hy
  simp at e; omega

/-- The parts before the attempts bind. -/
noncomputable def held (P : Pool) (o : Order) (made : Outputs) : List (Held Part) :=
  P.parts ++ named made.digest 0 .locked made.kept ++ named made.digest (o.index .Fresh 0) .locked made.fresh
noncomputable def job (o : Order) (g : Tag) (i : ℕ) (a : Named × Named) (low : Option Low) : Job :=
  ⟨⟨g, o.index .Low i⟩, o.nameOf g (a.1, .Kept), o.nameOf g (a.2, .Fresh), low⟩
noncomputable def jobs (o : Order) (made : Outputs) : List Job :=
  (made.attempts.zip o.attempts).zipIdx.reverse.map fun x => job o made.digest x.2 x.1.2 x.1.1

theorem mem_held {z : Held Part} : z ∈ held P o made ↔ z ∈ P.parts ∨
    (∃ i x, made.kept[i]? = some (some x) ∧ z = ⟨⟨made.digest, i⟩, x, .locked⟩) ∨
    ∃ i x, made.fresh[i]? = some (some x) ∧ z = ⟨⟨made.digest, o.kept.length + i⟩, x, .locked⟩ := by
  simp [held, mem_named, Order.index]
theorem mem_jobs {j : Job} : j ∈ jobs o made ↔
    ∃ i a low, o.attempts[i]? = some a ∧ made.attempts[i]? = some low ∧ j = job o made.digest i a low := by
  simp only [jobs, mem_map, mem_reverse, Prod.exists, mk_mem_zipIdx_iff_getElem?, getElem?_zip_eq_some]
  exact ⟨fun ⟨low, _, _, i, ⟨e, e'⟩, ej⟩ => ⟨i, _, _, low, e', e, ej.symm⟩,
    fun ⟨i, _, _, low, e, e', ej⟩ => ⟨low, _, _, i, ⟨e', e⟩, ej.symm⟩⟩
theorem mem_named_of {i : ℕ} {a : Named × Named} (e : o.attempts[i]? = some a) : (a.1, Kind.Kept) ∈ o.named ∧ (a.2, Kind.Fresh) ∈ o.named := by
  simp only [Order.named, mem_flatMap]
  exact ⟨⟨a, mem_of_getElem? e, by simp⟩, a, mem_of_getElem? e, by simp⟩
theorem mem_carried {x : Name} {k : Kind} : (x, k) ∈ o.carried ↔ (Named.carried x, k) ∈ o.named := by
  simp only [Order.carried, mem_filterMap]
  refine ⟨fun ⟨⟨y, k'⟩, hy, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  cases y <;> simp at e
  rwa [← e.1, ← e.2]
theorem named_kind {x : Named × Kind} (h : x ∈ o.named) : x.2 = .Kept ∨ x.2 = .Fresh := by
  simp only [Order.named, mem_flatMap, mem_cons, not_mem_nil, or_false] at h
  obtain ⟨_, _, rfl | rfl⟩ := h <;> simp
/-- Two places of the list of attempts name different parts. -/
theorem named_apart (f : o.Formed) {i i' : ℕ} {a a' : Named × Named} (e : o.attempts[i]? = some a) (e' : o.attempts[i']? = some a')
    (same : a.1 = a'.1 ∨ a.2 = a'.2) : i = i' := by
  have pw := pairwise_iff_getElem.1 (nodup_flatMap.1 f.once.1).2
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 e'
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | lt <;> have := pw _ _ ‹_› ‹_› lt <;> rcases same with s | s <;>
    simp [Function.onFun, s] at this

section
variable (m : P.MayPass p o made)
include m
theorem new_part {x : Held Part} (h : x ∈ P.parts) : x.name.batch ≠ made.digest := m.new _ (by simp; exact .inl ⟨x, h, rfl⟩)
theorem new_gate {x : Held Gate} (h : x ∈ P.gates) : x.name.batch ≠ made.digest := m.new _ (by simp; exact .inr (.inl ⟨x, h, rfl⟩))
theorem new_attempt {a : Attempt} (h : a ∈ P.attempts) : a.name.batch ≠ made.digest ∧ a.kept.batch ≠ made.digest :=
  ⟨m.new _ (by simp; exact .inr (.inr (.inl ⟨a, h, .inl rfl⟩))), m.new _ (by simp; exact .inr (.inr (.inl ⟨a, h, .inr rfl⟩)))⟩
theorem new_carried {x : Name} {k : Kind} (h : (Named.carried x, k) ∈ o.named) : x.batch ≠ made.digest :=
  m.new _ (mem_append_right _ (mem_map.2 ⟨_, mem_carried.2 h, rfl⟩))
theorem kept_range {i : ℕ} (h : (Named.new i, Kind.Kept) ∈ o.named) : i < o.kept.length := by simpa [Order.news] using m.formed.range _ h
theorem fresh_range {i : ℕ} (h : (Named.new i, Kind.Fresh) ∈ o.named) : i < o.fresh.length := by simpa [Order.news] using m.formed.range _ h
theorem nameOf_inj {x y : Named × Kind} (hx : x ∈ o.named) (hy : y ∈ o.named) (e : o.nameOf made.digest x = o.nameOf made.digest y) :
    x = y := by
  obtain ⟨x, k⟩ := x
  obtain ⟨y, k'⟩ := y
  cases x <;> cases y <;> simp only [Order.nameOf] at e
  · rcases named_kind hx with rfl | rfl <;> rcases named_kind hy with rfl | rfl <;> simp [Order.index] at e
    · rw [e]
    · have := kept_range m hx; omega
    · have := kept_range m hy; omega
    · rw [e]
  · exact absurd (congrArg Name.batch e).symm (new_carried m hy)
  · exact absurd (congrArg Name.batch e) (new_carried m hx)
  · have := same_of_name m.formed.once.2 (mem_carried.2 hx) (mem_carried.2 hy) e
    simp at this; simp [this]
theorem held_nodup (s : P.Sound p) : ((held P o made).map (·.name)).Nodup := by
  simp only [held, map_append, nodup_append, s.names.1, named_nodup, true_and, mem_map, mem_append, mem_named]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨_, ⟨i, y, -, rfl⟩, rfl⟩ e
    exact new_part m hx (congrArg Name.batch e)
  · rintro _ (⟨x, hx, rfl⟩ | ⟨_, ⟨i, y, hi, rfl⟩, rfl⟩) _ ⟨_, ⟨i', y', -, rfl⟩, rfl⟩ e
    · exact new_part m hx (congrArg Name.batch e)
    · have := (List.getElem?_eq_some_iff.1 hi).1
      have := m.counts.1
      simp [Order.index] at e; omega
/-- A held part under a name that the order lists is locked and has the listed kind. -/
theorem held_named {x : Named × Kind} (hx : x ∈ o.named) {z : Held Part} (hz : z ∈ held P o made) (e : z.name = o.nameOf made.digest x) :
    z.state = .locked ∧ z.item.kind = x.2 := by
  obtain ⟨x, k⟩ := x
  rcases mem_held.1 hz with h | ⟨i, y, hi, rfl⟩ | ⟨i, y, hi, rfl⟩ <;> cases x <;> simp only [Order.nameOf] at e
  · exact absurd (congrArg Name.batch e) (new_part m h)
  · exact (m.locked _ (mem_carried.2 hx)).2 z h e
  · refine ⟨rfl, ?_⟩
    have := (List.getElem?_eq_some_iff.1 hi).1
    have := m.counts.1
    rcases named_kind hx with rfl | rfl
    · exact (m.shapes.1 y (mem_of_getElem? hi)).2
    · simp [Order.index] at e; omega
  · exact absurd (congrArg Name.batch e).symm (new_carried m hx)
  · refine ⟨rfl, ?_⟩
    rcases named_kind hx with rfl | rfl
    · have := kept_range m hx; simp [Order.index] at e; omega
    · exact (m.shapes.2.1 y (mem_of_getElem? hi)).2
  · exact absurd (congrArg Name.batch e).symm (new_carried m hx)
theorem held_there {x : Named} {k : Kind} (hx : (x, k) ∈ o.named) :
    (∃ z ∈ held P o made, z.name = o.nameOf made.digest (x, k)) ↔ P.There (if k = .Kept then made.kept else made.fresh) x := by
  cases x with
  | new i =>
    simp only [Order.nameOf, There]
    constructor
    · rintro ⟨z, hz, e⟩
      have k' := (held_named m hx hz e).2
      rcases mem_held.1 hz with h | ⟨j, y, hj, rfl⟩ | ⟨j, y, hj, rfl⟩
      · exact absurd (congrArg Name.batch e) (new_part m h)
      · obtain rfl : Kind.Kept = k := (m.shapes.1 y (mem_of_getElem? hj)).2.symm.trans k'
        simp [Order.index] at e; exact ⟨y, by simpa [← e] using hj⟩
      · obtain rfl : Kind.Fresh = k := (m.shapes.2.1 y (mem_of_getElem? hj)).2.symm.trans k'
        simp [Order.index] at e; exact ⟨y, by simpa [← e] using hj⟩
    · rintro ⟨y, hy⟩
      rcases named_kind hx with rfl | rfl
      · exact ⟨_, mem_held.2 (.inr (.inl ⟨i, y, by simpa using hy, rfl⟩)), rfl⟩
      · exact ⟨_, mem_held.2 (.inr (.inr ⟨i, y, by simpa using hy, rfl⟩)), rfl⟩
  | carried y =>
    simp only [Order.nameOf, There]
    refine ⟨fun ⟨z, hz, e⟩ => ?_, fun ⟨z, hz, e⟩ => ⟨z, mem_held.2 (.inl hz), e⟩⟩
    rcases mem_held.1 hz with h | ⟨j, _, _, rfl⟩ | ⟨j, _, _, rfl⟩
    · exact ⟨z, h, e⟩
    all_goals exact absurd (congrArg Name.batch e).symm (new_carried m hx)
theorem goes_iff {Q : Pool} (q : Q.parts = held P o made) {i : ℕ} {a low} (e : o.attempts[i]? = some a) (e' : made.attempts[i]? = some low) :
    (job o made.digest i a low).Goes Q ↔ P.Binds o made i := by
  simp only [Job.Goes, job, q, held_there m (mem_named_of e).1, held_there m (mem_named_of e).2, Binds, e, e', Option.ne_none_iff_exists']
  simp
theorem has_low {i : ℕ} {a} (e : o.attempts[i]? = some a) : ∃ low, made.attempts[i]? = some low :=
  ⟨_, List.getElem?_eq_getElem (m.counts.2.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
end

/-- The names of the parts K and F of an attempt, and of attempt i. -/
noncomputable abbrev keptName (o : Order) (made : Outputs) (a : Named × Named) : Name := o.nameOf made.digest (a.1, .Kept)
noncomputable abbrev freshName (o : Order) (made : Outputs) (a : Named × Named) : Name := o.nameOf made.digest (a.2, .Fresh)
abbrev lowName (o : Order) (made : Outputs) (i : ℕ) : Name := ⟨made.digest, o.index .Low i⟩

/-- The members of a pool after a pass. -/
structure Passed (P : Pool) (o : Order) (made : Outputs) (R : Pool) : Prop where
  names : (R.parts.map (·.name)).Nodup ∧ (R.attempts.map (·.name)).Nodup
  parts : ∀ z ∈ R.parts, ∃ x ∈ held P o made, (∀ a ∈ o.attempts, x.name ≠ freshName o made a) ∧ z.name = x.name ∧ z.item = x.item ∧
    ((∃ i a, o.attempts[i]? = some a ∧ P.Binds o made i ∧ keptName o made a = x.name ∧ z.state = .bound (lowName o made i)) ∨
      (∀ i a, o.attempts[i]? = some a → P.Binds o made i → keptName o made a ≠ x.name) ∧
        z.state = if x.state = .locked then .free else x.state)
  stays : ∀ x ∈ held P o made, (∀ a ∈ o.attempts, x.name ≠ freshName o made a) → ∃ z ∈ R.parts, z.name = x.name
  attempts : ∀ a, a ∈ R.attempts ↔ a ∈ P.attempts ∨ ∃ i c l, o.attempts[i]? = some c ∧ P.Binds o made i ∧
    made.attempts[i]? = some (some l) ∧ ∃ f ∈ held P o made, f.name = freshName o made c ∧
      a = ⟨lowName o made i, l, keptName o made c, f.item, false⟩
  gates : R.gates = P.gates ++ named made.digest (o.gate 0) .free (made.gates.map some)
  rest : R.broken = P.broken ∧ R.parts.length ≤ (held P o made).length ∧ R.attempts.length ≤ P.attempts.length + o.attempts.length

theorem passed (s : P.Sound p) (m : P.MayPass p o made) : Passed P o made (P.pass o made) := by
  let Q : Pool := { P with gates := P.gates ++ named made.digest (o.gate 0) .free (made.gates.map some), parts := held P o made }
  let R := (jobs o made).foldl Job.run Q
  have e : P.pass o made = ⟨release (· = .locked) R.parts, R.gates, R.attempts, R.broken⟩ := by
    simp only [R, jobs, foldl_map]; rfl
  have go := fun {i a low} => goes_iff m (Q := Q) rfl (i := i) (a := a) (low := low)
  have b : Bound Q R (jobs o made) := by
    refine bind_all _ Q (held_nodup m s) (fun j hj c => ?_) ?_ fun j hj x hx c => ?_
    · obtain ⟨i, a, low, ha, -, rfl⟩ := mem_jobs.1 hj
      simpa using nameOf_inj m (mem_named_of ha).1 (mem_named_of ha).2 c
    · rw [jobs, pairwise_map, pairwise_reverse]
      refine (zipIdx_apart _).imp_of_mem fun {x y} hx hy ne => ?_
      have hx := (getElem?_zip_eq_some.1 (mk_mem_zipIdx_iff_getElem?.1 hx)).2
      have hy := (getElem?_zip_eq_some.1 (mk_mem_zipIdx_iff_getElem?.1 hy)).2
      refine ⟨fun c => ne (named_apart m.formed hx hy (.inl ?_)), fun c => ?_, fun c => ?_, fun c => ne (named_apart m.formed hx hy (.inr ?_))⟩
      · simpa using nameOf_inj m (mem_named_of hx).1 (mem_named_of hy).1 c.symm
      · simpa using nameOf_inj m (mem_named_of hy).1 (mem_named_of hx).2 c
      · simpa using nameOf_inj m (mem_named_of hy).2 (mem_named_of hx).1 c
      · simpa using nameOf_inj m (mem_named_of hx).2 (mem_named_of hy).2 c.symm
    · obtain ⟨i, a, low, ha, -, rfl⟩ := mem_jobs.1 hj
      exact (held_named m (mem_named_of ha).1 hx c).1
  have off : ∀ y : Name, (∀ j ∈ jobs o made, y ≠ j.fresh) ↔ ∀ a ∈ o.attempts, y ≠ freshName o made a := fun y => by
    refine ⟨fun h a ha => ?_, fun h j hj => ?_⟩
    · obtain ⟨i, ha⟩ := mem_iff_getElem?.1 ha
      obtain ⟨low, hl⟩ := has_low m ha
      exact h _ (mem_jobs.2 ⟨i, a, low, ha, hl, rfl⟩)
    · obtain ⟨i, a, low, ha, -, rfl⟩ := mem_jobs.1 hj
      exact h a (mem_of_getElem? ha)
  obtain ⟨l, sl, el⟩ := b.tags
  rw [e]
  refine ⟨⟨by simpa using b.names, ?_⟩, fun z hz => ?_, fun x hx h => ?_, fun a => ?_, b.rest.1, b.rest.2.1, by simpa using b.rest.2.2, ?_⟩
  · rw [el]
    refine nodup_append.2 ⟨s.names.2.2, Nodup.sublist sl ?_, fun y hy z hz c => ?_⟩
    · rw [jobs, map_map, Nodup, pairwise_map, pairwise_reverse]
      exact (zipIdx_apart _).imp fun ne c => ne (by simpa [job, Order.index] using c.symm)
    · obtain ⟨a, ha, rfl⟩ := mem_map.1 hy
      obtain ⟨j, hj, rfl⟩ := mem_map.1 (sl.subset hz)
      obtain ⟨i, _, _, -, -, rfl⟩ := mem_jobs.1 hj
      exact (new_attempt m ha).1 (congrArg Name.batch c)
  · obtain ⟨w, hw, rfl⟩ := (mem_release (p := (· = .locked)) (l := R.parts)).1 hz
    obtain ⟨x, hx, f, n, t, c⟩ := b.parts w hw
    refine ⟨x, hx, (off _).1 f, n, t, ?_⟩
    rcases c with ⟨j, hj, g, k, st⟩ | ⟨g, st⟩
    · obtain ⟨i, a, low, ha, hl, rfl⟩ := mem_jobs.1 hj
      exact .inl ⟨i, a, ha, (go ha hl).1 g, k, by simp [st, job]⟩
    · refine .inr ⟨fun i a ha g' => ?_, by simp [st]⟩
      obtain ⟨low, hl⟩ := has_low m ha
      exact g _ (mem_jobs.2 ⟨i, a, low, ha, hl, rfl⟩) ((go ha hl).2 g')
  · obtain ⟨z, hz, n⟩ := b.stays x hx ((off _).2 h)
    exact ⟨_, (mem_release (p := (· = .locked)) (l := R.parts)).2 ⟨z, hz, rfl⟩, by exact n⟩
  · rw [b.attempts]
    refine or_congr_right ⟨fun ⟨j, hj, g, l, hl, f⟩ => ?_, fun ⟨i, c, l, hc, g, hl, f⟩ => ?_⟩
    · obtain ⟨i, c, low, hc, hl', rfl⟩ := mem_jobs.1 hj
      exact ⟨i, c, l, hc, (go hc hl').1 g, hl'.trans (congrArg some hl), f⟩
    · exact ⟨_, mem_jobs.2 ⟨i, c, _, hc, hl, rfl⟩, (go hc hl).2 g, l, rfl, f⟩
  · have := congrArg length el
    have := sl.length_le
    simp [jobs, Q] at *
    omega
end Refine.Yedoma.Proof
