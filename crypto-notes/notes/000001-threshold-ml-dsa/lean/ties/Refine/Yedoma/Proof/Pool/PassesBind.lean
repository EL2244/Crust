import Refine.Yedoma.Proof.Pool.Lists
/-! # Attempts that bind, one after another -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List Pool

/-- An attempt that may bind: its name, the names of its K and F, and its low part. -/
structure Job where (y kept fresh : Name) (low : Option Low)
def Job.Goes (j : Job) (Q : Pool) : Prop := j.low ≠ none ∧ (∃ x ∈ Q.parts, x.name = j.kept) ∧ ∃ x ∈ Q.parts, x.name = j.fresh
def Job.Apart (j k : Job) : Prop := j.kept ≠ k.kept ∧ j.kept ≠ k.fresh ∧ j.fresh ≠ k.kept ∧ j.fresh ≠ k.fresh
noncomputable def Job.run (Q : Pool) (j : Job) : Pool := Q.bind j.y j.kept j.fresh j.low
/-- The attempt that a job makes. -/
def Job.Makes (j : Job) (Q : Pool) (a : Attempt) : Prop :=
  j.Goes Q ∧ ∃ l, j.low = some l ∧ ∃ f ∈ Q.parts, f.name = j.fresh ∧ a = ⟨j.y, l, j.kept, f.item, false⟩
/-- A part after the jobs J. -/
def After (Q : Pool) (J : List Job) (x z : Held Part) : Prop := z.name = x.name ∧ z.item = x.item ∧
  ((∃ j ∈ J, j.Goes Q ∧ j.kept = x.name ∧ z.state = .bound j.y) ∨ (∀ j ∈ J, j.Goes Q → j.kept ≠ x.name) ∧ z.state = x.state)

structure Bound (Q R : Pool) (J : List Job) : Prop where
  names : (R.parts.map (·.name)).Nodup
  parts : ∀ z, z ∈ R.parts → ∃ x ∈ Q.parts, (∀ j ∈ J, x.name ≠ j.fresh) ∧ After Q J x z
  stays : ∀ x ∈ Q.parts, (∀ j ∈ J, x.name ≠ j.fresh) → ∃ z ∈ R.parts, z.name = x.name
  attempts : ∀ a, a ∈ R.attempts ↔ a ∈ Q.attempts ∨ ∃ j ∈ J, j.Makes Q a
  tags : ∃ l, l <+ J.map (·.y) ∧ R.attempts.map (·.name) = Q.attempts.map (·.name) ++ l
  rest : R.gates = Q.gates ∧ R.broken = Q.broken ∧ R.parts.length ≤ Q.parts.length

theorem held_ext {α : Type} {x z : Held α} (a : z.name = x.name) (b : z.item = x.item) (c : z.state = x.state) : z = x := by
  cases x; cases z; simp_all

theorem bind_one {Q : Pool} {j : Job} (n : (Q.parts.map (·.name)).Nodup) (ne : j.kept ≠ j.fresh)
    (lk : ∀ x ∈ Q.parts, x.name = j.kept → x.state = .locked) : Bound Q (j.run Q) [j] := by
  -- The parts once F is taken out.
  obtain ⟨l, f, hl, hf, ln, lm, ll, fs⟩ : ∃ l f, (find Q.parts j.fresh).elim Q.parts (swapOut Q.parts) = l ∧
      (find Q.parts j.fresh).bind (Q.parts[·]?) = f ∧ (l.map (·.name)).Nodup ∧ (∀ x, x ∈ l ↔ x ∈ Q.parts ∧ x.name ≠ j.fresh) ∧
      l.length ≤ Q.parts.length ∧ ∀ x, f = some x ↔ x ∈ Q.parts ∧ x.name = j.fresh := by
    cases e : find Q.parts j.fresh with
    | none =>
      have := find_none.1 e
      exact ⟨_, _, rfl, rfl, n, fun x => ⟨fun h => ⟨h, this x h⟩, (·.1)⟩, le_rfl, fun x => ⟨by simp, fun h => absurd h.2 (this x h.1)⟩⟩
    | some i =>
      obtain ⟨x, hx, ex⟩ := find_some e
      have hi := (List.getElem?_eq_some_iff.1 hx).1
      refine ⟨_, _, rfl, rfl, swapOut_nodup n hx, fun z => by simp [mem_swapOut n hx, ex], by simp [swapOut_length hi], fun z => ?_⟩
      simp only [Option.bind_some, hx, Option.some.injEq]
      exact ⟨fun c => c ▸ ⟨mem_of_getElem? hx, ex⟩, fun c => same_of_name n (mem_of_getElem? hx) c.1 (ex.trans c.2.symm)⟩
  have idle : ¬ j.Goes Q → Bound Q { Q with parts := l } [j] := fun ng =>
    ⟨ln, fun z hz => ⟨z, ((lm z).1 hz).1, by simpa using ((lm z).1 hz).2, rfl, rfl, .inr ⟨by simp [ng], rfl⟩⟩,
      fun x hx h => ⟨x, (lm x).2 ⟨hx, by simpa using h⟩, rfl⟩, fun a => by simp [Job.Makes, ng], ⟨[], by simp, by simp⟩, rfl, rfl, ll⟩
  simp only [Job.run, Pool.bind, hl, hf]
  split
  · rename_i low f' i e1 e3
    obtain ⟨e3, -⟩ := Option.filter_eq_some_iff.1 e3
    obtain ⟨k, hk, ek⟩ := find_some e3
    have km := (lm k).1 (mem_of_getElem? hk)
    have fm := (fs f').1 rfl
    have go : j.Goes Q := ⟨by simp [e1], ⟨k, km.1, ek⟩, f', fm⟩
    refine ⟨by simpa using ln, fun z hz => ?_, fun x hx h => ?_, fun a => ?_, ⟨[j.y], by simp, by simp⟩, rfl, rfl, by simpa using ll⟩
    · simp only [mark_eq ln hk, mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      refine ⟨x, ((lm x).1 hx).1, by simpa using ((lm x).1 hx).2, ?_⟩
      split
      · rename_i c; exact ⟨rfl, rfl, .inl ⟨j, by simp, go, (c.trans ek).symm, rfl⟩⟩
      · rename_i c; exact ⟨rfl, rfl, .inr ⟨by simpa using fun _ e => c (e.symm.trans ek.symm), rfl⟩⟩
    · have : x.name ∈ (mark l i (.bound j.y)).map (·.name) := by
        rw [mark_names]; exact mem_map_of_mem ((lm x).2 ⟨hx, by simpa using h⟩)
      exact mem_map.1 this
    · simp only [mem_append, mem_singleton, exists_eq_left, Job.Makes, go, true_and, e1, Option.some.injEq, exists_eq_left']
      refine or_congr_right ⟨fun e => ⟨f', fm.1, fm.2, e⟩, fun ⟨x, hx, ex, e⟩ => ?_⟩
      rw [e, same_of_name n hx fm.1 (ex.trans fm.2.symm)]
  · rename_i no
    refine idle fun ⟨a, ⟨k, hk, ek⟩, x, hx, ex⟩ => ?_
    obtain ⟨low, el⟩ := Option.ne_none_iff_exists'.1 a
    obtain ⟨i, ei⟩ := lastWith_of_mem (p := fun x : Held Part => x.name = j.kept) ((lm k).2 ⟨hk, ek ▸ ne⟩) ek
    obtain ⟨z, hz, ez⟩ := find_some (l := l) ei
    refine no low x i el ((fs x).2 ⟨hx, ex⟩) (Option.filter_eq_some_iff.2 ⟨ei, ?_⟩)
    simpa [hz] using lk z ((lm z).1 (mem_of_getElem? hz)).1 ez

theorem bind_all : ∀ (J : List Job) (Q : Pool), (Q.parts.map (·.name)).Nodup → (∀ j ∈ J, j.kept ≠ j.fresh) → J.Pairwise Job.Apart →
    (∀ j ∈ J, ∀ x ∈ Q.parts, x.name = j.kept → x.state = .locked) → Bound Q (J.foldl Job.run Q) J := by
  intro J
  induction J with
  | nil => exact fun Q n _ _ _ => ⟨n, fun z hz => ⟨z, hz, by simp, rfl, rfl, .inr (by simp)⟩, fun x hx _ => ⟨x, hx, rfl⟩, by simp, by simp, rfl, rfl, le_rfl⟩
  | cons j J ih =>
    intro Q n ne ap lk
    obtain ⟨ap, ap'⟩ := pairwise_cons.1 ap
    have one := bind_one n (ne j (by simp)) (lk j (by simp))
    -- A part under a name other than those of j stays as it is.
    have same : ∀ y, y ≠ j.kept → y ≠ j.fresh → ∀ x : Held Part, x.name = y → (x ∈ (j.run Q).parts ↔ x ∈ Q.parts) := by
      have down : ∀ z ∈ (j.run Q).parts, z.name ≠ j.kept → z ∈ Q.parts := fun z hz c => by
        obtain ⟨x, hx, -, a, b, ⟨k, hk, -, e, -⟩ | ⟨-, e⟩⟩ := one.parts z hz
        · simp at hk; subst hk; exact absurd (a.trans e.symm) c
        · rwa [held_ext a b e]
      refine fun y a b x e => ⟨fun h => down x h (e ▸ a), fun h => ?_⟩
      obtain ⟨z, hz, ez⟩ := one.stays x h (by simpa [e] using b)
      rwa [← same_of_name n (down z hz (by rw [ez, e]; exact a)) h ez]
    have there : ∀ y, y ≠ j.kept → y ≠ j.fresh → ((∃ x ∈ (j.run Q).parts, x.name = y) ↔ ∃ x ∈ Q.parts, x.name = y) := fun y a b =>
      exists_congr fun x => and_congr_left fun e => same y a b x e
    have goes : ∀ k ∈ J, (k.Goes (j.run Q) ↔ k.Goes Q) := fun k hk => by
      obtain ⟨a, b, c, d⟩ := ap k hk
      simp only [Job.Goes, there _ a.symm c.symm, there _ b.symm d.symm]
    have all := ih (j.run Q) one.names (fun k hk => ne k (by simp [hk])) ap' fun k hk x hx e =>
      lk k (by simp [hk]) x ((same _ (ap k hk).1.symm (ap k hk).2.2.1.symm x e).1 hx) e
    refine ⟨all.names, fun z hz => ?_, fun x hx h => ?_, fun a => ?_, ?_, all.rest.1.trans one.rest.1, all.rest.2.1.trans one.rest.2.1,
      all.rest.2.2.trans one.rest.2.2⟩
    · obtain ⟨w, hw, fw, a, b, c⟩ := all.parts z hz
      obtain ⟨x, hx, fx, a', b', c'⟩ := one.parts w hw
      refine ⟨x, hx, by simpa using ⟨by simpa using fx, fun k hk => a' ▸ fw k hk⟩, a.trans a', b.trans b', ?_⟩
      rcases c with ⟨k, hk, g, e, s⟩ | ⟨g, s⟩
      · exact .inl ⟨k, by simp [hk], (goes k hk).1 g, e.trans a', s⟩
      · rcases c' with ⟨k, hk, g', e, s'⟩ | ⟨g', s'⟩
        · simp at hk; subst hk; exact .inl ⟨k, by simp, g', e, s.trans s'⟩
        · exact .inr ⟨by simpa using ⟨by simpa using g', fun k hk t => a' ▸ g k hk ((goes k hk).2 t)⟩, s.trans s'⟩
    · obtain ⟨w, hw, e⟩ := one.stays x hx (by simpa using h j (by simp))
      obtain ⟨z, hz, e'⟩ := all.stays w hw fun k hk => e ▸ h k (by simp [hk])
      exact ⟨z, hz, e'.trans e⟩
    · rw [foldl_cons, all.attempts, one.attempts, or_assoc]
      simp only [mem_cons, exists_eq_or_imp, not_mem_nil, or_false, exists_eq_left]
      refine or_congr_right (or_congr_right (exists_congr fun k => and_congr_right fun hk => ?_))
      simp only [Job.Makes, goes k hk]
      refine and_congr_right fun _ => exists_congr fun l => and_congr_right fun _ => exists_congr fun f => ?_
      rw [← and_assoc, ← and_assoc]
      exact and_congr_left fun _ => and_congr_left fun e => same _ (ap k hk).2.1.symm (ap k hk).2.2.2.symm f e
    · obtain ⟨l, sl, e⟩ := one.tags
      obtain ⟨m, sm, e'⟩ := all.tags
      exact ⟨l ++ m, by simpa using sl.append sm, by rw [foldl_cons, e', e, append_assoc]⟩
end Refine.Yedoma.Proof
