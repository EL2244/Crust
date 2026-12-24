import Refine.Yedoma.Proof.Pool.PassesMembers
/-! # A pass keeps the invariant -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List Pool
open yedoma.profile (Kind)
open _root_.ExactSeeds (BatchReq)
open _root_.ExactSeeds.Protocol (Local Hold Item partsOf newOf)
variable {p : Profile} {P R : Pool} {o : Order} {made : Outputs}

section
variable (s : P.Sound p) (m : P.MayPass p o made) (d : Passed P o made R)
include m in
theorem held_fits (s : P.Sound p) {x : Held Part} (h : x ∈ held P o made) : x.item.Fits p := by
  rcases mem_held.1 h with h | ⟨i, y, hi, rfl⟩ | ⟨i, y, hi, rfl⟩
  exacts [(s.parts x h).1, (m.shapes.1 y (mem_of_getElem? hi)).1, (m.shapes.2.1 y (mem_of_getElem? hi)).1]
theorem held_old {x : Held Part} (h : x ∈ held P o made) (c : x.state ≠ .locked ∨ x.name.batch ≠ made.digest) : x ∈ P.parts := by
  rcases mem_held.1 h with h | ⟨i, y, hi, rfl⟩ | ⟨i, y, hi, rfl⟩
  · exact h
  all_goals simp at c
include m in
theorem kept_locked {i : ℕ} {a} (e : o.attempts[i]? = some a) {x : Held Part} (h : x ∈ held P o made) (c : keptName o made a = x.name) :
    x.state = .locked ∧ x.item.kind = .Kept := held_named m (mem_named_of e).1 h c.symm
include m in
theorem fresh_locked {a} (e : a ∈ o.attempts) {x : Held Part} (h : x ∈ held P o made) (c : x.name = freshName o made a) :
    x.state = .locked ∧ x.item.kind = .Fresh := by
  obtain ⟨i, e⟩ := mem_iff_getElem?.1 e
  exact held_named m (mem_named_of e).2 h c
include s m d
theorem stays_as {x : Held Part} (h : x ∈ held P o made) (f : ∀ a ∈ o.attempts, x.name ≠ freshName o made a) :
    ∃ z ∈ R.parts, z.name = x.name ∧ z.item = x.item ∧ (x.state ≠ .locked → z = x) := by
  obtain ⟨z, hz, e⟩ := d.stays x h f
  obtain ⟨w, hw, -, a, b, c⟩ := d.parts z hz
  obtain rfl := same_of_name (held_nodup m s) hw h (a.symm.trans e)
  refine ⟨z, hz, a, b, fun nl => ?_⟩
  rcases c with ⟨i, c, hc, -, k, -⟩ | ⟨-, st⟩
  · exact absurd (kept_locked m hc hw k).1 nl
  · exact held_ext a b (by simpa [nl] using st)
theorem old_stays {x : Held Part} (h : x ∈ P.parts) (nl : x.state ≠ .locked) : x ∈ R.parts := by
  have h' : x ∈ held P o made := mem_held.2 (.inl h)
  obtain ⟨z, hz, -, -, e⟩ := stays_as s m d h' fun a ha c => nl (fresh_locked m ha h' c).1
  exact e nl ▸ hz
omit s in
theorem binds_attempt {i : ℕ} {c} (e : o.attempts[i]? = some c) (g : P.Binds o made i) :
    ∃ a ∈ R.attempts, a.name = lowName o made i ∧ a.kept = keptName o made c ∧ a.started = false := by
  obtain ⟨⟨l, hl⟩, c', e', -, t⟩ := id g
  obtain rfl : c' = c := Option.some.inj ((Option.mem_def.1 e').symm.trans e)
  obtain ⟨f, hf, ef⟩ := (held_there m (mem_named_of e).2).2 (by simpa using t)
  exact ⟨_, (d.attempts _).2 (.inr ⟨i, c', l, e, g, hl, f, hf, ef, rfl⟩), rfl, rfl, rfl⟩
theorem passed_sound : R.Sound p := by
  refine ⟨⟨d.names.1, ?_, d.names.2⟩, fun z hz => ?_, fun z hz => ?_, fun a ha => ?_⟩
  · rw [d.gates, map_append]
    refine nodup_append.2 ⟨s.names.2.1, named_nodup .., fun y hy w hw c => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    obtain ⟨_, hv, rfl⟩ := mem_map.1 hw
    obtain ⟨_, _, -, rfl⟩ := mem_named.1 hv
    exact new_gate m hx (congrArg Name.batch c)
  · obtain ⟨x, hx, -, n, t, c⟩ := d.parts z hz
    refine ⟨t ▸ held_fits m s hx, fun y e => ?_⟩
    rcases c with ⟨i, c, hc, g, k, st⟩ | ⟨-, st⟩
    · obtain ⟨a, ha, e1, e2, -⟩ := binds_attempt m d hc g
      exact ⟨a, ha, e1.trans (State.bound.inj (st.symm.trans e)), e2.trans (k.trans n.symm)⟩
    · rw [e] at st
      split at st
      · cases st
      · rename_i nl
        obtain ⟨a, ha, e1, e2⟩ := (s.parts x (held_old hx (.inl nl))).2 y st.symm
        exact ⟨a, (d.attempts a).2 (.inl ha), e1, e2.trans n.symm⟩
  · rcases mem_append.1 (d.gates ▸ hz) with h | h
    · exact s.gates z h
    · obtain ⟨i, x, hi, rfl⟩ := mem_named.1 h
      exact ⟨m.shapes.2.2.2 x (by simpa using mem_of_getElem? hi), by simp⟩
  · rcases (d.attempts a).1 ha with h | ⟨i, c, l, hc, g, hl, f, hf, ef, rfl⟩
    · obtain ⟨f1, f2, f3, k, there⟩ := s.attempts a h
      have nl : ∀ x ∈ P.parts, x.name = a.kept → x.state ≠ .locked := fun x hx e c => by have := (k x hx e).2; simp [c] at this
      refine ⟨f1, f2, f3, fun z hz e => ?_, there.imp (fun ⟨x, hx, e⟩ => ⟨x, old_stays s m d hx (nl x hx e), e⟩) fun t => d.rest.1 ▸ t⟩
      obtain ⟨x, hx, -, n, -⟩ := d.parts z hz
      have ex := n.symm.trans e
      have old := held_old hx (.inr (ex ▸ (new_attempt m h).2))
      exact same_of_name d.names.1 (old_stays s m d old (nl x old ex)) hz n.symm ▸ k x old ex
    · refine ⟨m.shapes.2.2.1 l (mem_of_getElem? hl), held_fits m s hf, (fresh_locked m (mem_of_getElem? hc) hf ef).2, fun z hz e => ?_, .inl ?_⟩
      · obtain ⟨x, hx, -, n, t, st⟩ := d.parts z hz
        have ex := e.symm.trans n
        refine ⟨t ▸ (kept_locked m hc hx ex).2, .inl ?_⟩
        rcases st with ⟨i', c', hc', -, k, st⟩ | ⟨no, -⟩
        · rwa [named_apart m.formed hc hc' (.inl (by simpa using nameOf_inj m (mem_named_of hc).1 (mem_named_of hc').1 (ex.trans k.symm)))]
        · exact absurd ex (no i c hc g)
      · obtain ⟨-, c', e', t, -⟩ := g
        obtain rfl : c' = c := Option.some.inj ((Option.mem_def.1 e').symm.trans hc)
        obtain ⟨x, hx, ex⟩ := (held_there m (mem_named_of hc).1).2 (by simpa using t)
        obtain ⟨z, hz, n⟩ := d.stays x hx fun a ha e => by
          have := (fresh_locked m ha hx e).2
          simp [(kept_locked m hc hx ex.symm).2] at this
        exact ⟨z, hz, n.trans ex⟩
end

theorem pass_keeps (s : P.Sound p) (m : P.MayPass p o made) :
    (P.pass o made).Sound p ∧ (P.pass o made).size ≤ P.size + 256 ∧ P.Spares (P.pass o made) := by
  have d := passed s m
  refine ⟨passed_sound s m d, ?_, fun nb => ⟨d.rest.1 ▸ nb, fun a ha _ => (d.attempts a).2 (.inl ha),
    fun x hx _ => d.gates ▸ mem_append_left _ hx, fun x hx st => old_stays s m d hx (by simp [st])⟩⟩
  have a := named_length made.digest 0 .locked made.kept
  have b := named_length made.digest (o.index .Fresh 0) .locked made.fresh
  have c := named_length made.digest (o.gate 0) .free (made.gates.map some)
  have := d.rest
  have := m.counts
  have := m.formed.counts
  simp only [size, d.gates, held, length_append, length_map] at *
  omega
end Refine.Yedoma.Proof
