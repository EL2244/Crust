import ExactSeeds.Robust.Proof.Join.EngineGo
/-! # A batch goes on, or is spoiled -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotBatch.Joined.Proof.Backs (Off sum_filter_eq)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat} {bad : Prop} {cap : ℕ}
  {k : Clerk J h A} {ends : (J A).Table → ℕ → (J A).E.Dg → (J A).E.Str → (J A).Offer (h A) → Prop}
  {d d' : (J A).Desk (h A)} {x : Ideal J h} {rid : (J A).E.Dg} {B : (J A).E.Record}

theorem Core.batch (c : Core bad cap k ends d d' x) (hB : d.state.1.records rid = some B) :
    ∃ T, x.2.1.batches[k.names.idxOf B.x]? = some T ∧ (J A).request B.x (k.names.idxOf B.x) (numberOf k.names d) = some T.req := by
  have m := List.idxOf_lt_length_iff.2 (c.names.2.2.2 rid B hB)
  exact c.request _ B.x (by rw [List.getElem?_eq_getElem m, List.getElem_idxOf])
/-- One number stands for one name. -/
theorem Core.unique (c : Core bad cap k ends d d' x) (hB : d.state.1.records rid = some B) {rid' B'}
    (hB' : d.state.1.records rid' = some B') (e : k.names.idxOf B'.x = k.names.idxOf B.x) : rid' = rid :=
  (c.record rid B hB).2.2 rid' B' hB' ((List.idxOf_inj (c.names.2.2.2 _ _ hB')).1 e)
theorem Core.ready (c : Core bad cap k ends d d' x) (F : (J A).Fits A) (hB : d.state.1.records rid = some B) {T}
    (hT : x.2.1.batches[k.names.idxOf B.x]? = some T) : ∃ y, Ready B y (k.names.idxOf B.x) T.req x.2.1.values := by
  obtain ⟨T', hT', hr⟩ := c.batch hB
  rw [hT] at hT'; cases hT'
  have p := (c.record rid B hB).2.1
  obtain ⟨-, g, sh, -⟩ := F.programs _ _ p
  obtain ⟨y, g⟩ := Option.ne_none_iff_exists'.1 g
  obtain ⟨car, old⟩ := c.carried rid B T hB hT
  have e : (J A).π.reading.req B.req.prog = y.r := by simp only [SlotBatch.Prep.Design.Picker.reading, g, Option.elim_some]
  refine ⟨y, g, sh, request_spec (by simp only [order, p, Option.bind_some, g]) hr, car, fun a p q hp hq => ?_⟩
  have := old a p q (e ▸ hp) hq
  exact ⟨fun z => (this (p.1, q.1) (by simp) z).1, fun z => (this (p.2, q.2) (by simp) z).1⟩
/-- The ideal game lets the batch go on. -/
theorem Core.may_go (c : Core bad cap k ends d d' x) (hB : d.state.1.records rid = some B) (j : B.Joined) (hv : d.state.2 rid = none)
    {T} (hT : x.2.1.batches[k.names.idxOf B.x]? = some T) : T.going = false ∧ 2 * Γ.f + 1 ≤ #T.req.prep ∧
      (∀ j ∈ T.req.prep, j ∉ G.corrupt → (x.2.1.party j).joined (k.names.idxOf B.x) ≠ none) ∧ x.2.1.count + T.req.attempts.length ≤ cap := by
  have ng : T.going = false := by
    have := ((c.stage _ T hT).2.2.2 rid B hB rfl).1
    simpa [hv] using this
  obtain ⟨j1, j2⟩ := c.joined rid B T hB j hT
  refine ⟨ng, j1, j2, ?_⟩
  let S := {b ∈ range x.2.1.batches.length | ∃ T ∈ x.2.1.batches[b]?, T.going = true}
  have nb : k.names.idxOf B.x ∉ S := fun m => by
    obtain ⟨T', hT', g⟩ := (mem_filter.1 m).2
    rw [Option.mem_def, hT] at hT'; cases hT'; rw [ng] at g; cases g
  have := c.cap (insert (k.names.idxOf B.x) S) fun b hb => by
    rcases mem_insert.1 hb with rfl | hb
    · exact ⟨rid, B, hB, j, rfl⟩
    · obtain ⟨T', hT', g⟩ := (mem_filter.1 hb).2
      obtain ⟨s1, s2, s3, s4⟩ := c.stage b T' hT'
      obtain ⟨rid', e⟩ := s3 g
      obtain ⟨B', hB', e⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨B'', hB'', j'⟩ := c.going rid' ((s4 rid' B' hB' e).1.1 g)
      rw [Option.mem_def, hB'] at hB''; cases hB''
      exact ⟨rid', B', hB', j', e⟩
  rw [sum_insert nb, hT, Option.elim_some] at this
  refine le_trans ?_ this
  rw [c.count, sum_filter_eq, add_comm, sum_filter]
  refine Nat.add_le_add_left (sum_le_sum fun b _ => ?_) _
  cases x.2.1.batches[b]? <;> simp
/-- A batch that has no values has gone on under no digest. -/
theorem Core.unwent (c : Core bad cap k ends d d' x) (hB : d.state.1.records rid = some B) (hv : d.state.2 rid = none) :
    d.went rid = none := by
  obtain ⟨T, hT, -⟩ := c.batch hB
  obtain ⟨t1, -, -, t4⟩ := (c.stage _ T hT).2.2.2 rid B hB rfl
  have ng : T.going = false := by simpa [hv] using t1
  rw [(c.blank _ fun U hU => by rw [Option.mem_def, hT] at hU; cases hU; exact ng).2] at t4
  exact Option.map_eq_none_iff.1 t4.symm

theorem heldParts_off {ρ : Rule} {v v' : Held ρ} {b : ℕ} (o : Off b v v') {r : BatchReq Γ.N} {a : ℕ} (t : Fin (5 * 256))
    (n : (if t.val < 768 then (r.attempts.getD a default).1.1 else (r.attempts.getD a default).2.1) ≠ b) :
    Batch.heldParts v' r a t = Batch.heldParts v r a t := by
  simp only [Batch.heldParts, join]
  split_ifs at n ⊢ with q
  exacts [by rw [(o.1 _ n).1], by rw [(o.1 _ n).2.1]]
/-- A batch that goes on leaves the carried values of each record as they are. -/
theorem Core.cars_off (c : Core bad cap k ends d d' x) (F : (J A).Fits A) {b T₀} (h₀ : x.2.1.batches[b]? = some T₀)
    (ng : T₀.going = false) {v} (o : Off b x.2.1.values v) (hB : d.state.1.records rid = some B) {T}
    (hT : x.2.1.batches[k.names.idxOf B.x]? = some T) :
    carsOf B (Batch.heldParts v T.req) = carsOf B (Batch.heldParts x.2.1.values T.req) := by
  obtain ⟨y, r⟩ := c.ready F hB hT
  funext s z
  cases s <;> simp only [carsOf]
  split_ifs with q
  · obtain ⟨ha, n⟩ := r.reads.1 q
    have hb : z.1.val < T.req.attempts.length := r.spec.counts.2.2.2 ▸ ha
    have := (c.carried rid B T hB hT).2 z.1 _ _ (by rw [r.req]; exact List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)
    rw [List.getD_eq_getElem _ _ ha] at n
    rw [heldParts_off o z.2]
    rw [List.getD_eq_getElem _ _ hb]
    split_ifs at n ⊢ with u
    · obtain ⟨-, T', hT', g⟩ := this (_, _) (List.mem_cons_self ..) n
      rintro rfl
      rw [Option.mem_def, h₀] at hT'; cases hT'; rw [ng] at g; cases g
    · obtain ⟨-, T', hT', g⟩ := this (_, _) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) n
      rintro rfl
      rw [Option.mem_def, h₀] at hT'; cases hT'; rw [ng] at g; cases g
  · rfl
/-- The same for the values of a batch that went on before. -/
theorem Core.matches_off (c : Core bad cap k ends d d' x) (F : (J A).Fits A) {b T₀} (h₀ : x.2.1.batches[b]? = some T₀)
    (ng : T₀.going = false) {v} (o : Off b x.2.1.values v) (hB : d.state.1.records rid = some B) {T}
    (hT : x.2.1.batches[k.names.idxOf B.x]? = some T) (n : k.names.idxOf B.x ≠ b) {held}
    (m : Matches B (k.names.idxOf B.x) T.req held x.2.1.values) : Matches B (k.names.idxOf B.x) T.req held v := by
  obtain ⟨y, r⟩ := c.ready F hB hT
  refine ⟨fun j => ?_, by rw [o.2 _ n]; exact m.2⟩
  obtain ⟨o1, o2, o3, o4, o5⟩ := o.1 (k.names.idxOf B.x, j) n
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m.1 j
  refine ⟨o1 ▸ m1, o2 ▸ m2, o3 ▸ m3, o4 ▸ m4, o5 ▸ m5, fun hb => ?_⟩
  have ha : j < y.r.attempts.length := r.spec.counts.2.2.2 ▸ hb
  have old := (c.carried rid B T hB hT).2 j _ _ (by rw [r.req]; exact List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)
  have new := r.spec.new j _ _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)
  have off {p q : Name} (hp : (p, q) ∈ [(y.r.attempts[j].1, T.req.attempts[j].1), (y.r.attempts[j].2, T.req.attempts[j].2)])
      (z : p.1 = 0 → q = (k.names.idxOf B.x, p.2)) : q.1 ≠ b := by
    by_cases u : p.1 = 0
    · rw [z u]; exact n
    · obtain ⟨-, T', hT', g⟩ := old _ hp u
      rintro rfl
      rw [Option.mem_def, h₀] at hT'; cases hT'; rw [ng] at g; cases g
  rw [← m6 hb]
  simp only [Held.nonce, o5, m5, List.getD_eq_getElem _ _ hb]
  rw [(o.1 _ (off (List.mem_cons_self ..) new.1)).1, (o.1 _ (off (List.mem_cons_of_mem _ (List.mem_singleton_self _)) new.2)).2.1]
end ExactSeeds.Robust.Join.Proof.Backs
