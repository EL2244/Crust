import Refine.Yedoma.Proof.Batch.Still
/-! # The code forms origins, gates and the points of one-hot vectors -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

/-- The state of the code holds b, field by field. -/
structure Has (c : batch.Batch) (b : Mind) : Prop where
  p : b.p = .of c.layout.profile
  o : b.o = .of c.layout.order
  d : Deal.IsDealing c.layout.dealing b.d
  slots : b.layout.slots = slotsOf c.layout.slots.val
  powers : b.layout.powers = c.layout.powers.val.map (columnsOf ·.val)
  held : b.held = c.held.val.map (·.val.map Held.of)
  gates : b.gates = Deal.secret c.gates
  formed : b.layout.Formed
theorem Has.of {c : batch.Batch} {b : Mind} (h : IsBatch c ⟨c.run, b⟩) (hf : b.layout.Formed) : Has c b :=
  let ⟨_, ⟨d, e⟩, _, hh, _, hg⟩ := h
  ⟨congrArg (·.profile) e, congrArg (·.order) e, d, congrArg (·.slots) e, congrArg (·.powers) e, hh.symm, hg.symm, hf⟩
theorem Has.small {c : batch.Batch} {b : Mind} (h : Has c b) : (Order.of c.layout.order).Small := by
  have := h.formed.2.1.counts
  rw [← h.o]; simp only [Order.Small, lanes, Mind.o]; omega
theorem Has.valid {c : batch.Batch} {b : Mind} (h : Has c b) : (Profile.of c.layout.profile).Valid := h.p ▸ h.formed.1
omit X in
theorem slots_le {p : Profile} (h : p.Valid) : 1 ≤ p.slots ∧ p.slots ≤ 13 := by have := h.sizes; have := h.packs; omega

theorem still_origin (b : Mind) (i : ℕ) : Still (b.origin i) := still_rid.bind fun _ => still_preparers.bind fun _ => .pure _
theorem still_powersAt (b : Mind) (i : ℕ) : Still (b.powersAt i) :=
  (Still.entry _ _).bind fun _ => (Still.entry _ _).bind fun _ => (Still.elim (.pure _) still_count _).bind fun _ => .pure _
theorem still_hot (b : Mind) : Still b.hot :=
  .mapM (fun _ => (still_powersAt _ _).bind fun _ => (Still.mapM (still_residues _) _).bind fun _ => .may _) _

variable (B : Below) {c : batch.Batch} {b : Mind} (h : Has c b)
include h
theorem origin_follows {x t} (i : Usize) (e : b.origin i.val c.run = some (x, t)) : batch.Batch.origin c i ⦃ r => Origin.of r = x ⦄ := by
  obtain ⟨g, e1, e⟩ := still_rid.run e
  obtain ⟨U, e2, e⟩ := still_preparers.run e
  cases e
  obtain ⟨g', e1, hg, -⟩ := run_reads.1 e1
  cases hg
  obtain ⟨p, y, e4, e3, rfl⟩ := preparers_eq e2
  simp [batch.Batch.origin, yedoma.seed_engine.run.Run.impl.rid, yedoma.seed_engine.run.Run.impl.plan, yedoma.seed_engine.program.Plan.impl.parties, e1, e4, e3, Origin.of, h.o,
    Order.of]
include B
theorem gate_follows {x t} (i : Usize) (hi : i.val < 64) (hl : (i.val + 1) * 1536 ≤ b.gates.length) (e : b.origin (b.o.gate i.val) c.run = some (x, t)) :
    batch.Batch.gate c i ⦃ r => Gate.of r = ⟨x, (b.gates.drop (i.val * 1536)).take 1536⟩ ⦄ := by
  have M := B.max
  unfold batch.Batch.gate
  refine spec_bind (((B.orders B.words).2.2 _ h.small).2.2.2.1 i (by omega)).2 fun k hk => ?_
  refine spec_bind (origin_follows h k (by rw [hk, ← h.o]; exact e)) fun o ho => ?_
  rw [h.gates] at hl ⊢
  simp only [Deal.secret, nats_length] at hl
  have low : profile.LOW.val = 1536 := by simp [profile.LOW]
  step as ⟨v, hv⟩
  subst hv
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨s, hs⟩
  step as ⟨w, hw⟩
  have hw' : w.val = s.val := by rw [hw]; rfl
  simp only [Gate.of, ho, Deal.secret, nats, ← List.map_drop, ← List.map_take, hw', hs, List.slice, h2, h3, h4, low]
  congr 3; omega
theorem made_gates_follows {m t} (e : (List.range b.o.gates).mapM (m := Plays) (fun i => do
      need ((i + 1) * 1536 ≤ b.gates.length)
      pure (⟨← b.origin (b.o.gate i), (b.gates.drop (i * 1536)).take 1536⟩ : Gate)) c.run = some (m, t)) :
    batch.Batch.made_gates c ⦃ r => r.val.map Gate.of = m ⦄ := by
  have M := B.max
  obtain ⟨hl, hm⟩ := at_range (Still.all (fun _ => (Still.need _).bind fun _ => (still_origin _ _).bind fun _ => .pure _) e)
  have hg : b.o.gates ≤ 64 := h.formed.2.1.counts.2.2.2.1
  refine pushes _ Gate.of m _ _ (by rw [hl, h.o]; rfl) (fun i it it' x hi en hx => ?_) fun it it' x en => ?_
  · obtain ⟨_, e1, e⟩ := (Still.need _).run (hm i hi)
    obtain ⟨o, e2, e⟩ := (still_origin _ _).run e
    simp only [batch.Batch.made_gates_loop.body, en, bind_tc_ok]
    refine spec_bind (gate_follows B h i (by omega) (run_need.1 e1).1 e2) fun g hg => ?_
    simp at hx
    step as ⟨y, hy⟩
    exact ⟨y, g, rfl, hy, by rw [hg]; exact (Prod.mk.inj (Option.some.inj e)).1⟩
  · simp [batch.Batch.made_gates_loop.body, en]
omit h B in
theorem lanes_of_follows {r : X.Run} {n t} (l : Slice seed_engine.program.Wire) (e : (l.val.head?.elim (pure 0) count : Plays ℕ) r = some (n, t)) :
    batch.lanes_of r l ⦃ k => k.val = n ∧ n < lanes ⦄ := by
  unfold batch.lanes_of
  cases hl : l.val with
  | nil => rw [hl] at e; cases e; simp [core.slice.Slice.is_empty, hl, lanes]
  | cons w _ =>
    rw [hl] at e
    obtain ⟨p, k, e1, e2, h1, h2⟩ := count_eq e
    simp only [core.slice.Slice.is_empty, hl, yedoma.seed_engine.run.Run.impl.plan, e1, bind_tc_ok]
    simp only [Slice.length, hl, List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true, if_false]
    step as ⟨y, hy⟩
    simp [hy, hl, yedoma.seed_engine.program.Plan.count, e2, h1, h2]
theorem hot_follows {powers n t points m} (r k : Usize) (table : Slice (alloc.vec.Vec U32)) (hk : k.val < 3) (ht : table.val.length ≤ 64)
    (e : b.powersAt (3 * r.val + k.val) c.run = some ((powers, n), t)) (ep : powers.mapM (residues 1021) c.run = some (points, t))
    (em : (table.val.map (nats ·.val)).mapM (evaluate points · n) = some m) :
    batch.Batch.hot c r k table ⦃ z => Deal.secret z = m.flatten ⦄ := by
  have M := B.max
  obtain ⟨row, e1, e⟩ := (Still.entry _ _).run e
  obtain ⟨all, e2, e⟩ := (Still.entry _ _).run e
  obtain ⟨n', e3, e⟩ := (Still.elim (.pure _) still_count _).run e
  cases e
  obtain ⟨h1, e1⟩ := run_entry.1 e1
  obtain ⟨h2, e2⟩ := run_entry.1 e2
  cases e1; cases e2
  simp only [h.powers, show (3 * r.val + k.val) / 3 = r.val by omega, show (3 * r.val + k.val) % 3 = k.val by omega, List.length_map,
    List.getElem_map, columnsOf] at h1 e3 ep
  have hp := (Still.all (still_residues _) ep).imp fun w v e => residues_eq e
  have hm := all_some em
  have hl : m.length = table.val.length := by simpa using hm.length_eq.symm
  have hm' : ∀ i (hi : i < table.val.length), evaluate points (nats table.val[i].val) n = some m[i] := fun i hi => by
    simpa using (List.forall₂_iff_get.1 hm).2 i (by simpa) (by omega)
  unfold batch.Batch.hot
  step as ⟨a, ha⟩
  step as ⟨w, hw⟩
  subst ha hw
  refine spec_bind (lanes_of_follows (n := n) (t := c.run) _ (by simpa using e3)) fun cnt ⟨hc, hn⟩ => ?_
  simp only [lanes] at hn
  have : table.val.length * n ≤ 64 * 2 ^ 24 := Nat.mul_le_mul ht hn.le
  step as ⟨i1, hi1⟩
  step as ⟨v, hv⟩
  step as ⟨z, hz⟩
  refine index_loop _ (fun i (x : Deal.Secrets) => x.val.val.length = table.val.length * n ∧ (Deal.secret x).take (i * n) = (m.take i).flatten) _ _ _ _
    (by simp) ⟨by simp [hz, hv, hi1, hc], by simp⟩ ?_ ?_
  · rintro i it it' x hi en ⟨hx, hx'⟩
    simp only [Slice.len_val, Slice.length] at hi
    have hb : (i.val + 1) * n ≤ table.val.length * n := Nat.mul_le_mul_right _ hi
    have hb' : (i.val + 1) * n = i.val * n + n := by ring
    simp only [batch.Batch.hot_loop.body, en, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨y, hy⟩
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    step as ⟨s, back, hs, hs', hback⟩
    refine spec_bind (evaluate_spec (l := m[i.val]) B.short _ _ _ _ (by simpa using hp) ?_) fun o ho => ?_
    · rw [show s.val.length = n by simp only [Slice.length, hj2, hj1, hj, hc] at hs'; omega, deref_val, hy]; exact hm' _ hi
    have hlen := (evaluate_facts (hm' _ hi)).1
    have hb2 : (back o).val = x.val.val.setSlice! j.val o.val := by
      simp [hback, alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
    have hol : o.val.length = n := by rw [← hlen, ← ho]; simp
    rw [spec_ok]
    refine ⟨_, rfl, by simp [hb2, hx], ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.flatten_append, ← hx', ← ho]
    simp only [Deal.secret, nats, hb2, ← List.map_take, List.setSlice!, hj, hc, hol, hx, show min n (table.val.length * n - i.val * n) = n by omega]
    rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega), List.take_of_length_le hol.le]
    simp
  · rintro it it' x en ⟨hx, hx'⟩
    simp only [batch.Batch.hot_loop.body, en, bind_tc_ok, spec_ok]
    refine ⟨x, rfl, ?_⟩
    simp only [Slice.len_val, Slice.length] at hx'
    rwa [List.take_of_length_le (by simp [Deal.secret, hx]), List.take_of_length_le hl.le] at hx'
theorem all_hot_follows {m t} (e : b.hot c.run = some (m, t)) : batch.Batch.all_hot c ⦃ r => r.val.map Deal.secret = m ⦄ := by
  have M := B.max
  obtain ⟨hl, hm⟩ := at_range (Still.all (fun _ => (still_powersAt _ _).bind fun _ => (Still.mapM (still_residues _) _).bind fun _ => .may _) e)
  have hs := slots_le h.valid
  unfold batch.Batch.all_hot
  refine spec_bind (lagrange_spec B.short _ (by simp)) fun v0 h0 => spec_bind (lagrange_spec B.short _ (by simp)) fun v1 h1 =>
    spec_bind (lagrange_spec B.short _ (by simp)) fun v2 h2 => ?_
  simp only [batch.Batch.slots, bind_tc_ok, Profile.of] at hs ⊢
  step as ⟨n, hn⟩
  refine pushes _ Deal.secret m _ _ (by rw [hl, h.p, hn]; rfl) (fun i it it' x hi en hx => ?_) fun it it' x en => ?_
  · obtain ⟨⟨powers, k⟩, e1, e⟩ := (still_powersAt _ _).run (hm i hi)
    obtain ⟨points, e2, e⟩ := (Still.mapM (still_residues _) _).run e
    obtain ⟨rows, e3, e4⟩ := Option.map_eq_some_iff.1 (run_may.1 e).1
    simp only [batch.Batch.all_hot_loop.body, en, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨v, hv⟩
    have hv' : v.val.map (nats ·.val) = lagrange (16 * 2 ^ (i.val % 3)) := by
      have : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases this with e | e | e <;> simp [hv, hi3, e, h0, h1, h2]
    have hlen : v.val.length ≤ 64 := by
      have := congrArg List.length hv'
      have : 2 ^ (i.val % 3) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by simp) (by omega)
      simp [(lagrange_facts _).1] at *; omega
    refine spec_bind (hot_follows B h i1 i2 _ (by omega) (by simpa) (by rw [hi1, hi2, Nat.div_add_mod]; exact e1) e2
      (by rw [deref_val, hv']; exact e3)) fun z hz => ?_
    simp at hx
    have : m.length = 3 * b.p.slots := hl
    rw [h.p] at this
    simp only [Profile.of] at this
    step as ⟨y, hy⟩
    exact ⟨y, z, rfl, hy, hz.trans e4⟩
  · simp [batch.Batch.all_hot_loop.body, en]

end Refine.Yedoma.Proof.Batch
