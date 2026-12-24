import Refine.Yedoma.Proof.Batch.NewParts
import Refine.Yedoma.Proof.Pieces.Follow
/-! # The code follows the steps on nonces -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

open Deal (secret secrets)

/-- The held parts of the code. -/
abbrev heldIn (z : Array (alloc.vec.Vec batch.Held) 3#usize) : List (List Held) := z.val.map (·.val.map Held.of)
theorem preparers_read {s t : X.Run} {U} (e : preparers s = some (U, t)) :
    s = t ∧ ∃ P p, X.run_plan s = ok P ∧ X.plan_parties P = ok p ∧ p.preparers = U := by
  obtain ⟨p, e, g, h⟩ := run_reads.1 e
  obtain ⟨P, hP, h'⟩ := Pieces.of_bind e
  exact ⟨h.symm, P, p, hP, h', Option.some.inj g⟩

theorem need_eq {σ : Type} {p : Prop} {s t : σ} {u} : need p s = some (u, t) ↔ p ∧ s = t := by
  rw [run_need, Prod.mk.injEq, eq_comm (a := t)]; simp
theorem ite_bind_option {α β : Type} (p : Prop) [Decidable p] (x y : Option α) (f : α → Option β) :
    (if p then x else y).bind f = if p then x.bind f else y.bind f := by split <;> rfl

variable (B : Below) {c : batch.Batch} {b : Mind} {r : X.Run}

section
variable (h : Names c b)
include h
theorem Names.slots : b.layout.slots = slotsOf c.layout.slots.val := by rw [h.layout.2]
theorem Names.profile : b.p = .of c.layout.profile := by show b.layout.profile = _; rw [h.layout.2]
theorem Names.order : b.o = .of c.layout.order := by show b.layout.order = _; rw [h.layout.2]
theorem Names.slot {i : ℕ} (hi : i < c.layout.slots.val.length) : (Slot.of c.layout.slots.val[i].2).Formed b.p :=
  (h.formed.2.2 (c.layout.slots.val[i].1.val, .of c.layout.slots.val[i].2) (by
    rw [h.slots]; exact List.mem_map_of_mem (f := fun x : Usize × layout.Slot => (x.1.val, Slot.of x.2)) (List.getElem_mem hi))).1
theorem Names.lot {i g : ℕ} (hi : i < c.layout.slots.val.length) (hg : g < c.layout.slots.val[i].2.sorts.val.length) :
    let x := c.layout.slots.val[i].2.sorts.val[g]
    x.first.val + x.count.val ≤ 64 :=
  ((h.slot hi).lots.2 _ (List.mem_map_of_mem (List.getElem_mem hg))).2
include B
theorem Names.code : profile.Profile.code c.layout.profile ⦃ k => IsCode k b.p.codeOf ∧ b.p.codeOf.Known ⦄ := by
  rw [h.profile]
  exact (((B.profiles B.words).2.2 c.layout.profile).2.2.2 (h.profile ▸ h.formed.1)).1
end

theorem sort_spec (i g : Usize) (hi : i.val < c.layout.slots.val.length) (hg : g.val < c.layout.slots.val[i.val].2.sorts.val.length) :
    batch.Batch.sort c i g ⦃ x => x = c.layout.slots.val[i.val].2.sorts.val[g.val] ⦄ := by
  unfold batch.Batch.sort
  step as ⟨s, l, hl⟩
  obtain rfl : l = c.layout.slots.val[i.val].2 := by rw [← hl]
  step as ⟨x, hx⟩
  exact hx

include B
theorem part_follows (h : Names c b) (i g a : Usize) (hi : i.val < c.layout.slots.val.length)
    (hg : g.val < c.layout.slots.val[i.val].2.sorts.val.length) (ha : a.val < 64) {x : batch.Lined} {s} (hx : IsLined x s) (lines : Slice U32) {y}
    (e : b.newPart (.of c.layout.slots.val[i.val].2) (.of c.layout.slots.val[i.val].2.sorts.val[g.val]) a.val s (nats lines.val) c.run = some (y, r)) :
    c.run = r ∧ batch.Batch.part c (i, g, a) x lines ⦃ z => Held.of z = y ⦄ := by
  simp only [Mind.newPart, run_bind, may_eq, run_entry, run_need, shown, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨U, _, eU, _, _, ⟨rfl, rfl⟩, n, _, ⟨hn, rfl, rfl⟩, _, _, ⟨⟨hU, ht⟩, -, rfl⟩, shifts, _, ⟨es, rfl⟩, e, rfl⟩ := e
  obtain ⟨rfl, P, p, eP, ep, rfl⟩ := preparers_read eU
  refine ⟨rfl, ?_⟩
  simp only [Option.bind_eq_bind, Option.pure_def, ← ite_bind_option, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨y1, e1, y2, e2, y3, e3, rfl⟩ := e
  have hq := Mldsa.Q_val
  have hq' := q_eq
  have := usize_big
  have lot := h.lot hi hg
  unfold batch.Batch.part
  step with h.code B as ⟨k, hk, known⟩
  obtain ⟨-, -, lead, -, nonce, -⟩ := B.codes.2.2 k _ hk known
  have ⟨h3, hc⟩ := few_leaders known
  step as ⟨s', l, hl⟩
  obtain rfl : l = c.layout.slots.val[i.val].2 := by rw [← hl]
  step with lead as ⟨f, hf⟩
  step with nonce as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have g1 : profile.GAMMA1 ⦃ x => x.val = 2 ^ 19 ⦄ := by unfold profile.GAMMA1; step as ⟨x, hx⟩; simpa [Nat.shiftLeft_eq, U32.size, U32.numBits] using hx
  step with g1 as ⟨i3, h3'⟩
  step as ⟨i4, h4⟩
  step as ⟨k', hk'⟩
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  step as ⟨i5, h5⟩
  have h5 : i5.val = (Lot.of c.layout.slots.val[i.val].2.sorts.val[g.val]).first + a.val := by rw [h5, hx2]; rfl
  step with (B.replies B.words).2.2.2.1 c.layout.order x1.kind i5 _ (by rw [← h.order, h5, hx1]; exact List.getElem?_eq_getElem hn) as ⟨n, hn'⟩
  have turn : n.turn.val < 256 := by
    refine (h.formed.2.1.small (.of n) ?_).1
    have := List.getElem_mem hn
    rw [← hn'] at this
    unfold Order.news at this
    split at this <;> simp [this]
  simp only [yedoma.seed_engine.run.Run.impl.plan, yedoma.seed_engine.program.Plan.impl.parties, eP, ep, bind_tc_ok]
  step with ((B.sets B.words).2.2 p.preparers).2.2 n.turn f (.inr hU) (by omega) |>.2 as ⟨i6, h6⟩
  have hme := h.me
  step as ⟨i7, h7, _⟩
  simp only [lift, bind_tc_ok]
  have bit : (i7 &&& 1#u32).val = (i6.val.testBit b.me).toNat := by
    rw [UScalar.val_and, h7, hme.1, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
  have one : (i7 &&& 1#u32).val ≤ 1 := bit ▸ Bool.toNat_le _
  generalize i7 &&& 1#u32 = i8 at bit one
  step as ⟨out, ho⟩
  step with shifts_follows B c.run _ lines k' (s := shifts) (by rw [deref_val]; exact ht) (by omega) (by
    rw [← es, deref_val, show k'.val = b.p.codeOf.nonceConstant + q - 2 ^ 19 + 1 by omega]; rfl) as ⟨v, hv⟩
  refine residues_follows B hx lines v.deref f out (by omega) (by rw [deref_val, hv]; exact e1) (by rw [deref_val, hv, hf]; exact e2) ?_
  rw [deref_val, hv, hf, ← e3, ho, bit, h6, hf, ← hn']
  rw [show ∀ t : Bool, 1 - t.toNat = if t = true then 0 else 1 by decide]
  rfl

theorem fill_follows (h : Names c b) (i g a : Usize) (hi : i.val < c.layout.slots.val.length)
    (hg : g.val < c.layout.slots.val[i.val].2.sorts.val.length) (ha : a.val < 64) {x : batch.Lined} {s} (hx : IsLined x s) (places : Slice U32) {y}
    (lot : Lot) (hl : lot = .of c.layout.slots.val[i.val].2.sorts.val[g.val])
    (fit : (a.val + 1) * lot.size ≤ places.val.length ∧ lot.first + a.val < (heldIn c.held)[side lot.kind]!.length)
    (e : b.newPart (.of c.layout.slots.val[i.val].2) lot a.val s (((nats places.val).drop (a.val * lot.size)).take lot.size) c.run = some (y, r)) :
    c.run = r ∧ batch.Batch.fill c (i, g, a) x places ⦃ c' => ∃ z, c' = { c with held := z } ∧
      heldIn z = (heldIn c.held).modify (side lot.kind) (·.set (lot.first + a.val) y) ⦄ := by
  subst hl
  have lot := h.lot hi hg
  have := usize_big
  have hp : places.val.length ≤ Usize.max := places.property
  generalize hx0 : c.layout.slots.val[i.val].2.sorts.val[g.val] = x0 at fit e lot ⊢
  have size : (Lot.of x0).size = (shape x0.kind).places := rfl
  have s3 : side x0.kind < c.held.val.length := by rw [c.held.property]; cases x0.kind <;> decide
  simp only [Lot.of, Lot.size] at fit
  rw [getElem!_pos _ _ (by simpa using s3), List.getElem_map, List.length_map] at fit
  have cut (v : Slice U32) (hv : v.val = places.val.slice (a.val * (shape x0.kind).places) ((a.val + 1) * (shape x0.kind).places)) :
      nats v.val = ((nats places.val).drop (a.val * (Lot.of x0).size)).take (Lot.of x0).size := by
    rw [hv, size, List.slice, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]; simp [nats, List.map_take, List.map_drop]
  have part (v hv) := part_follows B h i g a hi hg ha hx v (y := y) (r := r) (by rw [hx0, cut v hv]; exact e)
  refine ⟨(part (slice _) (slice_val (by simp [List.slice]; omega))).1, ?_⟩
  unfold batch.Batch.fill
  step with sort_spec i g hi hg as ⟨x1, hx1⟩
  rw [hx0] at hx1
  subst hx1
  step with (B.replies B.words).2.2.1 x1.kind as ⟨k, hk⟩
  step as ⟨n, hn⟩
  step with B.shapes x1.kind as ⟨sh, hs, _⟩
  have hsh : sh.places.val = (shape x1.kind).places := by rw [← hs]; rfl
  have h1 := fit.1
  have h2 := Nat.add_mul a.val 1 (shape x1.kind).places
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨s1, e4, _⟩
  step with (part s1 (by rw [e4, e1, e3, e2, hsh])).2 as ⟨z, hz⟩
  step as ⟨v, back, hv, hback⟩
  step as ⟨w, back', _, hback'⟩
  refine ⟨_, rfl, ?_⟩
  simp only [heldIn, hback, hback', Lot.of, Array.set_val_eq, List.map_set, alloc.vec.Vec.set_val_eq, hz, hv, hk, hn]
  rw [List.modify_eq_set_getElem? , List.getElem?_eq_getElem (by simpa using s3)]
  simp

theorem parts_of_follows (h : Names c b) (i g : Usize) (hi : i.val < c.layout.slots.val.length)
    (hg : g.val < c.layout.slots.val[i.val].2.sorts.val.length) {x : batch.Lined} {s} (hx : IsLined x s) (places : Slice U32) {held}
    (lot : Lot) (hl : lot = .of c.layout.slots.val[i.val].2.sorts.val[g.val])
    (e : (lot.places.elim (pure (heldIn c.held)) fun picks => do
        let held ← (List.range lot.count).foldlM (init := heldIn c.held) fun held a => do
          need ((a + 1) * lot.size ≤ (nats places.val).length ∧ lot.first + a < held[side lot.kind]!.length)
          let part ← b.newPart (.of c.layout.slots.val[i.val].2) lot a s (((nats places.val).drop (a * lot.size)).take lot.size)
          pure (held.modify (side lot.kind) (·.set (lot.first + a) part))
        need ((nats places.val).length ≤ lot.count * lot.size)
        givePicks picks (← may (spread (nats places.val) fun i => (shape lot.kind).lane lot.count (i % lot.size) (i / lot.size)))
        pure held : Plays _) c.run = some (held, r)) :
    batch.Batch.parts_of c i g x places ⦃ c' => ∃ z, c' = { c with run := r, held := z } ∧ heldIn z = held ⦄ := by
  have lot64 := h.lot hi hg
  unfold batch.Batch.parts_of
  step with sort_spec i g hi hg as ⟨x1, hx1⟩
  rw [← hx1] at hl lot64
  have hp : lot.places = x1.places := by rw [hl]; rfl
  rw [hp] at e
  cases hpl : x1.places with
  | none =>
    rw [hpl] at e
    cases e
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  | some picks =>
    simp only [hpl, Option.elim, run_bind, need_eq, may_eq, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨held', t, e1, _, _, ⟨hlen, rfl⟩, list, _, ⟨e2, rfl⟩, _, _, e3, rfl, rfl⟩ := e
    simp only
    step with sort_spec i g hi hg as ⟨x2, hx2⟩
    rw [← hx1] at hx2
    subst hx2
    unfold batch.Batch.parts_of_loop
    apply spec_bind (range_follows _ _ (fun _ c' y t => c.run = t ∧ ∃ z, c' = { c with held := z } ∧ heldIn z = y)
      (fun c' => c.run = t ∧ ∃ z, c' = { c with held := z } ∧ heldIn z = held') x2.count c (by rw [hl]; rfl) e1 ⟨rfl, c.held, rfl, rfl⟩ ?_ ?_)
    · rintro _ ⟨rfl, z, rfl, hz⟩
      step with sort_spec (c := { c with held := z }) i g hi hg as ⟨x3, hx3⟩
      obtain rfl : x3 = x2 := hx3.trans hx1.symm
      subst hl
      step with in_lanes_follows B x3 places (by omega) (by rw [← nats_length]; exact hlen) e2 as ⟨v, hv⟩
      have := (run_changes.1 e3).2
      simp only [← hv, words_of_nats, vec_of_val] at this
      simp only [yedoma.seed_engine.run.Run.give_picks, this, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hz⟩
    · rintro a it it' _ _ _ y' u ha en ⟨rfl, z, rfl, rfl⟩ e
      simp only [run_bind, need_eq, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, _, ⟨fit, rfl⟩, part, _, e, rfl, rfl⟩ := e
      have ha' : a.val < 64 := by rw [hl] at ha; exact lt_of_lt_of_le ha (by show x2.count.val ≤ 64; omega)
      have := fill_follows B (c := { c with held := z }) ⟨h.1, h.2, h.3⟩ i g a hi hg ha' hx places lot (hl.trans (by rw [hx1]))
        (by simpa using fit) e
      simp only [batch.Batch.parts_of_loop.body, en, bind_tc_ok]
      apply spec_bind this.2
      rintro c' ⟨z', hc', hz'⟩
      exact (spec_ok _).2 ⟨_, rfl, this.1, z', hc', hz'⟩
    · rintro it it' c' en hJ
      simp only [batch.Batch.parts_of_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hJ⟩

theorem lines_in_follows (N : Names c b) (i : Usize) (hi : i.val < c.layout.slots.val.length) {places src}
    (e1 : (Slot.of c.layout.slots.val[i.val].2).places (replies c.run) = some places)
    (e2 : b.lined (Slot.of c.layout.slots.val[i.val].2).nonces c.run = some (src, r)) :
    c.run = r ∧ batch.Batch.lines_in c i ⦃ y => natLists y.1.val = places ∧ IsLined y.2 src ⦄ := by
  have small : (Order.of c.layout.order).Small := by
    have := N.formed.2.1.counts
    rw [← N.order]
    exact ⟨by show b.layout.order.kept.length < _; simp only [lanes]; omega, by show b.layout.order.fresh.length < _; simp only [lanes]; omega,
      by show b.layout.order.attempts.length < _; simp only [lanes]; omega⟩
  obtain ⟨k, ek, hk, known⟩ := spec_imp_exists (N.code B)
  obtain ⟨f, ef, hf⟩ := spec_imp_exists (B.codes.2.2 k _ hk known).2.2.1
  obtain ⟨rfl, hlined⟩ := lined_follows B N.layout.1 c.run _ f hf (hf ▸ (few_leaders known).1) e2
  refine ⟨rfl, ?_⟩
  unfold batch.Batch.lines_in
  step as ⟨s', l, hl'⟩
  obtain rfl : l = c.layout.slots.val[i.val].2 := by rw [← hl']
  simp only [ek, ef, bind_tc_ok]
  step with (((B.replies B.words).2.2.2.2.2 _ seed_engine.run.Run.Insts.YedomaSignShown c.run).1 c.layout.profile c.layout.order _
    (N.profile ▸ N.formed.1) small (N.profile ▸ N.slot hi)).1 _ e1 as ⟨v, hv⟩
  step with hlined as ⟨x, hx⟩
  exact ⟨hv, hx⟩

theorem nonces_follows {held} (h : Is c b) (e : b.nonces c.run = some (held, r)) :
    batch.Batch.nonces c ⦃ c' => ∃ z, c' = { c with run := r, held := z } ∧ z.val.map (·.val.map Held.of) = held ⦄ := by
  have N := h.names
  unfold Mind.nonces at e
  rw [N.slots] at e
  unfold batch.Batch.nonces batch.Batch.nonces_loop
  refine list_follows _ _ _ (fun _ c' y t => ∃ z, c' = { c with run := t, held := z } ∧ heldIn z = y) _ 0#usize _ c (by simp [slotsOf]) e
    ⟨c.held, rfl, h.is.2.2.2.1⟩ ?_ ?_
  · rintro i it it' _ _ t y' u - hi en ⟨z, rfl, rfl⟩ hi' e
    have hi : i.val < c.layout.slots.val.length := by simpa using hi
    simp only [slotsOf, List.getElem_map, show i.val - (0#usize).val = i.val by simp] at e
    simp only [batch.Batch.nonces_loop.body, en, bind_tc_ok]
    step as ⟨s, l, hl⟩
    obtain rfl : l = c.layout.slots.val[i.val].2 := by rw [← hl]
    split at e
    · next z0 =>
      cases e
      rw [if_neg (by have : c.layout.slots.val[i.val].2.nonces.groups.val = 0 := z0; scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, _, rfl, rfl⟩
    · next z0 =>
      rw [if_pos (by have : c.layout.slots.val[i.val].2.nonces.groups.val ≠ 0 := z0; scalar_tac)]
      simp only [run_bind, may_eq, shown, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, _, ⟨rfl, rfl⟩, places, _, ⟨e1, rfl⟩, src, t', e2, e⟩ := e
      obtain ⟨rfl, read⟩ := lines_in_follows B (c := { c with run := t, held := z }) ⟨N.1, N.2, N.3⟩ i hi e1 e2
      unfold batch.Batch.nonces_in
      simp only [bind_assoc]
      apply spec_bind read
      rintro ⟨v, x⟩ ⟨hv, hx⟩
      simp only at hv hx ⊢
      unfold batch.Batch.nonces_in_loop
      apply spec_bind (list_follows _ _ _ (fun _ c' y t => ∃ z, c' = { c with run := t, held := z } ∧ heldIn z = y)
        (fun c' => ∃ z, c' = { c with run := u, held := z } ∧ heldIn z = y') 0#usize _ _ (by simp [← hv]) e ⟨z, rfl, rfl⟩ ?_ ?_)
      · rintro _ ⟨z', rfl, rfl⟩
        exact (spec_ok _).2 ⟨_, rfl, _, rfl, rfl⟩
      · rintro g it it' _ _ t y'' u' - hg en ⟨z', rfl, rfl⟩ hg' e
        have hg : g.val < v.val.length := by simpa using hg
        subst hv
        simp only [show g.val - (0#usize).val = g.val by simp, List.getElem_zipIdx, List.getElem_map, Nat.zero_add, run_bind, run_entry,
          Prod.mk.injEq] at e
        obtain ⟨_, t1, ⟨hg2, rfl, ht1⟩, e⟩ := e
        subst t1
        have hg2' : g.val < c.layout.slots.val[i.val].2.sorts.val.length := by simpa [Slot.of] using hg2
        simp only [batch.Batch.nonces_in_loop.body, en, bind_tc_ok]
        step as ⟨w, hw⟩
        apply spec_bind (parts_of_follows B (c := { c with run := t, held := z' }) ⟨N.1, N.2, N.3⟩ i g hi hg2' hx w.deref
          (Slot.of c.layout.slots.val[i.val].2).lots[g.val] (by simp [Slot.of])
          (by rw [deref_val, hw]; exact e))
        rintro c' ⟨z'', hc', hz''⟩
        exact (spec_ok _).2 ⟨_, rfl, z'', hc', hz''⟩
      · rintro it it' c' en hJ
        simp only [batch.Batch.nonces_in_loop.body, en, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hJ⟩
  · rintro it it' c' en hJ
    simp only [batch.Batch.nonces_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ⟩

end Refine.Yedoma.Proof.Batch
