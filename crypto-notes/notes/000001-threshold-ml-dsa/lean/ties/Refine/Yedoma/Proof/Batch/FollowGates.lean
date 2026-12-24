import Refine.Yedoma.Proof.Batch.Ops
import Refine.SeedEngine.Proof.Fq.Residues
/-! # The code follows the steps on gates -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

omit X in
theorem upto_eq (a b : ℕ) : Deal.upto a b = upTo a b := rfl
omit X in
theorem addPlane_length (l x w) : (Deal.addPlane l x w).length = l.length := by simp [Deal.addPlane]
omit X in
theorem val_of_isQ {r : U32} {y : Common.Fq} (h : SeedEngine.IsQ r y) : r.val = y.val := by
  rw [← h.2, SeedEngine.res, ZMod.val_natCast, Nat.mod_eq_of_lt h.1]

variable (B : Below)
include B
theorem gate_numbers_follows (c : batch.Batch) (t i : Usize) (g) (hg : c.layout.gates.val[t.val]? = some g) {l r}
    (e : Mind.gateNumbers (.of g) i.val c.run = some (l, r)) :
    r = c.run ∧ batch.Batch.gate_numbers c t i ⦃ z => Deal.secret z = l ⦄ := by
  obtain ⟨n, _, e0, run⟩ := run_bind.1 e
  obtain ⟨rfl, P, k, eP, ek, rfl, hk⟩ := of_count e0
  have keep : r = c.run := by
    refine foldlM_keeps (fun _ _ s => s = c.run) run rfl fun j h a s b t hs e => ?_
    simp only [run_bind, run_entry, run_need, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, _, ⟨_, -, rfl⟩, _, _, ⟨_, -, rfl⟩, _, _, e, _, _, ⟨-, -, rfl⟩, -, rfl⟩ := e
    exact (of_knownBits e).1.trans hs
  refine ⟨keep, ?_⟩
  obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  unfold batch.Batch.gate_numbers batch.Batch.gate_numbers_loop
  step as ⟨g, hg⟩
  subst hg
  simp only [yedoma.seed_engine.run.Run.impl.plan, eP, bind_tc_ok, yedoma.seed_engine.program.Plan.count]
  simp only [GateRun.of] at ek run
  simp only [ek, bind_tc_ok]
  step as ⟨v, hv⟩
  step as ⟨z, hz⟩
  refine range_follows _ _ (fun _ x y s => Deal.secret x = y ∧ y.length = k.val ∧ s = c.run) _ _ _ (by simp [profile.GATE_BITS]) run
    ⟨by simp [Deal.secret, hz, hv, nats], by simp, rfl⟩ ?_ ?_
  · rintro b it it' x y s y' s' hb en ⟨rfl, hy, rfl⟩ e
    simp only [run_bind, run_entry, run_need, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, _, ⟨h1, rfl, rfl⟩, _, _, ⟨h2, rfl, rfl⟩, w, _, e, _, _, ⟨h3, -, rfl⟩, rfl, rfl⟩ := e
    obtain ⟨rfl, s, es, rfl, hs⟩ := of_knownBits e
    simp only [columnsOf, List.length_map, List.getElem_map] at h1 h2 es
    simp only [batch.Batch.gate_numbers_loop.body, en, bind_tc_ok, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    apply spec_bind (lend _)
    rintro ⟨o, back⟩ ⟨ho, hback⟩
    simp only [uncurry_apply_pair]
    step as ⟨v2, hv2⟩
    subst hv2
    step as ⟨w, hw⟩
    subst hw
    simp only [yedoma.seed_engine.run.Run.known_bits, es, bind_tc_ok]
    step as ⟨u, hu⟩
    have hl : o.val.length = k.val := by simpa [Deal.secret, ← ho] using hy
    step with (B.lanes B.words).2.2.2.1 o s u (by omega) (by rw [hl]; exact h3) as ⟨o', ho'⟩
    have : u.val = 2 ^ b.val := by
      rw [hu, Nat.shiftLeft_eq, one_mul, U32.size, U32.numBits]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by simp; omega))
    exact ⟨_, rfl, by simp only [Deal.secret, hback, ho', ho, this], by rw [addPlane_length, hy]⟩
  · rintro it it' x en h
    simp only [batch.Batch.gate_numbers_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h.1⟩

variable {c : batch.Batch} {b : Mind} {r : X.Run} (h : Is c b)
include h
theorem gate_terms_follows (hg : b.layout.gates.length ≤ 32) (e : b.gateTerms c.run = some ((), r)) :
    batch.Batch.gate_terms c ⦃ c' => c' = { c with run := r } ⦄ := by
  obtain ⟨hp, -, -, -, hgs, hme, -⟩ := h.fields
  have hf : c.layout.profile.f.val ≤ 12 := by have := h.formed.1.sizes.2.1; rwa [show b.layout.profile = _ from hp] at this
  have hf' : b.p.f = c.layout.profile.f.val := by rw [hp]; rfl
  have hm := h.small.1
  have big := usize_big
  rw [hgs, List.length_map] at hg
  unfold Mind.gateTerms at e
  rw [forM_as_fold, hgs, hf', hme, List.length_map] at e
  unfold batch.Batch.gate_terms batch.Batch.gate_terms_loop
  step as ⟨each, heach⟩
  have : c.layout.gates.val.length * each.val ≤ 32 * 13 := Nat.mul_le_mul hg (by omega)
  step as ⟨n, hn⟩
  refine range_follows _ _ (fun _ x _ s => x = { c with run := s }) _ _ _ (by simp [hn, heach]) e rfl ?_ ?_
  · rintro i it it' x _ s _ s' hi en rfl e
    simp only [run_bind, run_entry] at e
    obtain ⟨_, _, ⟨h1, e1⟩, _, _, ⟨h2, e2⟩, e⟩ := e
    cases e1; cases e2
    simp only [List.length_map, List.getElem_map, GateRun.of, nats] at h1 h2 e
    simp only [batch.Batch.gate_terms_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨t, ht⟩
    simp only [← heach, ← ht] at h1 h2 e
    step as ⟨g, hg'⟩
    step as ⟨k, hk⟩
    simp only [← hg', ← hk] at h2 e
    step as ⟨j, hj⟩
    rw [run_ite] at e
    split at e
    · next hc =>
      rw [if_pos (by apply UScalar.eq_of_val_eq; rw [hj]; exact hc)]
      step as ⟨t', ht'⟩
      step as ⟨k', hk'⟩
      obtain rfl : t' = t := UScalar.eq_of_val_eq (by omega)
      obtain rfl : k' = k := UScalar.eq_of_val_eq (by omega)
      simp only [run_bind, run_need, run_may] at e
      obtain ⟨U, _, e0, _, _, ⟨hU, e1⟩, own, _, e2, mu, _, e3, l, _, ⟨e4, e5⟩, e⟩ := e
      obtain ⟨rfl, P, p, eP, ep, rfl⟩ := of_preparers e0
      cases e1
      obtain ⟨rfl, hown⟩ := gate_numbers_follows B { c with run := _ } t' k' g (by rw [hg']; simp) e2
      obtain ⟨rfl, m, em, rfl, -, hmu⟩ := of_residues e3
      subst e5
      unfold batch.Batch.gate_term
      simp only [yedoma.seed_engine.run.Run.impl.plan, eP, yedoma.seed_engine.program.Plan.impl.parties, ep, bind_tc_ok]
      step as ⟨f1, hf1⟩
      step with ((B.sets B.words).2.2 p.preparers).2.2 t' f1 (.inr hU) (by omega) |>.2 as ⟨V, hV⟩
      step with (SeedEngine.Proof.inQ.2.2 V c.me 0#usize (by omega) (by simp)).2.2 as ⟨L, hL⟩
      step with ring_sub 0#u32 L (by simp [q_eq]) hL.1 as ⟨w, hw⟩
      step with hown as ⟨z, hz⟩
      step as ⟨a, ha⟩
      step as ⟨leads, hleads⟩
      step as ⟨g1, hg1⟩
      obtain rfl : g1 = g := by rw [hg1, hg']
      simp only [yedoma.seed_engine.run.Run.residues, em, bind_tc_ok]
      step as ⟨v, hv⟩
      have ew : (-SeedEngine.weight SeedEngine.pointQ 0 (panel p.preparers t'.val each.val).val c.me.val).val = w.val := by
        rw [hw, heach, ← hf1, ← hV, ← hL.2, SeedEngine.res, ZMod.neg_val', ZMod.val_natCast, Nat.mod_eq_of_lt hL.1]
        simp
      step with terms_spec m (alloc.vec.Vec.deref v) w leads (decide (k'.val < c.layout.profile.f.val))
        (by rw [hleads, ha]; by_cases hx : k'.val < c.layout.profile.f.val <;> simp [hx]) hmu (by rw [hw]; exact Nat.mod_lt _ q_pos)
        (by rw [← ew, deref_val, hv]; unfold term at e4; exact hz ▸ e4) as ⟨out, hout⟩
      step as ⟨g2, hg2⟩
      obtain rfl : g2 = g1 := by rw [hg2, hg']
      rw [← hout] at e
      have e := of_handResidues e
      rcases hs : g2.sum with ⟨p2, u⟩
      rw [hs] at e
      change X.run_hand_residues _ p2 out = _ at e
      simp only [uncurry_apply_pair, yedoma.seed_engine.run.Run.hand_residues]
      erw [e]
      simp only [bind_tc_ok, spec_ok]
    · next hc =>
      rw [if_neg (fun x => hc (by rw [← hj, x]))]
      cases e
      simp
  · rintro it it' x en rfl
    simp [batch.Batch.gate_terms_loop.body, en]

theorem gate_sides_follows {g} (hg : b.layout.gates.length ≤ 32) (e : b.gateSides c.run = some (g, r)) :
    batch.Batch.gate_sides c ⦃ c' => ∃ z, c' = { c with run := r, gates := z } ∧ Deal.secret z = g ⦄ := by
  obtain ⟨hp, ho, -, -, hgs, hme, -⟩ := h.fields
  have hf' : b.p.f = c.layout.profile.f.val := by rw [hp]; rfl
  have hn : c.layout.order.gates.val ≤ 64 := by have := h.formed.2.1.counts.2.2.2.1; rwa [show b.layout.order = _ from ho] at this
  have hm := h.small.1
  have big := usize_big
  have W := B.words
  rw [hgs, List.length_map] at hg
  unfold Mind.gateSides at e
  rw [hgs, hf', hme] at e
  unfold batch.Batch.gate_sides batch.Batch.gate_sides_loop
  have : profile.LOW.val = 1536 := by simp [profile.LOW]
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  refine list_follows _ _ _ (fun k x y s => ∃ z, x = { c with run := s, gates := z } ∧ Deal.secret z = y ∧ y.length ≤ k * lanes)
    _ _ _ _ (by simp) e ⟨z, rfl, by simp [Deal.secret, hz, alloc.vec.Vec.with_capacity, nats], by simp⟩ ?_ ?_
  · rintro i it it' x y s y' s' - hi en ⟨z, rfl, rfl, hy⟩ hi' e
    simp only [Nat.sub_zero, show (0#usize : Usize).val = 0 from rfl, List.length_map, List.getElem_map] at e hi'
    simp only [run_bind, run_may, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨mu, _, e0, _, _, e1, rep, _, ⟨e2, e3⟩, side, _, ⟨e4, e5⟩, e⟩ := e
    obtain ⟨rfl, m, em, rfl, hmu, -⟩ := of_residues e0
    obtain ⟨rfl, rfl⟩ := of_shown e1
    subst e3 e5
    obtain ⟨u, eu, rfl, -, -⟩ := of_replied e2
    have hside := (plus_facts e4).1
    simp only [nats_length] at hside hmu
    have hl : z.val.val.length ≤ 32 * lanes := by
      simp only [Deal.secret, nats_length] at hy
      exact hy.trans (Nat.mul_le_mul_right _ (by omega))
    simp only [lanes] at hl hmu
    simp only [batch.Batch.gate_sides_loop.body, en, bind_tc_ok, uncurry_apply_pair, batch.Batch.gate_side]
    step as ⟨g, hg1⟩
    step as ⟨g1, hg2⟩
    step as ⟨g2, hg3⟩
    obtain rfl : g1 = g := by rw [hg1, hg2]
    obtain rfl : g2 = g1 := by rw [hg1, hg3]
    simp only [← hg1, GateRun.of] at em eu e
    rcases hs : g2.sum with ⟨p2, u2⟩
    rw [hs] at eu
    change X.run_public_residues _ u2 = _ at eu
    simp only [uncurry_apply_pair, yedoma.seed_engine.run.Run.residues, em, yedoma.seed_engine.run.Run.public_residues, bind_tc_ok]
    erw [eu]
    simp only [bind_tc_ok]
    step with sum_spec m u e4 as ⟨sd, hsd⟩
    have hsl : sd.val.length = m.val.length := by rw [← hside, ← hsd, nats_length]
    step as ⟨v, hv⟩
    subst hv
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) z.val sd.deref (by rw [deref_val]; omega) as ⟨v2, hv2⟩
    step as ⟨k, hk⟩
    step as ⟨k1, hk1⟩
    have bit : k1.val = 0 ↔ ¬ g2.set.val.testBit c.me.val := by
      rw [hk1, UScalar.val_and, hk, show (1#u32 : U32).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
      simp
    subst hsd
    have hv2' : v2.val = z.val.val ++ sd.val := by simpa using hv2
    by_cases hb : g2.set.val.testBit c.me.val
    · rw [if_neg (fun x => bit.1 (congrArg UScalar.val x) hb)]
      simp only [hb, if_true, run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, e, rfl, rfl⟩ := e
      simp only [bind_tc_ok, uncurry_apply_pair]
      step as ⟨g3, hg4⟩
      obtain rfl : g3 = g2 := by rw [hg1, hg4]
      simp only [yedoma.seed_engine.run.Run.give_residues, of_giveResidues e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, _, rfl, by simp [Deal.secret, hv2', nats], ?_⟩
      simp only [List.length_append, nats_length, Nat.add_mul, lanes] at hy ⊢
      omega
    · rw [if_pos (UScalar.eq_of_val_eq (bit.2 hb))]
      simp only [hb, Bool.false_eq_true, if_false, run_bind, run_may, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨vs, _, e5, pts, _, ⟨e6, e7⟩, _, _, e, rfl, rfl⟩ := e
      obtain ⟨rfl, hvs⟩ := gate_numbers_follows B { c with run := _, gates := ⟨v2⟩ } i c.layout.profile.f g2 (by rw [hg1]; simp) e5
      subst e7
      step with hvs as ⟨vz, hvz⟩
      step as ⟨sb, hs3, hl3, hback⟩
      obtain ⟨s3, back⟩ := sb
      simp only [uncurry_apply_pair] at hs3 hback ⊢
      have hs3 : s3.val = sd.val := by simp [hs3, hv2']
      step as ⟨v4, hv4⟩
      step with (SeedEngine.Proof.inQ.2.2 g2.set c.me 0#usize (by omega) (by simp)).1 as ⟨φ, hφ⟩
      have eφ := val_of_isQ hφ
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.cast_zero, neg_zero] at eφ
      step with add_scaled_spec s3 v4.deref φ (by rw [hs3, deref_val, hv4, eφ]; exact hvz ▸ e6) as ⟨s5, hs5⟩
      have h5 : s5.val.length = sd.val.length := by rw [← nats_length, hs5, (plus_facts e6).1, nats_length]
      step as ⟨g3, hg4⟩
      obtain rfl : g3 = g2 := by rw [hg1, hg4]
      simp only [yedoma.seed_engine.run.Run.give_residues, of_giveResidues e, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, _, rfl, ?_, ?_⟩
      · simp [Deal.secret, hback, hv2', List.setSlice!, h5, ← hs5, nats]
      · simp only [List.length_append, ← hs5, nats_length, Nat.add_mul, lanes] at hy ⊢
        omega
  · rintro it it' x en ⟨z, rfl, h, -⟩
    simp only [batch.Batch.gate_sides_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, z, rfl, h⟩

end Refine.Yedoma.Proof.Batch
