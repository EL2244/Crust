import Refine.Frazil.Proof.Coordinator.Keeps
/-! # Requests, rounds of a batch and Commit -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

omit X in
theorem add_eq (g : Group) (b : Board) (γ : Bytes) (o : Order) (m : List Bytes) : b.add g γ o m =
    if Laid g.profile o m then (keptAll g γ o m o.attempts.val).map fun all => (γ.take 8 ++ all.flatMap (shownBytes ·.w), { b with
      batches := b.batches ++ [⟨γ, all.map some, o.attempts.val + o.kits.val + o.coins.val⟩]
      attempts := b.attempts ++ namesOf γ o.attempts.val
      kits := b.kits ++ namesOf γ o.kits.val
      coins := b.coins ++ namesOf γ o.coins.val
      turn := nextTurn g.profile o })
    else .error .Malformed := by
  unfold Board.add; dsimp only
  split
  · rename_i c; rw [if_pos (show Laid g.profile o m from c)]; unfold keptAll
    rcases List.mapM (keptAt g γ o m) (List.range o.attempts.val) with _ | _ <;> rfl
  · rename_i c; rw [if_neg (show ¬ Laid g.profile o m from c)]
theorem add_spec {aes} (hX : Real X aes) {c b} (h : At c b) (hs : Small b) (γ : Digest) (o : Order) (ho : Admits c.group.profile o) (m : Messages) :
    Coordinator.add c γ o m ⦃ Gave sent c (match b.add c.group (bytes γ.val) o (owned m.val) with
      | .ok x => (.ok x.1, x.2) | .error e => (.error e, b)) ⦄ := by
  have W := hX.words
  have hg := h.fixed.1
  have hp := hg.row
  have um := Take.usize_max W
  unfold Coordinator.add
  step as ⟨s8, hs8⟩
  step as ⟨out, hout⟩
  step with keep_all_spec hX c.group hg γ o ho m out (by rw [hout, hs8]; simp) as ⟨r, out1, hr1, hr2⟩
  rw [add_eq]
  by_cases lay : Laid c.group.profile o (owned m.val)
  · rw [if_pos lay] at hr1 hr2 ⊢
    rcases hk : keptAll c.group (bytes γ.val) o (owned m.val) o.attempts.val with er | l <;> rw [hk] at hr1 <;>
      rcases r with v | why <;> simp only [Matches] at hr1
    · subst hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok, spec_ok, Except.map]
      exact ⟨rfl, Moved.refl h⟩
    · obtain ⟨kv1, kv2⟩ := hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have fl : c.free.val.length = 3 := c.free.property
      have e := h.plain.2.2.1
      have sm := hs
      obtain ⟨sm1, sm2, sm3, sm4⟩ := hs
      have hA : o.attempts.val ≤ 128 := ho.1
      have hK : o.kits.val ≤ 512 := ho.2.1
      have hC : o.coins.val ≤ 128 := ho.2.2.1
      rcases hf : c.free.val with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩⟩ <;> simp only [hf, List.length_cons, List.length_nil] at fl <;> try omega
      simp only [hf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      obtain ⟨e0, e1, e2⟩ := e
      have l0 : f0.val.length < 2 ^ 32 := by have := sm2 b.attempts (by simp); rw [e0] at this; simpa [idents] using this
      have l1 : f1.val.length < 2 ^ 32 := by have := sm2 b.kits (by simp); rw [e1] at this; simpa [idents] using this
      have l2 : f2.val.length < 2 ^ 32 := by have := sm2 b.coins (by simp); rw [e2] at this; simpa [idents] using this
      step as ⟨v0, back0, hv0, hb0⟩
      have v0e : v0 = f0 := by rw [hv0]; simp [hf]
      step with name_all_spec v0 γ o.attempts (by rw [v0e, um]; omega) as ⟨v1, hv1⟩
      step as ⟨w1, back1, hw1, hb1⟩
      have w1e : w1 = f1 := by rw [hw1, hb0]; simp [hf]
      step with name_all_spec w1 γ o.kits (by rw [w1e, um]; omega) as ⟨v3, hv3⟩
      step as ⟨w2, back2, hw2, hb2⟩
      have w2e : w2 = f2 := by rw [hw2, hb1, hb0]; simp [hf]
      step with name_all_spec w2 γ o.coins (by rw [w2e, um]; omega) as ⟨v5, hv5⟩
      step as ⟨i0, hi0⟩
      step as ⟨i1, hi1⟩
      have bl : c.batches.val.length < Usize.max := by rw [h.batches.length_eq, um]; omega
      step as ⟨v6, hv6⟩
      step with Refine.Frazil.Proof.spreads_on hp.toTabled as ⟨sp, hsp⟩
      have sz := hp.sizes
      have stp : (if sp then (do
            let i2 ← 2#usize * c.group.profile.f
            let st ← i2 + 1#usize
            ok (c.group.profile, c.group.profile, st)) else ok (c.group.profile, c.group.profile, 0#usize)) ⦃ r =>
          r.1 = c.group.profile ∧ r.2.1 = c.group.profile ∧ r.2.2.val = if Spreads c.group.profile then 2 * c.group.profile.f.val + 1 else 0 ⦄ := by
        split
        · rw [if_pos (hsp.1 ‹_›)]
          step as ⟨i, hi⟩
          step as ⟨j, hj⟩
          omega
        · rw [if_neg fun x => ‹¬ _› (hsp.2 x)]; exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
      refine spec_bind stp ?_
      rintro ⟨p', p'', st⟩ ⟨e1', e2', hst⟩
      dsimp only at e1' e2' hst
      subst p' p''
      simp only [bind_tc_ok, uncurry_apply_pair, late_run]
      have := late_le hp; have lw := lateWord_val c.group.profile
      step with three_of _ as ⟨th, hth⟩
      have fr : (back2 v5).val.map idents = [b.attempts ++ namesOf (bytes γ.val) o.attempts.val,
          b.kits ++ namesOf (bytes γ.val) o.kits.val, b.coins ++ namesOf (bytes γ.val) o.coins.val] := by
        rw [hb2, hb1, hb0]; simp [hf, hv1, hv3, hv5, v0e, w1e, w2e, e0, e1, e2]
      have so : sent out1 = List.take 8 (bytes γ.val) ++ List.flatMap (fun x => shownBytes x.w) l := by
        rw [sent, hr2 l hk, hout, hs8]; simp [bytes]
      have newAt : ∀ t : Usize, t.val = nextTurn c.group.profile o →
          At { c with batches := v6, free := back2 v5, turn := t } { b with
            batches := b.batches ++ [⟨bytes γ.val, l.map some, o.attempts.val + o.kits.val + o.coins.val⟩]
            attempts := b.attempts ++ namesOf (bytes γ.val) o.attempts.val
            kits := b.kits ++ namesOf (bytes γ.val) o.kits.val
            coins := b.coins ++ namesOf (bytes γ.val) o.coins.val
            turn := t.val } := by
        intro t ht
        obtain ⟨f, ⟨p1, p2, -, p4, p5, -, p7⟩, fm, bt, r, fit⟩ := h
        refine ⟨f, ⟨p1, p2, fr.symm, p4, p5, rfl, p7⟩, fm, ?_, r, ?_⟩
        · rw [hv6]; exact List.rel_append bt (List.Forall₂.cons ⟨rfl, kv1, by simp [hi1, hi0]⟩ .nil)
        · refine ⟨fit.schedule, fun x hx => ?_, fit.owed, fit.work, fit.task, fit.run, fit.index⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact fit.batches x hx
          · simp only [List.mem_singleton] at hx; subst hx
            refine ⟨by show 0 < o.attempts.val + o.kits.val + o.coins.val; have := ho.2.2.2.1; omega, fun y hy => ?_⟩
            simp only [List.mem_map, Option.some.injEq, exists_eq_right] at hy
            exact kv2 y hy
      have so' : sent out1 = (List.take 8 (bytes γ.val) ++ List.flatMap (fun x => shownBytes x.w) l) := so
      split
      · rename_i c3
        have t3 : Three c.group.profile := by rw [← hth]; exact c3
        have tn := ho.turn hp.toTabled
        have st21 : st.val ≤ 21 := by rw [hst]; split <;> omega
        simp only [bind_tc_ok]
        step as ⟨j4, hj4⟩
        have n0 : 0 < c.group.profile.n.val := by omega
        step as ⟨j5, hj5⟩
        have e5 : nextTurn c.group.profile o = j5.val := by
          rw [hj5, hj4, hst, nextTurn, if_pos t3]
          split
          · rfl
          · have := ho.2.2.2.2; rw [if_pos t3, if_neg ‹_›] at this; rw [this]; simp
        simp only [Except.map, e5]
        exact ⟨so, newAt j5 e5.symm, rfl, rfl, rfl, rfl, rfl⟩
      · rename_i c3
        have t3 : ¬ Three c.group.profile := fun x => c3 (by rw [hth]; exact x)
        have sz := hp.sizes
        rw [bind_assoc_eq]
        step as ⟨j2, hj2⟩
        have m3 : o.attempts.val * j2.val ≤ 128 * 11 := by rw [hj2]; exact Nat.mul_le_mul hA (by omega)
        have m3' : o.attempts.val * j2.val ≤ Usize.max := by rw [um]; omega
        step as ⟨j3, hj3⟩
        have tn : o.turn.val < c.group.profile.n.val := by have := ho.2.2.2.2; rw [if_neg t3] at this; exact this.2
        step as ⟨j4, hj4⟩
        have n0 : 0 < c.group.profile.n.val := by omega
        step as ⟨j5, hj5⟩
        have e5 : nextTurn c.group.profile o = j5.val := by rw [nextTurn, if_neg t3, hj5, hj4, hj3, hj2, lw]
        simp only [Except.map, e5]
        exact ⟨so, newAt j5 e5.symm, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg lay] at hr1 ⊢
    rcases r with v | why <;> simp only [Matches] at hr1
    subst hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok, spec_ok]
    exact ⟨rfl, Moved.refl h⟩

end Refine.Frazil.Desk.Proof
