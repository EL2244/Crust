import Refine.MoulinMajorityFull.Proof.CoordinatorPackedLands
import Refine.MoulinMajorityFull.Proof.PackedDealRun
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.coordinator.Relay.Insts moulin_majority_full.packed.deal
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {d : coordinator.Relay} {D D₀ : RunState G} {first : link.received.Received} {hb : batch.CoordinatorPart} {i : Party G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.PackedRun
variable [X : MoulinMajority.Rust.Ext]

theorem runState_pk_carry (z : D₀.l.task.slots ≠ 0) {n} {γ : ℕ → Broadcast G} {g shows fs dt} (A : PackedAt D₀ first n d D) (lo : 3 ≤ n) (hi : n ≤ 11)
    (hγ : 4 ≤ n → γ 3 = D.drawn) (gr : GroundIs false D₀.l.task D.told g) (sh : ShowsAre D₀.l.task (γ 3) n shows)
    (fa : FieldsAre D₀.l.task n g shows (fs : alloc.vec.Vec wire.Field).val) {bd}
    (ed : owned (dt : alloc.vec.Vec (alloc.vec.Vec U8)).val = (codeFields (D₀.l.task.rounds.getD (n - 1) [])).map
      (PackedRun.entryAt false D₀.l.task i (X.ora (.a D₀.key.rho)) views D bd)) :
    Meets X.toTables (runStateLine D₀.l.task) endKind (d.exchange_with fs dt) ((sendOn role (decide (n ≠ 4)) (sentAt D₀.l.task γ i n)).run D) (runStateLine D₀.l.task d)
      fun r x' w => ∃ ld y, r = .Ok ld ∧ w.1 = .done y ∧ (if n = 4 then PackedMid D₀ first ld x' w.2 else PackedAt D₀ first (n + 1) x' w.2) ∧
        views.Keeps n D w.2 ∧ LandsAt false D₀.l.task i views n ld y.1 (role.own D) (role.own w.2) w.2 := by
  obtain ⟨w, hb⟩ := give_boards z A lo hi hγ gr sh fa ed
  refine meets_weaken (pk_send A.1 (by omega) (by simp) (sent_plain γ i (by omega)) hb) (fun _ _ a => a) ?_
  rintro _ d' _ ⟨y, c, r, rfl, la, rfl, A', good⟩
  have et := A.1.runState.2.1
  have nx := A.1.next
  have kp := keeps_landed X.toTables c nx A.1.past (by omega)
  have h : Gave D n w y fs c r := ⟨et ▸ la, hb.2.1, ⟨_, A.1.runState.1.group⟩, et ▸ z, A.1.before, nx, A.1.past, lo, hi⟩
  have A₁ : PackedAt D₀ first (n + 1) d' (landed X.toTables D false c).2 := A.step A' kp lo (by
    rintro rfl x hx
    obtain ⟨s1, s2, -⟩ := lands_seven h
    obtain ⟨w', hw, ew⟩ := boarding_eq hb.1
    have : Computes X.toTables D.word (MoulinMajority.pack [(true, 1536 * D.l.task.attempts)] (coordinatorWord D.l.task (X.ora (.a D.key.rho)) D.drawn D.dy D.read)) := by
      unfold RunState.word; dsimp only
      rw [if_neg (by simp [A.1.before.attempts]), if_neg (by omega), if_neg (by omega), if_pos h.packed, if_pos (by omega)]
      exact (computes_ora _).map _
    rw [← s2, s1, show w = w' from congrArg Board.word ew, computes_eq hw this, Byte.unpack_pack, ← et, ← A.1.same.1]
    simp [cut, Form.span, span, et ▸ hx])
  refine ⟨y, (heardAt X.toTables D c, _), rfl, rfl, ?_, kp, ?_⟩
  · split_ifs with n4
    · subst n4
      refine ⟨A₁, ?_⟩
      have is := h.is (by decide)
      obtain ⟨f, rest, F, -⟩ := fourth_fields h.group.choose_spec.batch (show D.l.n = 3 by omega) A.1.before.attempts
      have one (a : Usize) (u : a.val = 1 ∨ a.val = 2) : link.received.Received.impl.held y a ⦃ s => owned s.val = c.held.getD a.val [] ⦄ := by
        obtain ⟨s, es, hs⟩ := raw_at h.la a (by rw [codeFields_eq is.fields, h.bf, F]; simp; omega)
        rw [es]; exact (spec_ok _).2 (hs.trans (h.joined.2.1 _ (by simp [giveAt]; omega)).symm)
      rw [show (landed X.toTables D false c).2.past.getD 3 {} = c from h.now _, ← et]
      exact fourth_of h.group.choose_spec.batch (by omega) A.1.before.attempts h.bf rfl h.la.brings (one 1#usize (by simp)) (one 2#usize (by simp))
    · exact A₁
  · rw [← et]
    refine ⟨nofun, fun _ => rfl, lands_clear h, fun a ea => ?_, ?_, ?_⟩
    · obtain ⟨s, es, u, v⟩ := lands_held h a ea
      exact ⟨s, es, nofun, u, fun _ => v⟩
    · rintro rfl; exact lands_three h hb.1 (good rfl)
    · rintro rfl; exact (lands_seven h).2
theorem runState_pk_deal (ok' : Packed.Ok D₀.l.task) (nu : bytes (hb.fresh.val[0]!).val = D₀.nu) {γ : ℕ → Broadcast G} (tries : Usize) (more : alloc.vec.Vec wire.Field)
    (data : alloc.vec.Vec (alloc.vec.Vec U8)) {v v'} (A : PackedAt D₀ first 2 d D) (ht : tries.val = D₀.l.task.attempts)
    (fi : List.Forall₂ (FieldIs D₀.l.task 1 false) more.val [.octets D₀.l.task.partyList, .word 64]) (th : ∀ c ∈ more.val, Thin c) (ed : data.val = [v, v'])
    (e0 : batch.fresh_of (some hb) 0#usize = ok v') :
    Meets X.toTables (runStateLine D₀.l.task) endKind (exchange_packed_deal Moulin_majority_fullPrepRunning d tries more data)
      ((sendOn role true (sentAt D₀.l.task γ i 2)).run D) (runStateLine D₀.l.task d) fun r x' w => PackedAt D₀ first 3 x' w.2 ∧ views.Keeps 2 D w.2 ∧ ∃ pts ld y,
        r = .Ok (pts, ld) ∧ w.1 = .done y ∧ LayoutIs pts.layout D₀.l.task ∧
        Packed.Holds D₀.l.task false false (valsOf false D₀.l.task i (role.own w.2)) (PackedRun.valsQ D₀.l.task i (role.own w.2)) (covers D₀.l.task i (role.own w.2))
          pts.plain pts.kept pts.kept_q pts.covers ∧
        (∃ nu : Std.Array U8 64#usize, link.received.Received.common ld 2#usize = ok (Std.Array.to_slice nu) ∧ bytes nu.val = w.2.l.ditherSalt) ∧
        (false = false → ∃ h, link.received.Received.impl.held ld 0#usize = ok h ∧ (owned h.val).flatten = w.2.told ∧ w.2.told.length ≤ Usize.max) := by
  obtain ⟨A, -⟩ := A
  obtain ⟨e, et, -⟩ := id A.runState
  have n : D.l.n = 1 := by have := A.next; omega
  have hc := e.group
  have big := Out.wide hc.wide
  have ml := fi.length_eq
  have F : D.l.task.rounds.getD D.l.n [] = [.packed 2, .octets D.l.task.partyList, .word 64] := by
    obtain ⟨S, key, ⟨K, _ | k, v⟩, q⟩ := hc.batch.form
    exacts [(ok'.packed (by rw [← et, q]; rfl)).elim, by rw [q, n]; rfl]
  unfold exchange_packed_deal
  simp only [prep.Running.shared_deals.default, Moulin_majority_fullPrepRunning.quorum, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    alloc.sync.Arc.new, LawfulMonad.bind_assoc, packed.deal.packed_dealing, prep.Running.link.default, Moulin_majority_fullPrepRunning.carry]
  rw [← et] at ok' ht fi
  refine meets_spec (deal_of_spec hc.wide ok' hc.is tries ht) fun pd hd => ?_
  refine meets_spec (Usize.add_spec (by simp at ml; simp [ml]; omega)) fun _ _ => ?_
  refine meets_spec (pack_field_spec hc.wide ok' hc.is (d := ⟨pd⟩) hd) fun f ⟨f1, f2, f3, f4⟩ => ?_
  refine meets_spec (alloc.vec.Vec.push_spec _ f (by simp [alloc.vec.Vec.with_capacity]; omega)) fun l1 e1 => ?_
  replace e1 : l1.val = [f] := by simpa [alloc.vec.Vec.with_capacity] using e1
  refine meets_spec (pts_vec_extend_spec _ Out.field_clone l1 more.deref (by simp at ml; simp [e1, ml]; omega)) fun fs e2 => ?_
  replace e2 : fs.val = f :: more.val := by simpa [e1] using e2
  simp only [uncurry_apply_pair]
  refine meets_spec (Usize.add_spec (by simp [ed]; omega)) fun _ _ => ?_
  refine meets_spec (alloc.vec.Vec.push_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)) fun l2 e3 => ?_
  refine meets_spec (MoulinMajorityFull.append_spec l2 data (by simp [e3, ed, alloc.vec.Vec.with_capacity]; omega)) fun dt e4 => ?_
  replace e4 : dt.val = [.new U8, v, v'] := by simpa [e3, ed, alloc.vec.Vec.with_capacity] using e4
  have cf : codeFields (D.l.task.rounds.getD D.l.n []) = [.packed 2, .octets D.l.task.partyList, .word 64] := by rw [F]; rfl
  have hw := (word_early (X := X.toTables) A.before).1 n
  have thin : ∀ c ∈ fs.val, c.entry.val.length ≤ 4 ∧ c.other_entry.val.length ≤ 4 := by
    rw [e2]; rintro c (_ | ⟨_, u⟩); exacts [by simp [f3, f4], ⟨(th c u).1, (th c u).2.1⟩]
  have bo := early_boards (dt := dt) e A.before (by split_ifs <;> omega) (by rw [cf, e2, n]; exact .cons f1 fi) (fun c u => (thin c u).2)
    (fun c u => (thin c u).1.trans (by decide)) hw (by
      rw [cf]; rintro (_ | _ | _ | k) g u a <;> simp at u <;> subst u <;> first | exact a.elim | skip
      rw [e4, A.same.2.1, ← nu]; exact fresh_eq 0#usize (by simp) e0)
    (by rw [cf, e2]; exact .cons ⟨by simp [f3, f4], _, f2, hd⟩ (tabled_plain fi.length_eq (by simp)))
    (by rw [cf]; rintro (_ | _ | _ | k) m u a <;> simp at u; omega) (by rw [F]; simp; exact fun _ u v => absurd v u)
    (read_of ⟨f, by simp [e2], by rw [f1.2.2.2.2.1]; nofun⟩ (by rw [F]; simp))
  rw [← bind_pure ((sendOn role true _).run D)]
  refine meets_bind (k := fun r d' => uncurry _ (r, d')) (pk_send A (by omega) (by simp) (sent_plain γ i (by omega)) bo) ?_ fun r d' _ q => ?_
  swap
  · obtain ⟨x, rfl⟩ := endKind_err q
    exact ⟨.Err x, by simp only [plain, bind_tc_ok, uncurry_apply_pair], by cases x <;> first | exact q | (rename_i u; cases u <;> exact q)⟩
  rintro _ d' _ ⟨y, c, r, rfl, la, rfl, A', -⟩
  simp only [plain, bind_tc_ok, uncurry_apply_pair, packed.deal.packed_taking, packed.deal.no_points, secret.Secret.new, LawfulMonad.bind_assoc]
  refine meets_spec (program_layout_spec hd) fun L hL => ?_
  replace la := la.plain (flat_of e bo.1 (.inr ⟨A.before.start, by omega⟩))
  obtain ⟨w0, w1, w2⟩ := word_last hc.batch A.before (.inl n) bo.1 bo.2.1 la.brings
  rw [if_pos ⟨n, ok'.packed⟩] at w0 w1
  rw [if_pos n] at w1 w2
  obtain ⟨s, es, hs⟩ := spec_imp_exists (landed_common_spec la.is la.fits 2#usize (by rw [w0]; simp))
  replace hs : bytes s.val = D.nu := hs.trans w1
  have sl : s.val.length = (64#usize).val := by show _ = 64; rw [← A.before.nu, ← hs]; simp [bytes]
  obtain ⟨h, eh, hh⟩ := spec_imp_exists (held_at la 0#usize (by rw [w0]; simp))
  obtain ⟨m, -, ec⟩ := la.brings
  have h0 : c.held.getD 0 [] = [coverSums D.l.task m] := by rw [ec, Board.cargo, Board.held, show (earlyBoard D D.nu).fields = _ from F]; rfl
  have tl : (landed X.toTables D false c).2.told = coverSums D.l.task m := by
    rw [RunState.told, show (landed X.toTables D false c).2.past.getD 1 {} = c by rw [← n, ← A.past]; exact past_new _ _, h0]; rfl
  refine meets_computes (computes_pure _) ⟨⟨A', fun _ => ⟨_, by rw [tl, ← et]; rfl⟩, by omega⟩, keeps_landed _ c A.next A.past (by omega), _, y, _, rfl, rfl, et ▸ hL,
    ⟨nofun, rfl, rfl, rfl, rfl, nofun, nofun, nofun, nofun⟩, ⟨Array.make 64#usize s.val sl, ?_, ?_⟩, fun _ => ⟨h, eh, by rw [hh, tl]; erw [h0]; simp, ?_⟩⟩
  · rw [es]; exact congrArg ok ((Slice.eq_iff _ _).2 (by simp [Array.to_slice, Array.make]))
  · rw [show (Array.make 64#usize s.val sl).val = s.val by simp [Array.make], hs, ← w2]; exact (if_pos (show D.l.n + 1 = 2 by omega)).symm
  · obtain ⟨-, k1, -, T, B, -⟩ := pack_small hc ok'.packed
    have := mixing_le ok'; have := tied_le ok'; have := start_twelve (t := D.l.task)
    have wd : Packed.width D.l.task ≤ 128 := by
      have : D.l.task.parties.card ≤ 128 := by simpa [Task.partyList] using Out.few hc
      unfold Packed.width; omega
    have : coverCount D.l.task ≤ 2 ^ 25 := by unfold coverCount; nlinarith
    rw [tl, coverSums, plen, size_p]
    have : D.l.task.slots * coverCount D.l.task ≤ 128 * 2 ^ 25 := Nat.mul_le_mul k1 this
    omega
end Refine.MoulinMajorityFull.Coordinator
