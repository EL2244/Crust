import Refine.Yedoma.Proof.Keygen.FollowHolderRound
import Refine.Yedoma.Proof.Key
import Refine.SeedEngine.Proof.Name
/-! # The calls of a holder follow their steps -/
namespace Refine.Yedoma.Proof.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Keygen Deal
open _root_.seed_engine (Abort)
open Refine.SeedEngine (Matches Words64)
open Common (q Fq)
set_option linter.unusedSectionVars false
variable [X : Engine] (W : Words64) (B : BelowRun) {c : keygen.Keygen} {L : Layout} (hl : IsLayout c.layout L) {r r' : X.Run}
include W B hl

theorem round_follows (k) (reply : Slice U8) {o h} (run : (holder c L).round k reply = some (o, h)) :
    keygen.Keygen.round c k reply ⦃ res c' => c'.layout = c.layout ∧ Matches Same res o ∧ Ends o (holder c' L) h ⦄ := by
  unfold keygen.Keygen.round
  obtain ⟨p, t, su, me, lay, wait, rn, dr, kp, lg, sh⟩ := c
  cases rn with
  | none =>
    cases run
    simp only [core.option.Option.take, core.option.Option.ok_or, bind_tc_ok, uncurry_apply_pair, try_err, residual]
    exact spec_of_eq rfl ⟨rfl, rfl, rfl⟩
  | some r =>
    simp only [Holder.round, holder, Option.elim, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨⟨o1, r1⟩, e1, run⟩ := run
    obtain ⟨a, _, e1, e2⟩ := run_map.1 e1
    cases e2
    have f1 : yedoma.seed_engine.run.Run.take r k reply = ok (a, r1) := (run_answers.1 e1).2
    simp only [core.option.Option.take, core.option.Option.ok_or, try_ok, bind_tc_ok, uncurry_apply_pair, f1]
    cases a with
    | Err e =>
      cases run
      simp only [try_err, residual, bind_tc_ok]
      exact spec_of_eq rfl ⟨rfl, rfl, rfl⟩
    | Ok u =>
      simp only [outcome, Option.bind_eq_some_iff] at run
      obtain ⟨⟨⟨o2, h2⟩, r2⟩, e2, run⟩ := run
      simp only [try_ok]
      step with work_follows W B (c := ⟨p, t, su, me, lay, wait, none, dr, kp, lg, sh⟩) hl e2 as ⟨res, c', r3, e4, e5, e6, e7⟩
      subst e4
      cases res <;> cases o2 <;> simp only [Matches] at e6
      · simp only [Option.bind_eq_some_iff] at run
        obtain ⟨⟨o3, r4⟩, e8, run⟩ := run
        cases run
        obtain ⟨b, _, e8, e9⟩ := run_map.1 e8
        cases e9
        have f2 : yedoma.seed_engine.run.Run.send r3 k = ok (b, r4) := (run_answers.1 e8).2
        replace e7 : holder c' L = h2 := e7
        subst e7
        simp only [try_ok, bind_tc_ok, f2, uncurry_apply_pair]
        cases b with
        | Ok v =>
          simp only [try_ok]
          exact spec_of_eq rfl ⟨e5, rfl, rfl⟩
        | Err e =>
          simp only [try_err, residual, bind_tc_ok]
          exact spec_of_eq rfl ⟨e5, rfl, rfl⟩
      · cases run
        simp only [try_err, residual, bind_tc_ok]
        exact spec_of_eq rfl ⟨e5, e6, e7⟩

omit B hl in
theorem join_follows (k s P) (b : Slice U8) {o h} (run : (holder c L).join k s P (bytes b.val) = some (o, h)) :
    keygen.Keygen.join c k s P b ⦃ res c' => c'.layout = c.layout ∧ Matches Same res o ∧ Ends o (holder c' L) h ⦄ := by
  unfold keygen.Keygen.join
  step with SeedEngine.Proof.decodeRequest_spec b as ⟨x, hx⟩
  unfold Holder.join request at run
  cases x with
  | Err e =>
    rw [dif_neg hx.2] at run
    cases run
    simp only [try_err, residual, bind_tc_ok]
    exact spec_of_eq rfl ⟨rfl, hx.1, rfl⟩
  | Ok q =>
    have ex : ∃ r, SeedEngine.Formed r ∧ SeedEngine.requestBytes r = bytes b.val := ⟨q, hx⟩
    have eq : ex.choose = q := ((SeedEngine.Proof.requests_holds W).2.2.2 _ _ [] [] ex.choose_spec.1 hx.1
      (by simp only [SeedEngine.nameInput, ex.choose_spec.2, hx.2])).1
    rw [dif_pos ex, eq] at run
    simp only [try_ok] at run ⊢
    step as ⟨e, he⟩
    split at run
    · rename_i hb
      rw [if_pos (by simp [he, hb])]
      obtain ⟨y, ey, e1⟩ := Option.map_eq_some_iff.1 run
      cases e1
      unfold Play.start at ey
      rw [if_pos (by simp [lanes])] at ey
      obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 ey
      have f : yedoma.seed_engine.run.Run.start k s q (Std.Array.empty U8).to_slice P = ok a := by
        rw [show (Std.Array.empty U8).to_slice = slice (unbytes []) from slice_ext (by rw [slice_val (by simp)]; rfl)]
        exact returns_eq_some.1 ea
      simp only [lift, bind_tc_ok, f]
      rcases a with ⟨r, v⟩ | e
      · simp only [try_ok, uncurry_apply_pair]
        exact spec_of_eq rfl ⟨rfl, rfl, rfl⟩
      · simp only [try_err, residual, bind_tc_ok]
        exact spec_of_eq rfl ⟨rfl, rfl, rfl⟩
    · rename_i hb
      rw [if_neg (by simp [he, hb])]
      cases run
      exact spec_of_eq rfl ⟨rfl, rfl, rfl⟩

theorem step_follows (k) (hk : SeedEngine.Either k) (b : Slice U8) :
    Follows (keygen.Keygen.step c k b) ((holder c L).step k b) (Matches Same) IsHolder := by
  intro o₀ h run
  obtain ⟨⟨o, h'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 run
  cases e2
  have next : keygen.Keygen.next c k b ⦃ res c' => c'.layout = c.layout ∧ Matches Same res o ∧ Ends o (holder c' L) h' ⦄ := by
    unfold keygen.Keygen.next
    simp only [core.option.Option.take, uncurry_apply_pair]
    step with SeedEngine.Proof.Sealed.delta_spec W hk.fit.by hk.marks.1 as ⟨z, ez⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) z.val () = ok z.val.to_slice
      from rfl, bind_tc_ok]
    step with SeedEngine.Proof.same_spec as ⟨g, eg⟩
    have eg' : g = true ↔ SeedEngine.Seal.delta k = (holder c L).setup := by rw [eg, Array.val_to_slice, ← ez, deref_val]; exact bytes_inj.symm
    split
    · rename_i hg
      rw [if_neg (by simpa using eg'.1 hg)] at e1
      cases hw : c.waiting with
      | none =>
        simp only [holder, hw, Option.elim] at e1
        exact round_follows W B (c := { c with waiting := none }) hl k b e1
      | some w =>
        simp only [holder, hw, Option.elim] at e1
        exact join_follows W (c := { c with waiting := none }) k w.1 w.2 b e1
    · rename_i hg
      rw [if_pos fun h => hg (eg'.2 h)] at e1
      cases e1
      exact spec_of_eq rfl ⟨rfl, rfl, rfl⟩
  unfold keygen.Keygen.step
  step with next as ⟨res, c', e3, e4, e5⟩
  step as ⟨g, eg⟩
  cases res <;> cases o <;> simp only [Matches] at e4
  · rw [if_neg (by simp [eg])]
    replace e5 : holder c' L = h' := e5
    subst e5
    exact spec_of_eq rfl ⟨e4, e3 ▸ hl, rfl⟩
  · rw [if_pos (by simp [eg])]
    replace e5 : (holder c' L).stop = h'.stop := e5
    simp only [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize, wipe, bind_tc_ok]
    refine spec_of_eq rfl ⟨e4, ?_⟩
    change IsHolder _ h'.stop
    rw [← e5]
    exact ⟨e3 ▸ hl, rfl⟩

omit W B hl in
theorem moved_follows (slots : Slice keygen.Slot) (i : Usize) (out : alloc.vec.Vec U32) (hs : slots.val.length ≤ 32)
    (ho : out.val.length < lanes) {m} (run : (((slots.val.map Slot.of).filterMap (·.inShort)).mapM
      (fun w => do Play.residues 1021 (← entry w.2 i.val)) : Play.Plays _) r = some (m, r')) :
    keygen.moved_to r slots i out ⦃ v => nats v.val = nats out.val ++ m.flatten ⦄ := by
  have := big
  simp only [lanes] at ho
  unfold keygen.moved_to keygen.moved_to_loop
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec U32) => v.val.length ≤ out.val.length + k * 2 ^ 24 ∧ ∃ rest,
    (((slots.val.drop k).map Slot.of).filterMap (·.inShort)).mapM (fun w => do Play.residues 1021 (← entry w.2 i.val) : _ → Play.Plays _) r =
      some (rest, r') ∧ nats v.val ++ rest.flatten = nats out.val ++ m.flatten) _ _ _ _ ⟨by simp, m, by simpa using run, rfl⟩ ?_ ?_
  · rintro k it it' v - hk e ⟨lv, rest, run, ev⟩
    have hk' : k.val < slots.val.length := by simpa using hk
    rw [List.drop_eq_getElem_cons hk', List.map_cons, List.filterMap_cons] at run
    simp only [keygen.moved_to_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    rw [← ex] at run
    cases hx : x.short with
    | none =>
      simp only [Slot.of, hx, Option.map_none] at run
      exact spec_of_eq rfl (.inl ⟨_, rfl, lv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _), rest, run, ev⟩)
    | some w =>
      obtain ⟨w1, w2⟩ := w
      simp only [Slot.of, hx, Option.map_some] at run
      obtain ⟨b, t, e1, rest', t', e2, e3⟩ := run_mapM_cons.1 run
      cases e3
      obtain ⟨a, _, e4, e5⟩ := run_bind.1 e1
      obtain ⟨ha, e4⟩ := run_entry.1 e4
      cases e4
      obtain ⟨e6, s, fs, rfl, ls, -⟩ := residues_run e5
      subst t
      simp only [lanes] at ls
      simp only [uncurry_apply_pair]
      step as ⟨y, ey⟩
      simp only [ey, fs, bind_tc_ok]
      step with extend32 v s (by omega) as ⟨o, eo⟩
      exact .inl ⟨_, rfl, by simp [eo]; omega, rest', e2, by simpa [eo] using ev⟩
  · rintro it it' v e ⟨-, rest, run, ev⟩
    rw [List.drop_of_length_le (by simp)] at run
    cases run
    simp only [keygen.moved_to_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa using ev⟩

omit W B hl X in
theorem tag_of_bytes (a : Tag) : tagOf (bytes a.val) = a := by
  apply Std.Array.ext
  apply bytes_injective
  have : a.val.length = 64 := a.property
  exact (bytes_arr _ _).trans (ofFn_fix 64 _ (by simp [this]))

theorem finish_follows (b : Slice U8) : Tells (keygen.Keygen.finish c b) ((holder c L).finish b)
    (Matches fun x s => GroupSound x.group ∧ Share.of x = s) := by
  intro o run
  unfold keygen.Keygen.finish
  have er : L.rho = c.layout.rho ∧ L.t = c.layout.t.val := by rw [hl.2.2.2.2.2]; exact ⟨rfl, rfl⟩
  cases hr : c.run with
  | none =>
    simp only [Holder.finish, holder, hr, Option.elim] at run
    cases run
    simp only [core.option.Option.take, core.option.Option.ok_or, bind_tc_ok, uncurry_apply_pair, try_err, residual]
    exact spec_of_eq rfl rfl
  | some r =>
    have e0 : (holder c L).run = some r := hr
    simp only [Holder.finish, e0, Option.elim, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨⟨o1, r1⟩, e1, run⟩ := run
    obtain ⟨a, _, e1, e2⟩ := run_map.1 e1
    cases e2
    have f1 : yedoma.seed_engine.run.Run.finish r b = ok (a, r1) := (run_answers.1 e1).2
    simp only [core.option.Option.take, core.option.Option.ok_or, try_ok, bind_tc_ok, uncurry_apply_pair, f1]
    cases a with
    | Err e =>
      cases run
      simp only [try_err, residual]
      exact spec_of_eq rfl rfl
    | Ok last =>
      obtain ⟨⟨o2, r2⟩, sh, e3⟩ := Option.map_eq_some_iff.1 run
      clear run
      replace run : (holder c L).share last r1 = some (o2, r2) := sh
      cases e3
      simp only [Holder.share, run_bind, run_shown, run_lift, run_need] at run
      obtain ⟨_, _, e0, t, _, ⟨et, e1⟩, _, _, e2, w, _, ⟨ew, e3⟩, _, _, ⟨⟨h4, ht, hs, hh⟩, e4⟩, run⟩ := run
      cases e0; cases e1; cases e2; cases e3; cases e4
      obtain ⟨s, fs, rfl⟩ := shown_bits ew
      replace fs : yedoma.seed_engine.run.Run.public_bits r1 c.layout.rho = ok s := er.1 ▸ fs
      simp only [try_ok]
      step with ((B.pieces W).2.2.1 r1 (alloc.vec.Vec.deref c.layout.t)).2 t (by rw [deref_val, ← er.2]; exact et) as ⟨v, ev, hq, _⟩
      subst ev
      simp only [fs, bind_tc_ok]
      unfold keygen.group
      step with SeedEngine.Proof.key_name_spec last as ⟨kid, ekid⟩
      step with group_loop_spec (alloc.vec.Vec.deref v) _ (by simpa using ht) as ⟨ps, eps⟩
      rw [deref_val] at eps
      step with seed_spec s h4 as ⟨rho, erho⟩
      step with (B.groups W).1 c.profile c.terms.holders kid rho ps (by rw [eps]; exact ⟨ht, hq⟩) as ⟨g, eg⟩
      rw [erho, eps, ← tag_of_bytes kid, ekid] at eg
      split at run
      · rename_i hx
        rw [if_pos (by exact hx)] at eg
        cases eg
        rename_i g hg
        obtain ⟨sv, r3, e5, e6⟩ := run_bind.1 run
        obtain ⟨_, _, e7, e6⟩ := run_bind.1 e6
        obtain ⟨formed, e7⟩ := run_need.1 e7
        cases e7; cases e6
        simp only [try_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, Array.to_slice_mut,
          uncurry_apply_pair]
        step as ⟨lg, elg⟩
        have hsl := hl.2.2.2.1
        have := big
        have loop : keygen.Keygen.finish_loop ⟨0#usize, c.layout.slots.len⟩ c.layout.slots c.short r1 (alloc.vec.Vec.new _) ⦃ v2 =>
            v2.val.map (nats ·.val) = sv ⦄ := by
          unfold keygen.Keygen.finish_loop
          refine map_follows _ _ _ (fun v y t => v.val.map (nats ·.val) = y ∧ t = r1) _ _ _ (by simp [holder, slots_eq hl]) e5 ⟨rfl, rfl⟩ ?_ ?_
          · rintro i it it' v y t z u hi e hy ⟨rfl, rfl⟩ run
            obtain ⟨m, t', e8, e9⟩ := run_bind.1 run
            cases e9
            have e10 : u = t := Still.mapM (fun w => .bind (.entry _ _) fun _ => .reads _ _) _ _ _ e8
            replace hh : c.short.val.val.length < 2 ^ 24 := by simpa [holder, secret, lanes] using hh
            simp only [holder, slots_eq hl, List.getElem_range, List.length_range, List.length_map] at e8 hi hy
            simp only [keygen.Keygen.finish_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
            step with extend32 (alloc.vec.Vec.with_capacity U32 profile.KEY) (alloc.vec.Vec.deref c.short.val) (by simp) as ⟨p1, ep1⟩
            step with moved_follows (alloc.vec.Vec.deref c.layout.slots) i p1 (by simpa using hsl) (by simpa [ep1, lanes] using hh)
              (by rw [deref_val]; exact e8) as ⟨p2, ep2⟩
            step as ⟨o, eo⟩
            exact ⟨_, rfl, by simp [eo, ep2, ep1, holder, secret], e10⟩
          · rintro it it' v e h
            simpa [keygen.Keygen.finish_loop.body, e] using h.1
        step with loop as ⟨v2, ev2⟩
        have el : lg.val = c.long.val.val := by rw [← deref_val c.long.val, elg]; rfl
        step with bind_spec W (x := ⟨g, c.me, lg, v2, .Run, Array.repeat 64#usize 0#u8⟩) ⟨hg.1, by
          simp only [Share.of, hg.2, ev2, el, holder, secret, tagOf_nil], formed⟩ .Run (alloc.vec.Vec.deref c.setup.val) as ⟨y, hy⟩
        rw [deref_val] at hy
        exact ⟨hy.1, hy.2.1⟩
      · rename_i hx
        rw [if_neg (by exact hx)] at eg
        cases eg
        cases run
        simp only [try_err, residual, bind_tc_ok]
        exact spec_of_eq rfl rfl

omit hl in
theorem holder_follows (c h) (hh : IsHolder c h) : Tells (keygen.Keygen.waits_for_verdict c) h.waits Eq ∧ ∀ b : Slice U8,
    (∀ k, SeedEngine.Either k → Follows (keygen.Keygen.step c k b) (h.step k b) (Matches Same) IsHolder) ∧
    Tells (keygen.Keygen.finish c b) (h.finish b) (Matches fun x s => GroupSound x.group ∧ Share.of x = s) := by
  obtain ⟨hl, eh⟩ := hh
  replace eh : h = holder c h.layout := eh
  generalize h.layout = L at hl eh
  subst eh
  refine ⟨fun a run => ?_, fun b => ⟨fun k hk => step_follows W B hl k hk b, finish_follows W B hl b⟩⟩
  unfold keygen.Keygen.waits_for_verdict
  cases hr : c.run with
  | none =>
    simp only [Holder.waits, holder, hr, Option.elim] at run
    cases run
    exact spec_of_eq rfl rfl
  | some r =>
    simp only [Holder.waits, holder, hr, Option.elim] at run
    obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 run
    obtain ⟨b, fb, gb, -⟩ := run_reads.1 ey
    exact spec_of_eq fb (Option.some.inj gb)

end Refine.Yedoma.Proof.Keygen
