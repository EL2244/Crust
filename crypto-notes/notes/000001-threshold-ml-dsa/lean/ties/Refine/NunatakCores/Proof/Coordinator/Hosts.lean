import Refine.NunatakCores.Proof.Coordinator.Knows
import Refine.NunatakCores.Proof.Pool.Room
import Refine.NunatakCores.Proof.Coordinator.Fail
import Refine.NunatakCores.Proof.Coordinator.Carry
import Refine.NunatakCores.Proof.Coordinator.Pass
import Refine.NunatakCores.Proof.View.Limits
import Refine.NunatakCores.Proof.Profile.Roles
import Refine.SeedEngine.Proof.Name
import Refine.Mldsa.Proof.Verify
/-! # A new coordinator, the call for salts, requests and rounds of a batch -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof

theorem ask_loop_spec (S : U32) (dropped both : alloc.vec.Vec U8) (P : alloc.vec.Vec Usize) (n : Usize) (hn : n.val = P.val.length)
    (hP : ∀ j ∈ P.val, j.val < 32) :
    Coordinator.ask_loop ⟨0#usize, n⟩ S dropped P both (alloc.vec.Vec.new _) ⦃ r =>
      strings r.val = (nats P.val).map fun j => if S.val.testBit j then bytes dropped.val else bytes both.val ⦄ := by
  unfold Coordinator.ask_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => v.val.length = k ∧ strings v.val =
    ((nats P.val).take k).map fun j => if S.val.testBit j then bytes dropped.val else bytes both.val) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · intro i it it' v hi e ⟨hl, hv⟩
    have hi' : i.val < P.val.length := by omega
    have hm : P.val.length ≤ Usize.max := P.property
    simp only [Coordinator.ask_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have : j.val < 32 := hP j (hj ▸ List.getElem_mem hi')
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have c := Batch.Proof.bit_one ha hb
    have t : (nats P.val).take (i.val + 1) = (nats P.val).take i.val ++ [j.val] := by
      rw [List.take_add_one, hj]; simp [nats, hi']
    split <;> rename_i d
    · have : S.val.testBit j.val = true := by
        have : b.val = 1 := by rw [d]; rfl
        cases g : S.val.testBit j.val <;> simp_all
      simp only [vec_clone, bind_tc_ok]
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [hw, hl], ?_⟩
      rw [hw, t, List.map_append, ← hv]; simp [strings, this]
    · have : S.val.testBit j.val = false := by
        cases g : S.val.testBit j.val
        · rfl
        · exact absurd (UScalar.eq_of_val_eq (by rw [c, g]; rfl)) d
      simp only [vec_clone, bind_tc_ok]
      step as ⟨w, hw⟩
      refine ⟨_, rfl, by simp [hw, hl], ?_⟩
      rw [hw, t, List.map_append, ← hv]; simp [strings, this]
  · intro it it' v e ⟨_, hv⟩
    simp only [Coordinator.ask_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [hv, hn, List.take_of_length_le (by simp)]⟩

theorem ask_spec (c : Coordinator) (hc : FitCoordinator c) :
    Coordinator.ask c ⦃ r c' => strings r.val = ((board c).ask c).1 ∧ Becomes c c' ((board c).ask c).2 ⦄ := by
  unfold Coordinator.ask
  have big := @usize_big
  have hd : party.MOST_DROPPED.val = 4096 := by simp [party.MOST_DROPPED]
  step as ⟨i, hi⟩
  step as ⟨dropped, h1, l1⟩
  step as ⟨P, hP⟩
  step as ⟨i1, hi1⟩
  step as ⟨both, h2, l2⟩
  step as ⟨i3, h3⟩
  step as ⟨i5, h5⟩
  simp only [deref_val] at h1 l1 h2 l2
  refine spec_bind (extend_spec both _ (by simp only [deref_val]; omega)) fun both1 h4 => ?_
  have hP' : ∀ j ∈ P.val, j.val < 32 := fun j m => by
    have : j.val ∈ Batch.listed c.roles.preparers.val := hP ▸ List.mem_map_of_mem (f := fun x : Usize => x.val) m
    exact List.mem_range.1 (List.mem_of_mem_filter this)
  refine spec_bind (ask_loop_spec _ _ _ P _ (vec_len_val P) hP') fun r hr => (spec_ok _).mpr ?_
  have e3 : i3.val = min c.spent.val.length 2048 := by have := vec_len_val both; omega
  have e5 : i5.val = min c.dropped.val.length 2048 := by have := vec_len_val dropped; omega
  refine ⟨?_, same_refl c, ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, ⟨by simp [e3], by simp [e5]⟩, hc.parts, hc.ready, hc.current,
    hc.ahead, hc.macs, hc.work, by simp [board]⟩, by simp [board, Board.ask, e3, e5]⟩
  rw [hr, hP]
  refine List.map_congr_left fun j _ => ?_
  have : bytes both1.val = bytes both.val ++ bytes dropped.val := by simp [h4]
  split <;> simp [this, h1, h2, board]

theorem group_clone (g : key.Group) : key.Group.Insts.CoreCloneClone.clone g ⦃ r => r = g ⦄ := by
  unfold key.Group.Insts.CoreCloneClone.clone
  step as ⟨p, hp⟩
  simp only [array_clone, vec_clone, bind_tc_ok]
  step as ⟨m, hm⟩
  have : core.array.CloneArray.clone (core.clone.CloneArray 256#usize core.clone.CloneU32) g.t ⦃ r => r = g.t ⦄ := by
    rw [Mldsa.Verifier.clone_cells (core.clone.CloneArray 256#usize _) fun a => Mldsa.Verifier.clone_cells _ (fun _ => rfl) a]; simp
  step as ⟨t, ht⟩
  simp [hp, hm, ht]

variable [X : nunatak_cores.Ext]

theorem founds_holds : Founds := by
  intro W g terms setup S P A hg
  unfold Coordinator.new
  step as ⟨b, hb⟩
  rw [hb.2 hg.row, if_pos rfl]
  step as ⟨b1, h1⟩
  by_cases c1 : Serves terms g.profile
  swap
  · simp [show b1 = false by simpa [c1] using h1, c1]
  rw [h1.2 c1, if_pos rfl, array_ne, bind_tc_ok]
  by_cases c2 : terms.holders = g.holders
  swap
  · simp [c2]
  simp only [c2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
  refine spec_bind (admits_spec S A hg.row) fun b3 h3 => ?_
  by_cases c3 : Approve g.profile S.val A.val
  swap
  · simp [show b3 = false by simpa [c3] using h3, c3]
  rw [h3.2 c3, if_pos rfl]
  refine spec_bind (roles_spec S P hg.row) fun roles h4 => ?_
  refine spec_bind (Mldsa.with_matrix_spec _ _ _ _) fun k ⟨k1, k2⟩ => ?_
  rcases roles with _ | roles
  · simp [show ¬ Admitted g.profile S.val P.val from h4]
  obtain ⟨r1, r2, r3⟩ := h4
  have c4 : Admitted g.profile S.val P.val := r2 ▸ r3 ▸ r1.1
  have hk : k.isSome := k1.2 ⟨(by simpa using hg.pk.1 : _ = 1952), hg.matrix.2.1, hg.matrix.2.2.1⟩
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨k3, k4, k5⟩ := k2 k rfl
  refine spec_bind (group_clone g) fun g' e => ?_
  subst e
  refine spec_bind (limits_spec W g' hg.row hg.t) fun L hL => ?_
  simp only [coordinator.Counts.Insts.CoreDefaultDefault.default, bind_tc_ok, spec_ok, c1, c3, c4, and_self, if_true]
  refine ⟨_, rfl, ⟨hg, ⟨k3, k4, ?_⟩, hL, r1, r2 ▸ c3, by simp, by simp [board], by simp [board], by simp, by simp, .inl rfl, by simp, by simp [board]⟩,
    rfl, rfl, rfl, r2, r3, rfl, rfl, rfl⟩
  have on := k5 _ hg.matrix.2
  refine (Mldsa.isPublic_iff _ _).2 ?_
  have ρ (p : Fips204.Params) (b : Bytes) : (Fips204.pkDecode p b).1 = b.take 32 := by rw [Fips204.pkDecode_form]; rfl
  rw [k3, ρ]
  exact ⟨matrix g', hg.matrix.1, by rw [← hg.tr]; simpa using on⟩


omit X in
theorem cleared_sizes (b : Board) (h : ∀ f ∈ b.current, f.of.names.length ≤ 7) : b.cleared.items.length = b.items.length ∧
    b.cleared.dropped.length ≤ b.dropped.length + 7 ∧ b.cleared.ready = b.ready ∧ b.cleared.closing.length ≤ b.closing.length + 2 ∧
    b.cleared.spent.length ≤ b.spent.length := by
  unfold Board.cleared
  split
  · unfold Board.closeFlights
    rcases e : b.current with _ | f
    · cases b.ahead <;> simp [Board.closeIf, Board.close] <;> omega
    · have := (List.length_filter_le (fun x => decide (placeOf b.items x = none)) f.of.names).trans (h f e)
      cases b.ahead <;> simp [Board.closeIf, Board.close, Board.giveUp, Board.listUnknown] <;> omega
  · simp; omega
omit X in
theorem current_names {c : Coordinator} (hc : FitCoordinator c) : ∀ f ∈ (board c).current, f.of.names.length ≤ 7 := fun f m => by
  obtain ⟨x, mx, rfl⟩ := Option.map_eq_some_iff.1 m
  simpa [live, due] using names_le hc (hc.current x mx)

omit X in
theorem flat_le {α : Type} (l : List (List α)) (m : ℕ) (h : ∀ a ∈ l, a.length ≤ m) : l.flatten.length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x m => h x (List.mem_cons_of_mem _ m)
    have := h a List.mem_cons_self
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul]; omega

omit X in
theorem body_le (o : items.Order) (h : (named o).length ≤ 64) (h' : ∀ a ∈ named o, a.length ≤ 7) (hb : (batchesOf o).length ≤ 255) :
    (body o).length < 2 ^ 20 := by
  have a := flat_le (batchesOf o) 64 fun x m => by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 (mem_firsts.1 m)
    simp only [carried, List.reduceOption_mem_iff, named, List.mem_flatten, List.mem_map] at my
    obtain ⟨_, ⟨a, -, rfl⟩, my⟩ := my
    obtain ⟨z, -, e⟩ := List.mem_map.1 my
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [nameId]
  have b := flat_le (named o) 7 h'
  simp only [body, List.length_append, le_length, parts_length]
  split <;> simp only [List.length_nil, le_length] <;> omega

omit X in
theorem shed_spec (c d : Coordinator) (n flights : Usize) (sd : Same c d) (fd : FitCoordinator d) (hl : d.items.val.length < 2 ^ 31)
    (hn : n.val ≤ 64) (hf : flights.val = 0 ↔ d.current = none ∧ d.ahead = none) :
    (do let b ← alloc.vec.Vec.is_empty Global d.ready
        if b then
          if flights = 0#usize then do
            let b' ← alloc.vec.Vec.is_empty Global d.dropped
            if b' then do
              let i ← 2#usize + d.group.profile.stages
              let j ← n * i
              let (x, v) ← coordinator.last d.items j
              let (_, v') ← coordinator.forget x d.dropped
              ok (core.result.Result.Err Abort.Order, { d with items := v, dropped := v' })
            else ok (core.result.Result.Err Abort.Order, d)
          else ok (core.result.Result.Err Abort.Order, d)
        else ok (core.result.Result.Err Abort.Order, d) :
      Result (core.result.Result (items.Order × seed_engine.name.Request) Abort × Coordinator)) ⦃ r c' =>
      r = .Err .Order ∧ Becomes c c' ((board d).shed c n.val) ⦄ := by
  have big := @usize_big
  have st := fd.group.row.block_eq
  have z : flights = 0#usize ↔ d.current = none ∧ d.ahead = none := ⟨fun e => hf.1 (by rw [e]; rfl), fun e => UScalar.eq_of_val_eq (hf.2 e)⟩
  unfold Board.shed
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, List.isEmpty_iff, z]
  by_cases h : d.ready.val = [] ∧ (d.current = none ∧ d.ahead = none) ∧ d.dropped.val = []
  all_goals have same : ((board d).ready = [] ∧ (board d).current = none ∧ (board d).ahead = none ∧ (board d).dropped = []) ↔
    d.ready.val = [] ∧ (d.current = none ∧ d.ahead = none) ∧ d.dropped.val = [] := by simp [board, and_assoc]
  swap
  · rw [if_neg (mt same.1 h)]
    split_ifs with h1 h2 h3
    · exact absurd ⟨h1, h2, h3⟩ h
    all_goals exact (spec_ok _).2 ⟨rfl, sd, fd, rfl⟩
  rw [if_pos h.1, if_pos h.2.1, if_pos h.2.2, if_pos (same.2 h)]
  step as ⟨i, hi⟩
  have := Nat.mul_le_mul hn (show i.val ≤ 8 by omega)
  step as ⟨j, hj⟩
  step as ⟨x, v, ex, ev⟩
  step with forget_spec x d.dropped (by rw [ex, h.2.2]; simp; omega) as ⟨_, v', _, ev'⟩
  refine ⟨sd, ⟨fd.group, fd.key, fd.limits, fd.roles, fd.approvers, ⟨fd.asked.1, fd.asked.2.trans (by simp [ev'])⟩, fun y m => fd.parts y ?_,
    fd.ready, fd.current, fd.ahead, fd.macs, fd.work, fd.ended⟩, ?_⟩
  · simp only [board, ev, List.map_take] at m ⊢
    exact List.mem_of_mem_take m
  · simp [board, ev, ev', ex, hj, hi, h.2.2, ← sd.1, List.map_take, List.map_drop, List.reverse_take, known, Function.comp_def]
omit X in
theorem order_spec (W : Words64) (c : Coordinator) (n : Usize) (salts : Slice (alloc.vec.Vec U8)) (hc : FitCoordinator c) (hr : Room (board c))
    (hw : c.work = none) (hn : 0 < n.val ∧ n.val ≤ 64) (hs : Sizes (strings salts.val) (preparing c.group.profile) 64) :
    Coordinator.order c n salts ⦃ r c' => if ¬ (board c).cleared.Roomy c n.val then r = .Err .Order ∧ Becomes c c' ((board c).cleared.shed c n.val)
      else ∃ o q, r = .Ok (o, q) ∧
      (o.signers = c.roles.signers ∧ o.approvers = c.approvers ∧ named o = (carry (1 + c.group.profile.stages.val) (board c).cleared.items n.val).2.2) ∧
      (q.kid = c.group.kid ∧ q.setup = c.setup ∧ q.preparers = c.roles.preparers ∧ q.outsiders.val = 0 ∧
        bytes q.body.val = body o ∧ q.salts.val.map (bytes ·.val) = strings salts.val) ∧
      Becomes c c' { (board c).cleared with items := (carry (1 + c.group.profile.stages.val) (board c).cleared.items n.val).1 } ⦄ := by
  unfold Coordinator.order
  have big := @usize_big
  have hm : profile.MOST_ATTEMPTS.val = 64 := by simp [profile.MOST_ATTEMPTS]
  have n0 : ¬ n = 0#usize := fun e => by simp [e] at hn
  have n1 : ¬ n > profile.MOST_ATTEMPTS := by scalar_tac
  simp only [hw, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false, n0, n1]
  refine spec_bind (sized_spec _ _ _) fun b hb => ?_
  rw [hb.2 (by simpa [hc.roles.length] using hs), if_pos rfl]
  obtain ⟨a1, a2⟩ := hc.asked
  obtain ⟨room, -, -⟩ := hr
  simp only [board, List.length_map] at room
  rcases ea : c.asked with ⟨i1, i2⟩
  simp only [ea] at a1 a2 ⊢
  step as ⟨s, hs1, hs2⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun v hv => ?_
  step as ⟨s1, ht1, ht2⟩
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ s1 fun _ _ => rfl) fun v1 hv1 => ?_
  have ev : v.val = c.spent.val.drop i1.val := by rw [← hs1, hv]; rfl
  have ev1 : v1.val = c.dropped.val.drop i2.val := by rw [← ht1, hv1]; rfl
  set d : Coordinator := { c with spent := v, dropped := v1, asked := (0#usize, 0#usize), work := none } with hd
  have f0 : FitCoordinator d := ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, by simp [d], hc.parts, hc.ready, hc.current, hc.ahead, hc.macs,
    by simp [d], hc.ended⟩
  have b0 : board d = { board c with spent := (board c).spent.drop (board c).asked.1, dropped := (board c).dropped.drop (board c).asked.2, asked := (0, 0) } := by
    simp [board, d, ev, ev1, ea, hw, List.map_drop]
  have first : (if core.option.Option.is_none c.mu then Coordinator.close_flights d else ok d : Result Coordinator) ⦃ d1 =>
      Becomes c d1 (board c).cleared ⦄ := by
    rcases e : c.mu with _ | mu
    · simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      refine spec_mono (close_flights_spec d f0 (by simp [d]; omega) (by simp [d, ev1]; omega)) fun d1 ⟨⟨a, b, k⟩, _⟩ => ⟨a, b, ?_⟩
      rw [k, b0, Board.cleared, if_pos (by simp [board, e])]
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, spec_ok]
      exact ⟨same_refl c, f0, by rw [b0, Board.cleared, if_neg (by simp [board, e])]⟩
  refine spec_bind first fun d1 ⟨s1, f1, b1⟩ => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have g1 : d1.group = c.group := s1.1
  have st := hc.group.row.block_eq
  obtain ⟨z1, z2, z3, z4, z5⟩ := cleared_sizes (board c) (current_names hc)
  rw [← b1] at z1 z2 z3 z4 z5
  replace z3 := congrArg List.length z3
  simp only [board, List.length_map] at z1 z2 z3 z4 z5
  have flag {α : Type} (o : Option α) : (UScalar.cast_fromBool .Usize o.isSome).val = o.toList.length := by
    cases o <;> simp
  have c1 := flag d1.current
  have c2 := flag d1.ahead
  have l1 : d1.current.toList.length ≤ 1 := by cases d1.current <;> simp
  have l2 : d1.ahead.toList.length ≤ 1 := by cases d1.ahead <;> simp
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨listed, e3⟩
  refine spec_bind (Usize.mul_spec (x := 2#usize) (by rw [c1]; scalar_tac)) fun i4 e4 => ?_
  refine spec_bind (Usize.add_spec (by rw [c2, e4, c1]; scalar_tac)) fun flights e6 => ?_
  rw [c1] at e4
  rw [c2] at e6
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  step as ⟨held, e8⟩
  have same : HasRoom d1.group.profile held.val n.val ↔ (board c).cleared.Roomy c n.val := by
    rw [← b1, Board.Roomy, g1, e8, e7, e5, e3, e2, e1, e6, e4]; simp [board, Option.toList_map]
  rw [has_room_eq f1.group.row held n (x := held.val) (min_eq_left (by scalar_tac)).symm hn.2, bind_tc_ok]
  by_cases fits : (board c).cleared.Roomy c n.val
  swap
  · rw [if_neg (by simpa [same] using fits)]
    refine spec_mono (shed_spec c d1 n flights s1 f1 (by omega) hn.2 (by rw [e6, e4]; cases d1.current <;> cases d1.ahead <;> simp)) fun ⟨_, _⟩ h => ?_
    rw [uncurry'_pair, if_pos fits, ← b1]
    exact h
  rw [if_pos (by simpa [same] using fits)]
  simp only [if_neg (not_not.2 fits)]
  step as ⟨parts, hp⟩
  rw [g1] at hp
  have i1 : d1.items.val.map known = (board c).cleared.items := congrArg Board.items b1
  refine spec_bind (carried_spec _ n parts hn.2 (by omega) fun x m => ?_) fun ⟨att, s3⟩ ⟨e1, e2⟩ => ?_
  · have := f1.parts (known x) (List.mem_map_of_mem m)
    rw [g1] at this
    exact hp ▸ Nat.lt_one_add_iff.2 this
  have hsal : ∀ x ∈ salts.val, x.val.length = 64 := fun x m => by simpa using hs.2 _ (List.mem_map_of_mem (f := fun y : alloc.vec.Vec U8 => bytes y.val) m)
  step as ⟨ds, hds⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := carry_facts parts.val (board c).cleared.items n.val
  have e1' : att.val.map (fun a => a.val.map (·.map nameId)) = (carry parts.val (board c).cleared.items n.val).2.2 := i1 ▸ e1
  have e2' : s3.val.map known = (carry parts.val (board c).cleared.items n.val).1 := i1 ▸ e2
  refine spec_bind (order_encode_spec W ⟨d1.roles.signers, d1.approvers, att⟩ (by rw [named, e1', c3]; omega)
    (fun a m => by rw [named, e1'] at m; rw [c4 a m]; omega) (by rw [batchesOf, carried, named, e1']; exact c5)) fun v2 h2 => (spec_ok _).mpr ?_
  obtain ⟨-, -, -, u1, -, u2, u3, -⟩ := id s1
  refine ⟨_, _, rfl, by rw [u2], u3, by rw [named, e1', hp], by rw [g1], u1, by rw [u2], rfl, h2, hds, s1,
    ⟨f1.group, f1.key, f1.limits, f1.roles, f1.approvers, f1.asked, fun x m => ?_, f1.ready, f1.current, f1.ahead, f1.macs, f1.work, f1.ended⟩, ?_⟩
  · obtain ⟨y, my, e⟩ := c2 x (e2' ▸ m)
    rw [e]; exact f1.parts y (show y ∈ d1.items.val.map known from i1 ▸ my)
  · rw [← hp, ← e2', ← b1]; rfl

theorem request_spec (W : Words64) (c : Coordinator) (n : Usize) (salts : Slice (alloc.vec.Vec U8)) (hc : FitCoordinator c) (hr : Room (board c))
    (hw : c.work = none) (hn : 0 < n.val ∧ n.val ≤ 64) (hs : Sizes (strings salts.val) (preparing c.group.profile) 64)
    (fits : (board c).cleared.Roomy c n.val) :
    ∃ o request names g, Asks c n.val (strings salts.val) o request names g ∧
      let b := { (board c).cleared with items := (carry (1 + c.group.profile.stages.val) (board c).cleared.items n.val).1 }
      (∀ w rid, batch.Watch.new c.group c.terms request o names g = .ok (.Ok w) → batch.Watch.impl.rid w = .ok rid →
        Coordinator.request c n salts ⦃ r c' =>
          (∃ m, r = .Ok m ∧ bytes m.val = requestBytes request) ∧ Becomes c c' { b with work := some ⟨some w, o, rid⟩ } ⦄) ∧
      ∀ e, batch.Watch.new c.group c.terms request o names g = .ok (.Err e) → Coordinator.request c n salts ⦃ r c' =>
        r = .Err e ∧ Becomes c c' b.fail ⦄ := by
  obtain ⟨⟨r, d⟩, eo, post⟩ := spec_imp_exists (order_spec W c n salts hc hr hw hn hs)
  rw [uncurry'_pair, if_neg (not_not.2 fits)] at post
  obtain ⟨o, q, rfl, ho, hq, sd, fd, bd⟩ := post
  obtain ⟨c1, c2, c3, c4, c5⟩ := carry_facts (1 + c.group.profile.stages.val) (board c).cleared.items n.val
  have st := hc.group.row.block_eq
  have o1 : (named o).length ≤ 64 := by rw [ho.2.2, c3]; exact hn.2
  have o2 : ∀ a ∈ named o, a.length = 1 + c.group.profile.stages.val := fun a m => c4 a (ho.2.2 ▸ m)
  have o3 : ∀ a ∈ named o, a.length ≤ 7 := fun a m => by rw [o2 a m]; omega
  obtain ⟨⟨names, g⟩, eh, h1, h2⟩ := spec_imp_exists (recalled_spec W (alloc.vec.Vec.deref d.items) o o1 o3)
  have i1 : d.items.val.map known = (carry (1 + c.group.profile.stages.val) (board c).cleared.items n.val).1 := congrArg Board.items bd
  simp only [deref_val, i1] at h1 h2
  obtain ⟨g1, -, g2, -⟩ := id sd
  refine ⟨o, q, alloc.vec.Vec.deref names, alloc.vec.Vec.deref g, ⟨ho, hq, by simpa using ⟨h1, h2⟩⟩, fun w rid e1 e2 => ?_, fun e e1 => ?_⟩
  · unfold Coordinator.request
    simp only [eo, bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, eh, g1, g2, e1, e2]
    have l1 : q.body.val.length < 2 ^ 20 := by
      rw [← bytes_length, hq.2.2.2.2.1]; exact body_le o o1 o3 (by rw [batchesOf, carried, ho.2.2]; exact c5)
    have l2 : q.salts.val.length ≤ 31 := by
      have := congrArg List.length hq.2.2.2.2.2
      have := hc.group.row.preparing_le
      have := hc.group.row.n_le
      have := hs.1
      simp only [List.length_map] at *
      omega
    have big := @usize_big
    refine spec_bind (encodeRequest_spec q (by omega)) fun m hm => (spec_ok _).mpr ⟨⟨m, rfl, hm⟩, ?_⟩
    rw [← g1, ← g2]
    refine ⟨sd, ⟨fd.group, fd.key, fd.limits, fd.roles, fd.approvers, fd.asked, fd.parts, fd.ready, fd.current, fd.ahead, fd.macs, ?_, fd.ended⟩, ?_⟩
    · rintro _ ⟨⟩
      exact ⟨o1, g1 ▸ o2⟩
    · rw [g1]; exact congrArg (fun b : Board => { b with work := some ⟨some w, o, rid⟩ }) bd
  · unfold Coordinator.request
    simp only [eo, bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, eh, g1, g2, e1]
    obtain ⟨z1, z2, z3, z4, -⟩ := cleared_sizes (board c) (current_names hc)
    have room := hr.1
    have y1 := congrArg (·.items.length) bd
    have y2 := congrArg (·.dropped.length) bd
    have y3 := congrArg (·.ready.length) bd
    have y4 := congrArg (·.closing.length) bd
    simp only [z3, c1, z1] at y1 y2 y3 y4
    simp only [board, List.length_map] at y1 y2 y3 y4 room z2 z4
    refine spec_bind (fail_spec d fd (by omega)) fun d2 ⟨a, b, k⟩ => (spec_ok _).mpr ⟨rfl, sd.trans a, b, by rw [k, bd]⟩

theorem fail_work (b : Board) (w : Option coordinator.Work) : { b with work := w }.fail = b.fail := rfl

theorem hosts_holds : Hosts := by
  intro W c hc hr
  have room := hr.1
  simp only [board, List.length_map] at room
  have hm : profile.MOST_ATTEMPTS.val = 64 := by simp [profile.MOST_ATTEMPTS]
  refine ⟨ask_spec c hc, fail_spec c hc (by omega), discard_spec c hc (by omega), fun n salts => ?_, fun messages => ?_⟩
  · split_ifs with h1 h2 h3
    · unfold Coordinator.request Coordinator.order
      by_cases a : c.work.isSome
      · simp [core.option.Option.is_some, a, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      by_cases b : n = 0#usize
      · simp [core.option.Option.is_some, a, b, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      have d : n > profile.MOST_ATTEMPTS := by
        have : n.val ≠ 0 := fun e => b (UScalar.eq_of_val_eq e)
        scalar_tac
      simp [core.option.Option.is_some, a, b, d, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · push Not at h1
      exact request_spec W c n salts hc hr (by simpa using h1.1) ⟨by omega, h1.2.2⟩ h2 h3
    · push Not at h1
      obtain ⟨⟨r, d⟩, eo, post⟩ := spec_imp_exists (order_spec W c n salts hc hr (by simpa using h1.1) ⟨by omega, h1.2.2⟩ h2)
      rw [uncurry'_pair, if_pos h3] at post
      obtain ⟨rfl, post⟩ := post
      unfold Coordinator.request
      simp only [eo, bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      exact (spec_ok _).2 ⟨rfl, post⟩
    · push Not at h1
      unfold Coordinator.request Coordinator.order
      have n0 : ¬ n = 0#usize := fun e => by simp [e] at h1
      have n1 : ¬ n > profile.MOST_ATTEMPTS := by scalar_tac
      obtain ⟨b, e, hb⟩ := spec_imp_exists (sized_spec salts (alloc.vec.Vec.len c.roles.order) 64#usize)
      have : b = false := by simpa [hc.roles.length, h2] using hb
      subst this
      simp [core.option.Option.is_some, h1.1, n0, n1, e, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · unfold Coordinator.batch
    rcases ew : c.work with _ | w
    · simp
    rcases ev : w.watch with _ | watch
    · simp [ev]
    simp only [Option.bind_some, ev, Option.map_some]
    intro answer watch' e
    have fd : FitCoordinator { c with work := some { w with watch := some watch' } } :=
      ⟨hc.group, hc.key, hc.limits, hc.roles, hc.approvers, hc.asked, hc.parts, hc.ready, hc.current, hc.ahead, hc.macs,
        by rintro _ ⟨⟩; exact hc.work w ew, hc.ended⟩
    rcases answer with replies | why
    · intro seen e2
      rcases seen with _ | s
      · simp only [e, e2, uncurry_apply_pair, bind_tc_ok, spec_ok]
        exact ⟨rfl, same_refl c, fd, rfl⟩
      · obtain ⟨b, eb, hb⟩ := spec_imp_exists (knows_spec { c with work := some { w with watch := some watch' } } s.digest)
        dsimp only
        split
        · obtain rfl : b = true := hb.2 ‹_›
          simp only [e, e2, eb, uncurry_apply_pair, bind_tc_ok, if_true]
          exact spec_bind (fail_spec _ fd (by simp; omega)) fun d ⟨a, b, k⟩ => (spec_ok _).mpr ⟨rfl, a, b, k⟩
        intro hs
        obtain rfl : b = false := by simpa using mt hb.1 ‹_›
        simp only [e, e2, eb, uncurry_apply_pair, bind_tc_ok, Bool.false_eq_true, if_false]
        exact spec_bind (pass_spec W _ w { w with watch := some watch' } s (board c) rfl ⟨rfl, rfl⟩ rfl fd hr hs) fun d ⟨a, b, k⟩ => (spec_ok _).mpr ⟨rfl, a, b, k⟩
    · simp only [e, uncurry_apply_pair, bind_tc_ok]
      exact spec_bind (fail_spec _ fd (by simp; omega)) fun d ⟨a, b, k⟩ => (spec_ok _).mpr ⟨rfl, a, b, k⟩

end Refine.NunatakCores.Proof.Coord
