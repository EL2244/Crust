import Refine.Serac.Proof.Coordinator.Plans
import Refine.Serac.Proof.Coordinator.Messages
import Refine.NunatakCores.Proof.Coordinator.Hosts
/-! # A new coordinator, the call for salts and requests -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof (encodeRequest_spec nameRequest_spec)
open Refine.NunatakCores (mem_firsts parts_length)
open Refine.NunatakCores.Proof.Coord (flat_le)
theorem ask_loop_spec (S : U32) (dropped both : alloc.vec.Vec U8) (n : Usize) (hn : n.val ≤ 32) :
    Coordinator.ask_loop ⟨0#usize, n⟩ S dropped both (alloc.vec.Vec.new _) ⦃ r =>
      strings r.val = (List.range n.val).map fun j => if S.val.testBit j then bytes dropped.val else bytes both.val ⦄ := by
  unfold Coordinator.ask_loop
  have big := usize_big
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => strings v.val =
    (List.range k).map fun j => if S.val.testBit j then bytes dropped.val else bytes both.val) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length = i.val := by simpa [strings] using congrArg List.length hv
    simp only [Coordinator.ask_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have c := Batch.Proof.bit_one ha hb
    rw [List.range_succ, List.map_append, ← hv]
    split <;> rename_i d
    · have : S.val.testBit i.val = true := by
        have : b.val = 1 := by rw [d]; rfl
        cases g : S.val.testBit i.val <;> simp_all
      simp only [vec_clone, bind_tc_ok]
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by simp [hw, strings, this]⟩
    · have : S.val.testBit i.val = false := by
        cases g : S.val.testBit i.val
        · rfl
        · exact absurd (UScalar.eq_of_val_eq (by rw [c, g]; rfl)) d
      simp only [vec_clone, bind_tc_ok]
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by simp [hw, strings, this]⟩
  · intro it it' v e hv
    simp only [Coordinator.ask_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hv⟩

theorem ask_spec (c : Coordinator) (hc : FitCoordinator c) :
    Coordinator.ask c ⦃ r c' => strings r.val = ((board c).ask c).1 ∧ Becomes c c' ((board c).ask c).2 ⦄ := by
  unfold Coordinator.ask
  have big := usize_big
  have hd : party.MOST_DROPPED.val = 2048 := by simp [party.MOST_DROPPED]
  step as ⟨i, hi⟩
  step as ⟨dropped, h1, l1⟩
  step as ⟨i1, hi1⟩
  step as ⟨both, h2, l2⟩
  step as ⟨i3, h3⟩
  step as ⟨i5, h5⟩
  have e0 : i.val = 1024 := by omega
  have e1 : i1.val = 1024 := by omega
  simp only [deref_val, e0, e1] at h1 l1 h2 l2
  refine spec_bind (extend_spec both _ (by simp only [deref_val]; omega)) fun both1 h4 => ?_
  have hn : c.terms.n.val = N c.group.profile := congrArg (·.val) hc.terms.1
  have := hc.group.row.sizes
  refine spec_bind (ask_loop_spec _ _ _ _ (by omega)) fun r hr => (spec_ok _).mpr ?_
  have e3 : i3.val = min c.spent.val.length 1024 := by have := vec_len_val both; omega
  have e5 : i5.val = min c.dropped.val.length 1024 := by have := vec_len_val dropped; omega
  refine ⟨?_, same_refl c, { hc with asked := ⟨by simp [e3], by simp [e5]⟩ }, by simp [board, Board.ask, e3, e5]⟩
  rw [hr, hn]
  refine List.map_congr_left fun j _ => ?_
  have : bytes both1.val = bytes both.val ++ bytes dropped.val := by simp [h4]
  split <;> simp [this, h1, h2, board]

theorem group_clone (g : key.Group) : key.Group.Insts.CoreCloneClone.clone g ⦃ r => r = g ⦄ := by
  unfold key.Group.Insts.CoreCloneClone.clone
  step as ⟨p, hp⟩
  simp only [array_clone, vec_clone, bind_tc_ok]
  have : core.array.CloneArray.clone (core.clone.CloneArray 256#usize core.clone.CloneU32) g.t ⦃ r => r = g.t ⦄ := by
    rw [Mldsa.Verifier.clone_cells (core.clone.CloneArray 256#usize _) fun a => Mldsa.Verifier.clone_cells _ (fun _ => rfl) a]; simp
  step as ⟨t, ht⟩
  step as ⟨m, hm⟩
  simp [hp, hm, ht]
/-- The set of all n holders. -/
theorem all_eq (n : Usize) (h : n.val ≤ 25) : ∃ i all : U32, 1#u32 <<< n = ok i ∧ i - 1#u32 = ok all ∧ all.val = 2 ^ n.val - 1 := by
  have : (1#u32 <<< n : Result U32) ⦃ i => i.val = 2 ^ n.val ⦄ := by
    step as ⟨i, hi⟩
    rw [hi, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
    rw [show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨i, e, hi⟩ := spec_imp_exists this
  have pos := Nat.two_pow_pos n.val
  have : (i - 1#u32 : Result U32) ⦃ a => a.val = 2 ^ n.val - 1 ⦄ := by
    step as ⟨a, ha⟩
    omega
  obtain ⟨a, e', ha⟩ := spec_imp_exists this
  exact ⟨i, a, e, e', ha⟩

theorem body_le {p : Profile} {S : U32} {n : ℕ} {task : order.Task} (hs : stages p ≤ 3) (h : Formed p S n task) :
    (body ⟨S, task⟩).length < 2 ^ 20 := by
  cases task with
  | Attempts τ all =>
    have a := flat_le (batchesOf ⟨S, .Attempts τ all⟩) 64 fun x m => by
      obtain ⟨y, my, rfl⟩ := List.mem_map.1 (mem_firsts.1 m)
      exact (named_64 y my).le
    have b := flat_le (named ⟨S, .Attempts τ all⟩) 4 fun x m => by rw [h.parts.2 x m]; omega
    have := h.parts.1
    have := h.few
    simp only [body, List.length_append, le_length, parts_length]
    omega
  | Nonces m pool => cases pool <;> simp [body]
  | Kits m => simp [body]

variable [X : serac.Ext]

omit X in
theorem founds_holds : Founds := by
  intro W g terms S hg
  unfold Coordinator.new
  have sizes := hg.row.sizes
  have pos : 0 < T g.profile := by omega
  obtain ⟨i, all, e1, e2, ha⟩ := all_eq g.profile.cores.n (show N _ ≤ 25 by omega)
  simp only [e1, e2, bind_tc_ok]
  refine spec_bind (roles_spec W S all 0#usize hg.row) fun roles h4 => ?_
  refine spec_bind (Mldsa.with_matrix_spec _ _ _ _) fun k ⟨k1, k2⟩ => ?_
  rcases roles with _ | roles
  · have : ¬ Chosen g.profile S.val := fun c => h4 ⟨c, ha, pos⟩
    simp [this]
  have c0 : Chosen g.profile S.val := h4.1
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
  step as ⟨b1, h1⟩
  by_cases c1 : Serves terms g.profile.cores
  swap
  · simp [show b1 = false by simpa [c1] using h1, c1]
  rw [h1.2 c1, if_pos rfl, array_ne, bind_tc_ok]
  by_cases c2 : terms.holders = g.holders
  swap
  · simp [c2, Ne.symm c2]
  simp only [c2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
  have hk : k.isSome := k1.2 ⟨(by simpa using hg.pk.1 : _ = 1952), hg.matrix.2.1, hg.matrix.2.2.1⟩
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨k3, k4, k5⟩ := k2 k rfl
  refine spec_bind (group_clone g) fun g' e => ?_
  subst e
  refine spec_bind (limits_spec W hg.row) fun L hL => ?_
  simp only [coordinator.Counts.Insts.CoreDefaultDefault.default, Pair.Insts.CoreDefaultDefault.default, bind_tc_ok, spec_ok, c0, c1, and_self, if_true]
  refine ⟨_, rfl, ⟨hg, ⟨k3, k4, ?_⟩, c1, hL.1, c0, pos, by simp, by simp, by simp, by simp [board], by simp, by simp, by simp⟩,
    rfl, rfl, rfl, rfl, rfl, hL.2⟩
  have on := k5 _ hg.matrix.2
  refine (Mldsa.isPublic_iff _ _).2 ?_
  have ρ (p : Fips204.Params) (b : Bytes) : (Fips204.pkDecode p b).1 = b.take 32 := by rw [Fips204.pkDecode_form]; rfl
  rw [k3, ρ]
  exact ⟨matrix g', hg.matrix.1, by rw [← hg.tr]; simpa using on⟩

theorem kits_left_spec (l : Slice coordinator.Kits) (h : ∀ s ∈ l.val, s.free.val.length ≤ 1024) (hl : l.val.length < 2 ^ 30) (W : Words64) :
    coordinator.kits_left l ⦃ r => r.val = ((l.val.map stock).map (·.free.length)).sum ∧ r.val ≤ 1024 * l.val.length ⦄ := by
  have big := NunatakCores.Proof.Keys.umax W
  unfold coordinator.kits_left coordinator.kits_left_loop
  refine index_loop _ (fun k (x : Usize) => x.val = (((l.val.map stock).map (·.free.length)).take k).sum ∧ x.val ≤ 1024 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.kits_left_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    have := h k (hk ▸ List.getElem_mem _)
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_, by simp at hy; omega⟩
    rw [List.sum_take_succ _ _ (by simpa using hi), ← h1, hy]
    simp [stock, hk]
  · rintro it it' x e ⟨h1, h2⟩
    simp only [coordinator.kits_left_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp)], by simpa using h2⟩
theorem wholes_spec (l : Slice order.Name) : coordinator.wholes l ⦃ r =>
    r.val = (l.val.map nameId).countP (·.2 = 65535) ∧ r.val ≤ l.val.length ⦄ := by
  unfold coordinator.wholes coordinator.wholes_loop
  refine spec_mono (count_loop _ (·.2 = 65535) (l.val.map nameId) _ (by simp) ?_ ?_) fun r e => ⟨e, e ▸ List.countP_le_length.trans (by simp)⟩
  · intro i it it' x hi hx e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.wholes_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    · rw [flag_val]; split <;> omega
    exact ⟨_, rfl, by rw [hy, flag_val]; simp [nameId, hk, pool.WHOLE, UScalar.eq_equiv]⟩
  · intro it it' x e
    simp [coordinator.wholes_loop.body, e]
/-- The end of full, on the count of what is held. -/
theorem over_spec (W : Words64) (c : Coordinator) (want : Want) (n i8 : Usize) (hc : FitCoordinator c) (few : i8.val < 2 ^ 43) :
    (do let b ← coordinator.Want.Insts.CoreCmpPartialEqWant.eq want .Attempts
        let each ← if b then 1#usize + c.group.profile.cores.stages else ok 1#usize
        if n > party.MOST_HELD then ok true else do
          let i18 ← each * n
          let i19 ← i8 + i18
          let b1 ← coordinator.Want.Insts.CoreCmpPartialEqWant.eq want .Kits
          let i20 ← lift (UScalar.cast_fromBool .Usize b1)
          let i21 ← i19 + i20
          ok (decide (i21 > party.MOST_HELD)) : Result Bool) ⦃ r => (r = true ↔ 8192 < i8.val +
      match want with | .Attempts => (1 + stages c.group.profile) * n.val | .Nonces => n.val | .Kits => n.val + 1) ⦄ := by
  have big := NunatakCores.Proof.Keys.umax W
  have st := hc.group.row.stages
  have hm : party.MOST_HELD.val = 8192 := by simp [party.MOST_HELD]
  have eq (a b : Want) : coordinator.Want.Insts.CoreCmpPartialEqWant.eq a b = ok (decide (a = b)) := by
    cases a <;> cases b <;> simp [coordinator.Want.Insts.CoreCmpPartialEqWant.eq, read_discriminant, coordinator.Want.read_discriminant]
  simp only [eq, bind_tc_ok, lift]
  refine spec_bind (Pₘ := fun e : Usize => e.val = if want = .Attempts then 1 + stages c.group.profile else 1) ?_ fun each he => ?_
  · split <;> rename_i w
    · step as ⟨y, hy⟩
      simp_all [stages]
    · simp_all
  have pos : 1 ≤ each.val ∧ each.val ≤ 4 := by split at he <;> omega
  have flag : (UScalar.cast_fromBool .Usize (decide (want = .Kits))).val = if want = .Kits then 1 else 0 := by
    rw [flag_val]; simp
  split
  · have : n.val ≤ each.val * n.val := Nat.le_mul_of_pos_left _ pos.1
    have : 8192 < n.val := by scalar_tac
    cases want <;> simp_all <;> omega
  have : each.val * n.val ≤ 4 * 8192 := Nat.mul_le_mul pos.2 (by scalar_tac)
  step as ⟨y1, h1⟩
  step as ⟨y2, h2⟩
  step as ⟨y3, h3⟩
  · rw [flag]; split <;> omega
  rw [flag, h2, h1, he] at h3
  cases want <;> simp_all [Nat.add_assoc]
theorem full_spec (W : Words64) (c : Coordinator) (want : Want) (n : Usize) (hc : FitCoordinator c) (hr : Room (board c)) :
    Coordinator.full c want n ⦃ r => (r = true ↔ (board c).Full c want n.val) ⦄ := by
  have big := NunatakCores.Proof.Keys.umax W
  have r1 := hr.1
  simp only [board, List.length_map] at r1
  have hk : kits.MOST.val = 1024 := by simp [kits.MOST]
  unfold Coordinator.full Board.Full
  step as ⟨i1, e1⟩
  step with wholes_spec as ⟨j, ej, lj⟩
  simp only [deref_val] at ej lj
  step as ⟨j1, f1⟩
  rw [hk] at f1
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨j2, f2⟩
  step as ⟨j3, f3⟩
  step with kits_left_spec c.pools.deref (by simpa using fun s m => (hc.pools s m).2.1) (by simp; omega) W as ⟨i4, e4, l4⟩
  simp only [deref_val] at e4 l4
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨j4, f4⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at e1 e3 f2 e5 e6
  have due : (UScalar.cast_fromBool .Usize c.waits).val ≤ 1 := by rw [flag_val]; split <;> omega
  rw [lift, bind_tc_ok]
  step as ⟨j5, f5⟩
  step as ⟨i8, e8⟩
  have held : i8.val = (board c).items.length + (board c).spent.length + (board c).dropped.length + (board c).pools.length +
      ((board c).pools.map (·.free.length)).sum + (board c).ready.length + (board c).closing.length + 2 +
      1024 * (board c).dropped.countP (·.2 = 65535) + (board c).told.length + (if (board c).waits then 2 else 0) := by
    have : j5.val = if (board c).waits then 2 else 0 := by rw [f5, flag_val]; cases w : c.waits <;> simp [board, w]
    rw [← this]
    simp only [board, List.length_map, ← e4, ← ej]
    omega
  rw [← held]
  exact over_spec W c want n i8 hc (by omega)

/-- request after its tests, on the coordinator that has forgotten the lists. -/
def planned (c : Coordinator) (want : Want) (n : Usize) (all : U32) (salts : Messages) :
    Result (core.result.Result (alloc.vec.Vec U8) Abort × Coordinator) := do
  let (r, d) ← Coordinator.plan c want n all
  match r with
  | .Ok (task, layout, plan) =>
    let body ← order.Order.encode ⟨d.signers, task⟩
    let salts ← coordinator.digests salts
    let id ← seed_engine.name.Request.name ⟨d.group.kid, d.group.setup, all, 0#u32, body, salts⟩ (Array.to_slice (Std.Array.empty U8))
    let relay ← seed_engine.relay.Relay.new plan id
    let m ← seed_engine.name.Request.encode ⟨d.group.kid, d.group.setup, all, 0#u32, body, salts⟩
    ok (.Ok m, { d with work := some ⟨relay, layout, ⟨d.signers, task⟩⟩ })
  | .Err e => ok (.Err e, d)
theorem request_eq (W : Words64) (c : Coordinator) (want : Want) (n : Usize) (salts : Messages) (hc : FitCoordinator c) (hr : Room (board c))
    (h1 : ¬ (c.work.isSome ∨ n.val = 0 ∨ want = .Attempts ∧ 128 < n.val)) (h2 : Sizes (strings salts.val) (N c.group.profile) 64) :
    ∃ d, ∃ all : U32, Becomes c d (board c).cleared ∧ all.val = everyone c.group.profile ∧
      Coordinator.request c want n salts = if (board d).Full d want n.val then ok (.Err .Order, d) else planned d want n all salts := by
  have hn : c.terms.n.val = N c.group.profile := congrArg (·.val) hc.terms.1
  have sizes := hc.group.row.sizes
  obtain ⟨i, all, e1, e2, ha⟩ := all_eq c.terms.n (by omega)
  obtain ⟨b1, e3, g1⟩ := spec_imp_exists (counts_spec want n)
  obtain ⟨b2, e4, g2⟩ := spec_imp_exists (sized_spec salts c.terms.n 64#usize)
  have rest (v : Names) (j : Usize) (hj : j.val ≤ v.val.length) : ∃ s w, alloc.vec.Vec.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice order.Name) v ⟨j⟩ = ok s ∧
      alloc.slice.Slice.to_vec order.Name.Insts.CoreCloneClone s = ok w ∧ w.val = v.val.drop j.val := by
    have : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice order.Name) v ⟨j⟩ ⦃ s => s.val = v.val.drop j.val ⦄ := by
      step as ⟨s, hs, _⟩
      exact hs
    obtain ⟨s, e, hs⟩ := spec_imp_exists this
    obtain ⟨w, e', hw⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec order.Name.Insts.CoreCloneClone s fun _ _ => rfl)
    exact ⟨s, w, e, e', by rw [← hs, hw]; rfl⟩
  obtain ⟨s, v, e5, e6, hv⟩ := rest c.spent _ hc.asked.1
  obtain ⟨s1, v1, e7, e8, hv1⟩ := rest c.dropped _ hc.asked.2
  have fd : FitCoordinator { c with spent := v, dropped := v1, asked := (0#usize, 0#usize) } := { hc with asked := by simp }
  obtain ⟨b3, e9, g3⟩ := spec_imp_exists (full_spec W _ want n fd ⟨by
    have := hr.1; simp only [board, List.length_map, hv, hv1, List.length_drop] at this ⊢; omega, hr.2⟩)
  refine ⟨{ c with spent := v, dropped := v1, asked := (0#usize, 0#usize) }, all, ⟨same_refl c, fd, by simp [board, Board.cleared, hv, hv1, List.map_drop]⟩, by rw [ha, hn]; rfl, ?_⟩
  rw [← g3]
  have w : core.option.Option.is_some c.work = false := by simpa [core.option.Option.is_some] using fun k => h1 (.inl k)
  unfold Coordinator.request planned
  rcases ea : c.asked with ⟨i1, i2⟩
  simp only [ea] at e5 e7
  simp only [w, Bool.false_eq_true, if_false, e3, g1.2 fun k => h1 (.inr k), e4, g2.2 (hn ▸ h2), if_true, bind_tc_ok, uncurry_apply_pair,
    e5, e6, e7, e8, e9, e1, e2]
  split
  · rfl
  congr 1
  funext ⟨r, d⟩
  rcases r with ⟨task, layout, plan⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, uncurry_apply_pair]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, uncurry_apply_pair]

theorem asking_holds : Asking := by
  intro W c hc hr
  refine ⟨fun a n hn => lacks_spec W c a n hc hr hn, ask_spec c hc, fun want n salts => ?_⟩
  have hn : c.terms.n.val = N c.group.profile := congrArg (·.val) hc.terms.1
  dsimp only
  split
  · rename_i h
    unfold Coordinator.request
    by_cases w : c.work.isSome
    · simp [core.option.Option.is_some, w]
    simp only [core.option.Option.is_some, w, Bool.false_eq_true, if_false]
    refine spec_bind (counts_spec want n) fun b hb => ?_
    rw [if_neg fun k => hb.1 k (h.resolve_left w)]
    simp
  rename_i h1
  split
  · rename_i h
    unfold Coordinator.request
    simp only [core.option.Option.is_some, show ¬ c.work.isSome from fun k => h1 (.inl k), Bool.false_eq_true, if_false]
    refine spec_bind (counts_spec want n) fun b hb => ?_
    rw [if_pos (hb.2 fun k => h1 (.inr k))]
    refine spec_bind (sized_spec _ _ _) fun b hb => ?_
    rw [if_neg fun k => h (hn ▸ hb.1 k)]
    simp
  rename_i h2
  have h2 := not_not.1 h2
  obtain ⟨d, all, ⟨sd, fd, ed⟩, ha, e⟩ := request_eq W c want n salts hc hr h1 h2
  obtain ⟨p1, p2⟩ := plan_spec W d want n all fd fun k => not_lt.1 fun l => h1 (.inr (.inr ⟨k, l⟩))
  obtain ⟨g1, -, g2, g3, g4, -⟩ := id sd
  have q1 : Board.locked d = Board.locked c := by funext b w k; simp only [Board.locked, Board.columns, g1]
  have q2 : Board.Short d = Board.Short c := by funext b w k; simp only [Board.Short, Board.columns, g1]
  have q3 : Board.Sets d = Board.Sets c := by funext b k w t; cases w <;> cases t <;> simp only [Board.Sets, Board.columns, g1]
  have q4 : Plans d = Plans c := by funext a x t; cases t <;> simp only [Plans, g1, g2, g3, g4]
  have q5 : Board.Full d = Board.Full c := by funext b w k; simp only [Board.Full, g1]
  rw [e, q5, ed]
  split
  · exact (spec_ok _).2 ⟨rfl, sd, fd, ed⟩
  unfold Planned at p2
  simp only [q1, q2, q3, q4, ed, g1, g4] at p1 p2
  split
  · rename_i h
    unfold planned
    refine spec_bind (p1 h) ?_
    rintro ⟨r, d'⟩ ⟨rfl, s', k⟩
    exact (spec_ok _).2 ⟨rfl, sd.trans s', k⟩
  rename_i h
  obtain ⟨task, t1, t2, t3, t4⟩ := p2 h
  have st := hc.group.row.stages
  have sizes := hc.group.row.sizes
  have big := usize_big
  obtain ⟨text, e1, b1⟩ := spec_imp_exists (order_encode_spec W ⟨c.signers, task⟩ (by have := t2.parts.1; omega)
    (fun a m => by rw [t2.parts.2 a m]; omega) t2.few)
  obtain ⟨ds, e2, b2⟩ := spec_imp_exists (digests_spec salts fun x m => by
    simpa using h2.2 _ (List.mem_map_of_mem (f := fun y : alloc.vec.Vec U8 => bytes y.val) m))
  have l1 : text.val.length < 2 ^ 20 := by rw [← bytes_length, b1]; exact body_le st.2 t2
  have l2 : ds.val.length ≤ 25 := by
    have := congrArg List.length b2
    have := h2.1
    simp only [List.length_map] at *
    omega
  obtain ⟨id, e3, b3⟩ := spec_imp_exists (nameRequest_spec ⟨c.group.kid, c.group.setup, all, 0#u32, text, ds⟩
    (Array.to_slice (Std.Array.empty U8)) (by dsimp only; omega))
  obtain ⟨m, e4, b4⟩ := spec_imp_exists (encodeRequest_spec ⟨c.group.kid, c.group.setup, all, 0#u32, text, ds⟩ (by dsimp only; omega))
  refine ⟨task, all, t1, ha, fun x hx => ?_, _, id, ⟨rfl, rfl, ha, rfl, b1, b2⟩, b3, fun layout plan relay few hp er => ?_⟩
  · unfold planned
    refine spec_bind (t3 x hx) ?_
    rintro ⟨r, d'⟩ ⟨rfl, s', k⟩
    exact (spec_ok _).2 ⟨rfl, sd.trans s', k⟩
  · unfold planned
    refine spec_bind (t4 layout plan hp).2 ?_
    rintro ⟨r, d'⟩ ⟨rfl, s', f', k⟩
    have sc := sd.trans s'
    obtain ⟨u1, -, -, -, u4, -⟩ := _root_.id sc
    simp only [uncurry_apply_pair, u1, u4, e1, e2, e3, er, e4, bind_tc_ok]
    rw [← u1, ← u4]
    refine (spec_ok _).2 ⟨⟨m, rfl, by rw [u1]; exact b4⟩, sc, { f' with work := ?_ }, ?_⟩
    · rintro _ ⟨⟩
      rw [u1, u4]
      exact ⟨t2.count ▸ few, t2.parts, (t4 layout plan hp).1⟩
    · have : d.turn.val = (board c).cleared.turn := congrArg Board.turn ed
      rw [this] at k
      rw [u1]
      exact congrArg (fun b : Board => { b with work := some ⟨relay, layout, ⟨d'.signers, task⟩⟩ }) k

end Refine.Serac.Proof.Coord
