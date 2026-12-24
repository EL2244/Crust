import Refine.Serac.Proof.Coordinator.Carry
/-! # The task and the program of a request -/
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
open Refine.NunatakCores (firsts)
theorem dealing_le {p : Profile} (h : Row p) : dealing p ≤ 20 := by
  have e := chain_table h
  have : ∀ t n g x, table t n g = some x → x.2.2 ≤ 20 := fun t n g x k => by
    unfold table at k
    split at k <;> cases k <;> simp
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
  have := this _ _ _ x hx
  rw [e] at this
  exact (Nat.sub_le ..).trans this
theorem passed_on {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem matches_error {α β : Type} {rel : α → β → Prop} {y e} (h : Matches rel y (.error e)) : y = .Err e := by
  cases y <;> simp_all [Matches]
theorem matches_ok {α β : Type} {rel : α → β → Prop} {y b} (h : Matches rel y (.ok b)) : ∃ a, y = .Ok a ∧ rel a b := by
  cases y <;> simp_all [Matches]

/-- The sizes of a task for the count n. -/
structure Formed (p : Profile) (S : U32) (n : ℕ) (task : order.Task) : Prop where
  count : countOf task = n
  parts : (named ⟨S, task⟩).length ≤ 128 ∧ ∀ a ∈ named ⟨S, task⟩, a.length = 1 + stages p
  few : (batchesOf ⟨S, task⟩).length ≤ 255

variable [X : serac.Ext]
/-- What plan does once no item is missing. -/
def Planned (c : Coordinator) (want : Want) (n : Usize) (all : U32) (task : order.Task) : Prop :=
  let p := c.group.profile
  let b := (board c).locked c want n.val
  (board c).Sets c n.val want task ∧ Formed p c.signers n.val task ∧
  (∀ e, Plans c all (.error e) task → Coordinator.plan c want n all ⦃ r c' => r = .Err e ∧ Becomes c c' b ⦄) ∧
  ∀ layout plan, Plans c all (.ok (layout, plan)) task → (kindOf task = 0 → layout.isSome) ∧ Coordinator.plan c want n all ⦃ r c' =>
    r = .Ok (task, layout, plan) ∧ Becomes c c' { b with turn := if want = .Attempts then (c.turn.val + dealing p) % T p else c.turn.val } ⦄

theorem attempts_spec (W : Words64) (c : Coordinator) (n : Usize) (all : U32) (hc : FitCoordinator c) (hn : n.val ≤ 128) :
    ((board c).Short c .Attempts n.val → Coordinator.plan c .Attempts n all ⦃ r c' => r = .Err .Used ∧ Becomes c c'
      { (board c).locked c .Attempts n.val with items := restate ((board c).locked c .Attempts n.val).items .locked .free } ⦄) ∧
    (¬ (board c).Short c .Attempts n.val → ∃ task, Planned c .Attempts n all task) := by
  have big := usize_big
  have st := hc.group.row.stages
  obtain ⟨parts, e0, hp⟩ : ∃ i, 1#usize + c.group.profile.cores.stages = ok i ∧ i.val = 1 + stages c.group.profile :=
    spec_imp_exists (P := fun i : Usize => i.val = 1 + stages c.group.profile) (spec_mono (Usize.add_spec (x := 1#usize) (y := c.group.profile.cores.stages) (by show 1 + stages _ ≤ _; omega)) fun _ h => h)
  obtain ⟨⟨columns, s⟩, e1, c1, c2, c3⟩ := spec_imp_exists (carried_spec c.items.slice parts n)
  rw [hp] at c1 c2
  change _ = ((board c).columns c n.val).2.2 at c1
  change _ = ((board c).columns c n.val).1 at c2
  have len : columns.val.length = 1 + stages c.group.profile := by
    simpa using (congrArg List.length c1).trans (carry_facts ..).1
  obtain ⟨v, e2, hv⟩ := spec_imp_exists (P := fun v => v = columns.val[0]'(by omega)) (show alloc.vec.Vec.index
    (core.slice.index.SliceIndexUsizeSlice Names) columns 0#usize ⦃ _ ⦄ by step as ⟨v, hv⟩; exact hv)
  have short : (board c).Short c .Attempts n.val ↔ alloc.vec.Vec.len v < n := by
    have : ((board c).columns c n.val).2.2[0]! = v.val.map nameId := by rw [← c1, hv, getElem!_pos _ _ (by simp; omega)]; simp
    simp [Board.Short, this, UScalar.lt_equiv]
  have red : ∀ x ∈ s.val, RedSix x.sums.p.val := red_of c3 hc.items
  have fit : Becomes c { c with items := ⟨s⟩ } ((board c).locked c .Attempts n.val) :=
    ⟨same_refl c, { hc with items := red }, by rw [Board.locked, if_pos rfl, ← c2]; rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold Coordinator.plan Coordinator.plan_attempts
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, e0, e1, uncurry_apply_pair, e2, short.1 h, if_true]
    step as ⟨s', hs, hs'⟩
    refine ⟨same_refl c, { hc with items := red_of hs' red }, ?_⟩
    rw [← fit.2.2]
    exact congrArg (fun l => { board c with items := l }) hs
  obtain ⟨names, e3, hr⟩ := spec_imp_exists (rows_spec columns.deref n)
  rw [deref_val, c1] at hr
  refine ⟨.Attempts c.turn names, ⟨rfl, hr⟩, ⟨?_, ⟨?_, fun a m => ?_⟩, ?_⟩, fun e ⟨y, ey, hy⟩ => ?_, fun layout plan ⟨y, ey, hy⟩ => ?_⟩
  · simpa [partsOf, countOf] using congrArg List.length hr
  · simpa [named, hr] using hn
  · simp only [named, hr, List.mem_map] at m
    obtain ⟨k, -, rfl⟩ := m
    simp [← c1, len]
  · simp only [batchesOf, carried, named, hr]
    exact rows_few ..
  · obtain rfl := matches_error hy
    unfold Coordinator.plan Coordinator.plan_attempts
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, e0, e1, uncurry_apply_pair, e2, mt short.2 h, if_false, e3, ey,
      core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    exact (spec_ok _).2 ⟨rfl, fit⟩
  · obtain ⟨⟨l, P⟩, rfl, hy⟩ := matches_ok hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    refine ⟨fun _ => rfl, ?_⟩
    unfold Coordinator.plan Coordinator.plan_attempts
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, e0, e1, uncurry_apply_pair, e2, mt short.2 h, if_false, e3, ey,
      core.result.Result.Insts.CoreOpsTry.branch]
    step with dealing_spec W hc.group.row as ⟨i, hi⟩
    have := dealing_le hc.group.row
    have := hc.turn
    have := hc.group.row.sizes
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    refine ⟨same_refl c, { hc with items := red, turn := by rw [hk]; exact Nat.mod_lt _ (show 0 < T _ by omega) }, ?_⟩
    rw [← fit.2.2]
    rw [if_pos trivial, ← hi, ← hj, ← hk]
    rfl

theorem nonces_spec (c : Coordinator) (n : Usize) (all : U32) (hc : FitCoordinator c) :
    ((board c).Short c .Nonces n.val → Coordinator.plan c .Nonces n all ⦃ r c' => r = .Err .Used ∧ Becomes c c' (board c) ⦄) ∧
    (¬ (board c).Short c .Nonces n.val → ∃ task, Planned c .Nonces n all task) := by
  obtain ⟨first, e0, hf⟩ := spec_imp_exists (first_spec c)
  obtain ⟨r, e1, hr⟩ := spec_imp_exists (newest_spec c.pools.deref first)
  have short : (board c).Short c .Nonces n.val ↔ first = true ∧ c.pools.deref.val = [] := by simp [Board.Short, hf, board]
  have fit : Becomes c c (board c) := ⟨same_refl c, hc, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos (short.1 h)] at hr
    unfold Coordinator.plan Coordinator.plan_nonces
    simp only [bind_tc_ok, e0, e1, hr, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    exact (spec_ok _).2 ⟨rfl, fit⟩
  rw [if_neg (mt short.2 h)] at hr
  obtain ⟨o, rfl, ho⟩ := hr
  have e2 : (board c).locked c .Nonces n.val = board c := if_neg (by simp)
  unfold Planned
  simp only [e2, reduceCtorEq, if_false]
  refine ⟨.Nonces n o, ⟨rfl, by simpa [hf, board] using ho⟩, ⟨rfl, by simp [named], by simp [batchesOf, carried, named, firsts]⟩,
    fun e ⟨y, ey, hy⟩ => ?_, fun layout plan ⟨y, ey, hy⟩ => ?_⟩
  · obtain rfl := matches_error hy
    unfold Coordinator.plan Coordinator.plan_nonces
    simp only [bind_tc_ok, e0, e1, ey, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    exact (spec_ok _).2 ⟨rfl, fit⟩
  · obtain ⟨⟨l, P⟩, rfl, hy⟩ := matches_ok hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    refine ⟨by simp [kindOf], ?_⟩
    unfold Coordinator.plan Coordinator.plan_nonces
    simp only [bind_tc_ok, e0, e1, ey, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, fit⟩

theorem kits_spec (c : Coordinator) (n : Usize) (all : U32) (hc : FitCoordinator c) : Planned c .Kits n all (.Kits n) := by
  have fit : Becomes c c (board c) := ⟨same_refl c, hc, rfl⟩
  have e2 : (board c).locked c .Kits n.val = board c := if_neg (by simp)
  unfold Planned
  simp only [e2, reduceCtorEq, if_false]
  refine ⟨rfl, ⟨rfl, by simp [named], by simp [batchesOf, carried, named, firsts]⟩, fun e ⟨y, ey, hy⟩ => ?_, fun layout plan ⟨y, ey, hy⟩ => ?_⟩
  · obtain rfl := matches_error hy
    unfold Coordinator.plan
    simp only [bind_tc_ok, ey, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    exact (spec_ok _).2 ⟨rfl, fit⟩
  · obtain ⟨P, rfl, hy⟩ := matches_ok hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    refine ⟨by simp [kindOf], ?_⟩
    unfold Coordinator.plan
    simp only [bind_tc_ok, ey, core.result.Result.Insts.CoreOpsTry.branch]
    exact (spec_ok _).2 ⟨rfl, fit⟩

theorem plan_spec (W : Words64) (c : Coordinator) (want : Want) (n : Usize) (all : U32) (hc : FitCoordinator c)
    (hn : want = .Attempts → n.val ≤ 128) : let b := (board c).locked c want n.val
    ((board c).Short c want n.val → Coordinator.plan c want n all ⦃ r c' => r = .Err .Used ∧
      Becomes c c' (if want = .Attempts then { b with items := restate b.items .locked .free } else board c) ⦄) ∧
    (¬ (board c).Short c want n.val → ∃ task, Planned c want n all task) := by
  cases want
  · simpa only [if_true] using attempts_spec W c n all hc (hn rfl)
  · simpa only [reduceCtorEq, if_false] using nonces_spec c n all hc
  · exact ⟨fun h => by simp [Board.Short] at h, fun _ => ⟨_, kits_spec c n all hc⟩⟩

end Refine.Serac.Proof.Coord
