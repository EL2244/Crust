import Refine.SeedEngineFirm.Proof.Desk.Parts
import Refine.SeedEngineFirm.Proof.Desk.Turn
import Refine.SeedEngine.Proof.Relay
import Refine.SeedEngine.Proof.After.Extends
import Refine.SeedEngine.Proof.Name
/-! # The desk: starts, growth, gifts and readings -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {c : relay.Relay} {x : Desk}

/-! ## Starts and growth -/
theorem new_desk {id} (e : relay.Relay.new P id = ok c) : c.desk.views.val = [] ∧ c.desk.log.val = [] ∧ c.desk.commits.val = [] ∧
    c.desk.passed = none ∧ c.desk.appended.val = [] := by
  unfold relay.Relay.new at e
  iterate 2 obtain ⟨_, -, e⟩ := bind_inv e
  simp only [relay.firm.Desk.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default, bind_tc_ok] at e
  cases ok_inj e
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem grow_desk {P' o c'} (e : relay.Relay.grow c P' = ok (o, c')) : c'.desk = c.desk := by
  unfold relay.Relay.grow at e
  split at e
  · cases ok_inj e; rfl
  iterate 2 obtain ⟨_, -, e⟩ := bind_inv e
  split at e
  · cases ok_inj e; rfl
  iterate 2 obtain ⟨_, -, e⟩ := bind_inv e
  split at e
  · obtain ⟨_, -, e⟩ := bind_inv e
    cases ok_inj e; rfl
  · cases ok_inj e; rfl
/-- A check whose commit was sent stood in the earlier plan. -/
theorem commit_old {P' : Plan} {d : ℕ} (h : FirmOk P') (E : Extends P' P d) (e : (commitIn P' d).isSome) : (commitIn P d).isSome := by
  obtain ⟨k, hk, e⟩ := commitIn_isSome.1 e
  obtain ⟨pre, new⟩ := E.kinds.1.tallies
  by_cases c : k < (tallies P).length
  · refine commitIn_isSome.2 ⟨k, c, ?_⟩
    have := congrArg (·.commit) (pre.getElem (i := k) (by rw [bareTallies, List.length_map]; exact c))
    simp only [bareTallies, List.getElem_map] at this
    rw [← e, getElem!_pos (tallies P) k c, getElem!_pos (tallies P') k hk]
    exact congrArg (·.val) this
  · have T := tally_ok h hk
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ T.rings.1
    have := new _ (show (tallies P')[k]! ∈ (tallies P').drop (tallies P).length from by
      rw [getElem!_pos (tallies P') k hk]
      exact List.mem_drop_iff_getElem.2 ⟨k - (tallies P).length, by omega, by simp [show (tallies P).length + (k - (tallies P).length) = k by omega]⟩) t ht
    have := (T.tests t ht).weighed.1
    omega
theorem starts : DesksStart := by
  intro W P h
  have fresh {c : relay.Relay} {g r} (hr : r ≤ 1) (C : Coordinates P c ⟨g, some r, fun _ => .none⟩) (d : c.desk.views.val = [] ∧ c.desk.log.val = [] ∧
      c.desk.commits.val = [] ∧ c.desk.passed = none ∧ c.desk.appended.val = []) : Keeps P c ⟨⟨g, some r, fun _ => .none⟩, [], [], [], none, []⟩ :=
    ⟨C, by simp [d], by simp [cap_eq], fun k hk _ => by
      obtain rfl := Option.some.inj hk
      exact ⟨.inl ⟨rfl, hr⟩, by simp [reveal_early h hr], by omega⟩⟩
  refine ⟨fun id => ⟨?_, fun _ => ?_⟩, fun c x P' h' K => ?_⟩
  · obtain ⟨c, e, C⟩ := spec_imp_exists (relay_new_spec W h.toFramed id)
    exact e ▸ (spec_ok _).2 (fresh (by omega) C (new_desk e))
  · obtain ⟨c, e, C⟩ := spec_imp_exists ((After.relayGrows_holds W P).1 id)
    refine e ▸ (spec_ok _).2 (fresh le_rfl C ?_)
    obtain ⟨_, e', e⟩ := bind_inv e
    cases ok_inj e
    exact (new_desk e' :)
  obtain ⟨⟨o, c'⟩, e, q⟩ := spec_imp_exists ((After.relayGrows_holds W P).2 c x.toCoordinator P' h.lengths.2.2.2.2.2.1 K.engine)
  refine e ▸ (spec_ok _).2 ?_
  by_cases t : ∃ r ∈ x.next, 1 ≤ r ∧ r ≤ rounds P + 1 ∧ Extends P' P (r - 1)
  swap
  · exact (if_neg t).mpr ((if_neg t).mp q)
  obtain ⟨a, C⟩ := (if_pos t).mp q
  refine (if_pos t).mpr ⟨a, C, grow_desk e ▸ K.desk, ?_, fun k hk _ => ?_⟩
  all_goals obtain ⟨r, hr, r1, r2, E⟩ := t
  · have : ranks P' = ranks P := by rw [ranks, ranks, allTargets, allTargets, preparers, preparers, E.runs.2.2.2.1]
    exact this ▸ K.logs
  · obtain rfl : k = r := Option.some.inj ((Option.mem_def.1 hk).symm.trans hr)
    obtain ⟨a, b, -⟩ := K.turn k hr r2
    refine ⟨a, fun z => b ?_, fun _ p hp => ?_⟩
    · rw [revealIn, if_neg (by omega)] at z ⊢
      exact commit_old h' E z
    · rw [(h'.online E.runs.1).unlinked.2.2.2.2.1] at hp
      cases hp

/-! ## Gifts and readings -/
theorem keeps_set (K : Keeps P c x) {i : ℕ} {d v} (hd : IsPublic (deg P) (shown P i) d v) (t : v.There) {l : alloc.vec.Vec store.Data}
    (e : l.val = c.publics.val.set i d) : Keeps P { c with publics := l } { x with publics := update x.publics i v } :=
  ⟨⟨K.engine.plan, K.engine.targets, K.engine.g, K.engine.next, e ▸ K.engine.publics.set hd, K.engine.tags⟩, K.desk, K.logs, fun r hr le =>
    ⟨(K.turn r hr le).1, (K.turn r hr le).2.1, fun a p hp u hu => by
      by_cases q : u.val = i
      · simpa [q] using t
      · simpa [q] using (K.turn r hr le).2.2 a p hp u hu⟩⟩
theorem rank_eq {U j : ℕ} (hj : j < 32) (b : U.testBit j) : (members (U &&& (2 ^ j - 1))).card = (listed U).idxOf j := by
  have key (n : ℕ) (hn : j < n) : ((List.range n).filter U.testBit).idxOf j = ((List.range j).filter U.testBit).length := by
    obtain ⟨k, rfl⟩ : ∃ k, n = j + (k + 1) := ⟨n - j - 1, by omega⟩
    rw [List.range_add, List.range_succ_eq_map, List.map_cons, List.filter_append, List.filter_cons, Nat.add_zero, if_pos b,
      List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self, Nat.add_zero]
  rw [← listed_length, listed, listed, key 32 hj]
  obtain ⟨k, e⟩ : ∃ k, 32 = j + k := ⟨32 - j, by omega⟩
  rw [e, List.range_add, List.filter_append, List.length_append, List.filter_eq_nil_iff (l := List.map ..) |>.2 (by simp), List.length_nil, Nat.add_zero]
  exact congrArg List.length (List.filter_congr fun a ha => by simp [List.mem_range.1 ha])
theorem message_spec (K : Keeps P c x) (r j : Usize) : relay.firm.Relay.message c r j ⦃ b => bytes b.val =
    if j.val ∈ listed (preparers P) then (x.log.getD r.val []).getD ((listed (preparers P)).idxOf j.val) [] else [] ⦄ := by
  unfold relay.firm.Relay.message
  rw [K.engine.plan, ← K.desk.2.1]
  step as ⟨i, hi⟩
  have : i.val < 32 := by omega
  step as ⟨a, ha, _⟩
  rw [shl_flag _ _ (by simp) this] at ha
  have pos := Nat.two_pow_pos i.val
  step as ⟨b, hb, _⟩
  rw [lift, bind_tc_ok]
  refine spec_bind (count_members_spec _) fun n hn => ?_
  rw [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun y => y.1 = c.desk ∧ (y.2 = true ↔ j.val ∈ listed (preparers P) ∧ r.val < c.desk.log.val.length)) ?_ ?_
  · refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 ⟨rfl, by simp only [nums] at d; simp [mem_listed, d]⟩
    have d : j.val < 32 := by simpa [nums] using d
    step as ⟨u, hu, _⟩
    step as ⟨v, hv, _⟩
    have bit := bit_one hu hv
    refine spec_ite (fun z => (spec_ok _).2 ⟨rfl, ?_⟩) fun z => (spec_ok _).2 ⟨rfl, ?_⟩ <;> simp only [nums, bit] at z
    · simp [mem_listed, d, preparers, show P.parties.preparers.val.testBit j.val by simpa using z]
    · simp [mem_listed, preparers, show ¬ P.parties.preparers.val.testBit j.val by simpa using z]
  rintro ⟨_, s⟩ ⟨rfl, hs⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_ite (fun d => ?_) fun d => spec_mono (empty_spec _) fun b hb => ?_
  · obtain ⟨d1, d2⟩ := hs.1 d
    have j32 := mem_listed.1 d1
    have en : (UScalar.cast .Usize n).val = (listed (preparers P)).idxOf j.val := by
      rw [← rank_eq j32.1 j32.2, U32.cast_Usize_val_eq, hn, UScalar.val_and, hb, ha, hi, Nat.mod_eq_of_lt j32.1]; simp [preparers]
    rw [if_pos d1, ← en]
    generalize UScalar.cast .Usize n = k
    step as ⟨v, hv⟩
    refine spec_ite (fun z => ?_) fun z => spec_mono (empty_spec _) fun b hb => ?_ <;> simp only [nums] at z
    · step as ⟨v', hv'⟩
      subst hv hv'
      step as ⟨w, hw⟩
      simp [d2, z, hw]
    · subst hv
      simp [d2, hb, List.getElem?_eq_none (not_lt.1 z)]
  · rw [hb]
    split
    · rw [List.getD_eq_default (n := r.val) _ _ (by simpa using not_lt.1 fun z => d (hs.2 ⟨‹_›, z⟩))]; rfl
    · rfl
theorem serves (B : Below) : DesksServe := by
  intro W P c x h K
  refine ⟨fun i n => ⟨fun l ⟨a1, a2, a3, a4⟩ g hl => ?_, fun l a1 a2 a3 => ?_⟩, (spec_ok _).2 K.desk.2.2.2.1,
    (spec_ok _).2 (by rw [deref_val]; exact K.desk.1), (spec_ok _).2 (by rw [deref_val]; exact K.desk.2.2.2.2), (spec_ok _).2 (by rw [K.engine.plan]),
    fun i hi => spec_mono (cell_spec c.publics i (K.engine.publics.1 ▸ hi)) fun d e => e ▸ K.engine.publics.any hi, message_spec K⟩
  · have lt : i.val < c.publics.val.length := K.engine.publics.1 ▸ a1
    unfold relay.firm.Relay.give_public
    obtain rfl := K.engine.plan
    refine spec_bind (shown_at i a1) ?_
    rintro _ rfl
    step
    refine spec_bind (shown_at i a1) ?_
    rintro _ rfl
    step as ⟨k, hk⟩
    refine spec_bind (Pₘ := fun _ => True) (by simp [massert, nums, hk, hl, a3]) fun _ _ => spec_bind (shown_at i a1) ?_
    rintro _ rfl
    refine spec_bind ((B.wholes W).2.2.2 (deg c.plan) 1 l _ (by simp [hl, a3])) fun d hd => ?_
    step as ⟨_, back, _, hb⟩
    subst a3
    exact keeps_set K (d := d) (v := .k _) (IsVec.isPublic (a2 ▸ hd) a4) nofun (by simp [hb])
  · have lt : i.val < c.publics.val.length := K.engine.publics.1 ▸ a1
    unfold relay.firm.Relay.give_picks
    obtain rfl := K.engine.plan
    refine spec_bind (shown_at i a1) ?_
    rintro _ rfl
    have := a2.1
    step
    refine spec_bind (shown_at i a1) ?_
    rintro _ rfl
    refine spec_bind (Pₘ := fun _ => True) (by simp [massert, nums, a3]) fun _ _ => ?_
    step as ⟨_, back, _, hb⟩
    exact keeps_set K (isPublic_picks a2 a3.symm) nofun (by simp [hb])

end Refine.SeedEngineFirm.Proof.Desk
