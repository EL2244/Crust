import Refine.LargeEngine.Proof.Relay.Read
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem byHolder_keeps {α : Type} {n : ℕ} {f : α → ℕ → Bits → Except Abort (α × Bits)} (Q : α → Prop)
    (hf : ∀ a j l y, Q a → f a j l = .ok y → Q y.1) {z y : α × List Bits} (h : Q z.1) (e : byHolder n f z = .ok y) :
    Q y.1 ∧ y.2.length = z.2.length := by
  refine foldlM_keeps (fun y : α × List Bits => Q y.1 ∧ y.2.length = z.2.length) (fun a j b q e => ?_) _ ⟨h, rfl⟩ e
  cases c : f a.1 j (a.2.getD j []) <;> rw [c] at e <;> cases e
  exact ⟨hf _ _ _ _ q.1 c, by simpa using q.2⟩

/-- The merge of a part of pool k. -/
def mergeOf (d : Desk) (k : ℕ) (ρ : Ring) (κ : supply.Kind) : Merging :=
  ⟨⟨d.plan.terms, ρ, (poolAt d.plan k).2.val, firstOf d.plan.terms d.view d.plan.pools.val k⟩, κ, d.plan.groups⟩
theorem mergeOf_ok {d : Desk} (hP : Formed d.plan) {k : ℕ} (hk : k < d.plan.pools.val.length) (ρ κ) : (mergeOf d k ρ κ).p.Ok := by
  have := hP.mass; have := Build.pool_le d.plan k; have := hP.terms.small
  exact ⟨hP.terms, (hP.pools.2 k hk).2.1, by dsimp only [mergeOf]; omega, Nat.mod_lt _ (by omega)⟩
/-- The size of a part after its merge. -/
def PartOk (P : Plan) (k : ℕ) (v : Vector) : Ring × Option supply.Kind → Prop
  | (_, none) => v = none
  | (ρ, some κ) => Sized v ρ (Desk.keptPlanes P.terms ρ κ) (poolAt P k).2.val
theorem merged_shape {d : Desk} (hP : Formed d.plan) {k : ℕ} (hk : k < d.plan.pools.val.length) {z part y} (h : d.merged k z part = .ok y) :
    (∃ v, y.1 = z.1 ++ [v] ∧ PartOk d.plan k v part) ∧ y.2.length = z.2.length := by
  obtain ⟨ρ, _ | κ⟩ := part
  · cases h; exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  · change (_ <$> byHolder _ (mergeOf d k ρ κ).take ((mergeOf d k ρ κ).p.empty (mergeOf d k ρ κ).columns, z.2)) = _ at h
    cases c : byHolder _ (mergeOf d k ρ κ).take ((mergeOf d k ρ κ).p.empty (mergeOf d k ρ κ).columns, z.2) <;> rw [c] at h <;> cases h
    obtain ⟨h1, h2⟩ := byHolder_keeps (fun g : Grid => g.count = (mergeOf d k ρ κ).columns * (mergeOf d k ρ κ).p.groups)
      (fun _ _ _ _ q e => (take_shape e).2.trans q) rfl c
    obtain ⟨h3, h4⟩ := finish_shape (mergeOf_ok hP hk ρ κ) h1
    refine ⟨⟨_, rfl, _, rfl, h4.trans ?_, h3⟩, h2⟩
    rcases κ with _ | _ | (_ | _) | _ <;> rfl
theorem parts_inUse {t : Terms} {code : program.Code} (h : CodeOk t.slots.val code) {ρ κ} (m : (ρ, some κ) ∈ partsOf code) : InUse t ρ κ := by
  rcases code with ⟨a, s⟩ | a | ⟨a, _ | _⟩ | a <;> simp only [partsOf, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, reduceCtorEq,
    and_false, Option.some.injEq] at m
  · obtain ⟨rfl, rfl⟩ := m; exact h
  · obtain ⟨rfl, rfl⟩ := m; exact h
  · obtain ⟨rfl, rfl⟩ := m; rcases h with rfl | rfl <;> simp [InUse]
  · obtain ⟨rfl, rfl⟩ := m; exact h
  · rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h with rfl | rfl <;> simp [InUse, CodeOk, Admits]
    · simp [InUse]

section
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ]
theorem take_lists_spec (t : Terms) (κ) (count first : Usize) (groups) (m) (g) (texts : Slice Text) (L : List Bits)
    (ok' : Pool.Ok ⟨t, ρ, count.val, first.val⟩) (hs : Sound t) (hu : InUse t ρ κ) (hm : IsMerge m ⟨⟨t, ρ, count.val, first.val⟩, κ, groups⟩ g)
    (ht : List.Forall₂ Reads texts.val L) (hn : L.length = t.n.val) : relay.take_lists H t m texts ⦃ o m' texts' =>
      match byHolder t.n.val (Merging.take ⟨⟨t, ρ, count.val, first.val⟩, κ, groups⟩) (g, L) with
      | .ok y => o = .Ok () ∧ IsMerge m' ⟨⟨t, ρ, count.val, first.val⟩, κ, groups⟩ y.1 ∧ List.Forall₂ Reads texts'.val y.2
      | .error e => o = .Err e ⦄ := by
  set M : Merging := ⟨⟨t, ρ, count.val, first.val⟩, κ, groups⟩
  unfold relay.take_lists relay.take_lists_loop
  refine exit_loop _ (fun i (s : supply.Merge Self (UScalar ty) × Slice Text) => ∃ z, ((List.range t.n.val).take i).foldlM
    (fun z j => (fun y => (y.1, z.2.set j y.2)) <$> M.take z.1 j (z.2.getD j [])) (g, L) = .ok z ∧
    IsMerge s.1 M z.1 ∧ List.Forall₂ Reads s.2.val z.2 ∧ z.2.length = t.n.val) _ _ _ ⟨_, rfl, hm, ht, hn⟩ ?_ ?_
  · rintro j it it' ⟨x, T⟩ hj e ⟨z, h1, h2, h3, h4⟩
    dsimp only at h2 h3
    have := h3.length_eq
    simp only [relay.take_lists_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨s, back, e1, e2⟩
    have rd : Reads s (z.2.getD j.val []) := by rw [e1]; exact forall₂_at h3 _ _
    step with ((merged_holds H ρ t κ count first groups ok' hs hu).2 x z.1 h2).2 j s _ hj rd as ⟨o, x', s', e3⟩
    have nx := foldlM_next (i := j.val) (by simpa using hj) h1
    have er := fun e => foldlM_error (e := e) (i := j.val) (by simpa using hj) h1
    simp only [List.getElem_range] at nx er
    unfold Took at e3
    split at e3 <;> rename_i ev
    · obtain ⟨rfl, e4, e5⟩ := e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inl ⟨_, rfl, _, by rw [nx]; erw [ev]; rfl, e5, ?_, by simpa using h4⟩
      simp only [e2, Slice.set_val_eq]
      exact forall₂_set h3 _ e4
    · subst e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inr ⟨_, rfl, ?_⟩
      rw [byHolder, er _ (by erw [ev]; rfl)]
  · rintro it it' ⟨x, T⟩ e ⟨z, h1, h2, h3, -⟩
    simp only [relay.take_lists_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h1
    simp only [byHolder, h1]
    exact ⟨rfl, h2, h3⟩

/-- What the merge of one part gives. -/
abbrev Merges (y : Except Abort (List Vector × List Bits)) (V : List Vector) (o : core.result.Result base.Data Abort) (texts : Slice Text) : Prop :=
  match y with
  | .ok y => ∃ a v, o = .Ok a ∧ IsData a v ∧ y.1 = V ++ [v] ∧ List.Forall₂ Reads texts.val y.2
  | .error e => o = .Err e

theorem merge_spec (r : relay.Relay) (d : Desk) (k : ℕ) (κ) (count first : Usize) (texts : Slice Text) (V) (L : List Bits)
    (hP : Formed d.plan) (hk : k < d.plan.pools.val.length) (hr : r.plan = d.plan) (hc : count = (poolAt d.plan k).2)
    (hf : first.val = firstOf d.plan.terms d.view d.plan.pools.val k) (hu : InUse d.plan.terms ρ κ) (ht : List.Forall₂ Reads texts.val L)
    (hn : L.length = d.plan.terms.n.val) :
    relay.Relay.merge H r κ (count, first) texts ⦃ o texts' => Merges (d.merged k (V, L) (ρ, some κ)) V o texts' ⦄ := by
  have ok' : Pool.Ok ⟨d.plan.terms, ρ, count.val, first.val⟩ := by rw [hc, hf]; exact mergeOf_ok hP hk ρ κ
  have hs := informs_holds _ hP.terms
  have M := merged_holds H ρ d.plan.terms κ count first d.plan.groups ok' hs hu
  unfold relay.Relay.merge
  rw [hr]
  step with M.1 as ⟨m, hm⟩
  step with take_lists_spec H _ κ count first _ m _ texts L ok' hs hu hm ht hn as ⟨o, m', T, h⟩
  simp only [Merges, Desk.merged, ← hc, ← hf]
  split at h <;> rename_i ev <;> rw [ev]
  · obtain ⟨rfl, h1, h2⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
    step with (M.2 m' _ h1).1 r.without as ⟨a, ha⟩
    exact ⟨_, _, rfl, ha, rfl, h2⟩
  · subst h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
    rfl
end

variable [Fact Words64]
theorem merge_any_spec (r : relay.Relay) (d : Desk) (k : ℕ) (part) (count first : Usize) (texts : Slice Text) (V) (L : List Bits)
    (hP : Formed d.plan) (hk : k < d.plan.pools.val.length) (hr : r.plan = d.plan) (hc : count = (poolAt d.plan k).2)
    (hf : first.val = firstOf d.plan.terms d.view d.plan.pools.val k) (hu : part ∈ partsOf (poolAt d.plan k).1)
    (ht : List.Forall₂ Reads texts.val L) (hn : L.length = d.plan.terms.n.val) :
    relay.Relay.merge_any r part (count, first) texts ⦃ o texts' => Merges (d.merged k (V, L) part) V o texts' ⦄ := by
  obtain ⟨ρ, _ | κ⟩ := part
  · simp only [relay.Relay.merge_any, uncurry_apply_pair, spec_ok]
    exact ⟨_, none, rfl, trivial, rfl, ht⟩
  · have hu := parts_inUse (hP.pools.2 k hk).1 hu
    cases ρ <;> simp only [relay.Relay.merge_any, uncurry_apply_pair, Ring.eq_eq, bind_tc_ok, reduceCtorEq, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true] <;> exact merge_spec _ r d k κ count first texts V L hP hk hr hc hf hu ht hn

theorem merge_all_spec (r : relay.Relay) (d : Desk) (k : ℕ) (parts : Slice _) (count first : Usize) (texts : Slice Text) (L : List Bits)
    (hP : Formed d.plan) (hk : k < d.plan.pools.val.length) (hr : r.plan = d.plan) (hc : count = (poolAt d.plan k).2)
    (hf : first.val = firstOf d.plan.terms d.view d.plan.pools.val k) (hu : parts.val = partsOf (poolAt d.plan k).1)
    (ht : List.Forall₂ Reads texts.val L) (hn : L.length = d.plan.terms.n.val) :
    relay.Relay.merge_all r (count, first) parts texts (alloc.vec.Vec.new _) ⦃ o texts' held =>
      match (partsOf (poolAt d.plan k).1).foldlM (d.merged k) ([], L) with
      | .ok y => o = .Ok () ∧ AreData held.val y.1 ∧ List.Forall₂ Reads texts'.val y.2
      | .error e => o = .Err e ⦄ := by
  have um := Calls.wide
  have two : parts.val.length ≤ 2 := by rw [hu]; cases (poolAt d.plan k).1 <;> simp [partsOf]
  rw [← hu]
  unfold relay.Relay.merge_all relay.Relay.merge_all_loop
  refine exit_loop _ (fun i (s : Slice Text × alloc.vec.Vec base.Data) => ∃ z, (parts.val.take i).foldlM (d.merged k) ([], L) = .ok z ∧
    AreData s.2.val z.1 ∧ List.Forall₂ Reads s.1.val z.2 ∧ z.2.length = d.plan.terms.n.val ∧ s.2.val.length = i) _ _ _
    ⟨_, rfl, .nil, ht, hn, rfl⟩ ?_ ?_
  · rintro j it it' ⟨T, x⟩ hj e ⟨z, h1, h2, h3, h4, h5⟩
    dsimp only at h2 h3 h5
    have hj' : j.val < parts.val.length := by simpa using hj
    simp only [relay.Relay.merge_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, e1⟩
    step with merge_any_spec r d k p count first T z.1 z.2 hP hk hr hc hf (by rw [e1, ← hu]; exact List.getElem_mem _) h3 h4 as ⟨o, T', e3⟩
    have nx := foldlM_next hj' h1
    have er := fun e => foldlM_error (e := e) hj' h1
    rw [← e1] at nx er
    unfold Merges at e3
    split at e3 <;> rename_i ev
    · obtain ⟨a, v, rfl, e4, e5, e6⟩ := e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      step as ⟨x', ex⟩
      refine .inl ⟨_, rfl, _, nx.trans ev, ?_, e6, (merged_shape hP hk ev).2.trans h4, by simp [ex, h5]⟩
      rw [e5, ex]
      exact List.rel_append h2 (.cons e4 .nil)
    · subst e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inr ⟨_, rfl, ?_⟩
      rw [er _ ev]
  · rintro it it' ⟨x, T⟩ e ⟨z, h1, h2, h3, -⟩
    simp only [relay.Relay.merge_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h1
    simp only [h1]
    exact ⟨rfl, h2, h3⟩

end Refine.LargeEngine
