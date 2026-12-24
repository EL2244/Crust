import Refine.LargeEngine.Proof.Relay.Deal.Pool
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

variable [W : Fact Words64]
theorem kind_first (code : program.Code) : (partsOf code)[0]? = some (ringOf code, some (kindOf code)) := by cases code <;> rfl

theorem hand_pool_spec {r d T z calls lanes} (p : Slice Text) (k : Usize) (held : Slice base.Data) (V : List Vector) (hP : Formed d.plan)
    (hk : k.val < d.plan.pools.val.length) (h : OnTable r d T p.val z calls lanes) (hV : AreData held.val V)
    (hs : List.Forall₂ (PartOk d.plan k.val) V (partsOf (poolAt d.plan k.val).1)) (hc : calls < 2 ^ 50) (hl' : lanes < 2 ^ 48) :
    let code := (poolAt d.plan k.val).1; let n := drawnLanes d.plan k.val
    relay.Relay.hand_pool r k (ringOf code, some (kindOf code)) held p ⦃ r' held' p' => r'.view = r.view ∧ r'.held = r.held ∧
      AreData held'.val (if n = 0 then V else settled d k.val V) ∧ OnTable r' d T p'.val (if n = 0 then z else d.handed z (ringOf code) (kindOf code) n k.val
        (some (gathered d.plan k.val (d.plan.terms.n.val * coords (ringOf code)) (gridAt V 0))) none) (calls + 1) (lanes + n) ⦄ := by
  intro code n
  unfold relay.Relay.hand_pool
  rw [h.names.1]
  step with ((ordered_holds W.out _ hP).1 k).2.2 as ⟨nodes, m, hn, hm⟩
  by_cases c : n = 0
  · rw [if_neg (by simp only [gt_iff_lt, UScalar.lt_equiv]; simp; omega)]
    simp only [spec_ok, if_pos c]
    exact ⟨rfl, rfl, hV, h.mono (by omega) (by omega)⟩
  · rw [if_pos (by simp only [gt_iff_lt, UScalar.lt_equiv]; simp; omega)]
    simp only [if_neg c]
    have key := fun {Self ty} (H : base.Held Self (UScalar ty)) [HeldLaws H (ringOf code)] =>
      hand_drawn_spec H p k m nodes.deref held V hP hk h rfl (by simpa [alloc.vec.Vec.deref] using hn) hm (hm ▸ c) hV hs hc hl'
    rw [hm] at key
    generalize ringOf code = ρ at key ⊢
    cases ρ <;> simp only [Ring.eq_eq, bind_tc_ok, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true] <;>
      exact spec_mono (key _) fun ⟨_, _, _⟩ ⟨h1, h2, h3, h4⟩ => ⟨h2, h3, h1, h4⟩

theorem kept_ok {d : Desk} (hP : Formed d.plan) {k : ℕ} (hk : k < d.plan.pools.val.length) {V : List Vector}
    (hs : List.Forall₂ (PartOk d.plan k) V (partsOf (poolAt d.plan k).1)) :
    List.Forall₂ (fun v x => Desk.Keeps d.plan k x.2 v x.1) (if drawnLanes d.plan k = 0 then V else settled d k V)
      (partsOf (poolAt d.plan k).1).zipIdx := by
  have one := (hP.pools.2 k hk).2.1
  have l := hs.length_eq
  refine List.forall₂_iff_get.2 ⟨by split <;> simp [settled, l], fun i h1 h2 => ?_⟩
  have hi : i < V.length := by simpa [l] using h2
  have a := (List.forall₂_iff_get.1 hs).2 i hi (l ▸ hi)
  simp only [List.get_eq_getElem, List.getElem_zipIdx, zero_add] at a ⊢
  generalize (partsOf (poolAt d.plan k).1)[i]'(l ▸ hi) = x at a
  obtain ⟨ρ, _ | κ⟩ := x
  · change V[i] = none at a
    split
    · exact a
    · simp only [settled, List.getElem_mapIdx, a, Desk.Keeps, withParity, ite_self]
  · change Sized V[i] _ _ _ at a
    split
    · simp only [Desk.Keeps]; rw [if_neg (by omega)]; exact a
    · simp only [settled, List.getElem_mapIdx, Desk.Keeps]
      by_cases c : i = 0
      · by_cases e : drawnLanes d.plan k = (poolAt d.plan k).2.val <;> simp only [c, e, and_self, if_true, if_false, and_false, true_and] at a ⊢
        exact a
      · simp only [c, false_and, if_false]
        obtain ⟨g, e, a⟩ := a
        rw [e]; cases ρ <;> exact ⟨_, rfl, a⟩

theorem pool_spec {r d z calls lanes} (T p : Slice Text) (k : Usize) (hP : Formed d.plan) (hk : k.val < d.plan.pools.val.length)
    (h : OnTable r d T.val p.val z calls lanes) (hz : z.held.length = k.val) (hc : calls < 2 ^ 50) (hl : lanes < 2 ^ 48) :
    relay.Relay.pool r k T p ⦃ o r' T' p' => Phase r d (d.pool z k.val) (calls + 1) (lanes + (poolAt d.plan k.val).2.val)
      (fun y => ∃ V, y.held = z.held ++ [V] ∧ List.Forall₂ (fun v x => Desk.Keeps d.plan k.val x.2 v x.1) V (partsOf (poolAt d.plan k.val).1).zipIdx)
      o r' T' p' ⦄ := by
  have um := Calls.wide
  have ms := hP.mass; have := Build.pools_le d.plan
  have Pl := pooled_holds W.out
  unfold relay.Relay.pool
  rw [h.names.1, Build.idx _ _ hk, ← Build.poolAt_lt hk, ← Prod.eta (poolAt d.plan k.val)]
  simp only [bind_tc_ok, uncurry_apply_pair]
  step with (Pl.1 (poolAt d.plan k.val).1).1 as ⟨parts, hp⟩
  step with (Pl.2 _ hP.terms).2.1 r.view d.plan.pools.deref k (by simpa [alloc.vec.Vec.deref] using hk) (by simp [alloc.vec.Vec.deref]; omega)
    (fun x m => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show x ∈ d.plan.pools.val by simpa [alloc.vec.Vec.deref] using m)
      have := (hP.pools.2 i hi).2.1; have := Build.pool_le d.plan i
      rw [← Build.poolAt_lt hi]; omega) as ⟨first, hf⟩
  step with merge_all_spec r d k.val parts.deref _ first T z.texts hP hk h.names.1 rfl
    (by rw [hf, h.names.2.1]; simp [alloc.vec.Vec.deref]) (by simpa [alloc.vec.Vec.deref] using hp) h.texts.1 h.texts.2 as ⟨o, T', held, ho⟩
  rw [pool_eq]
  split at ho <;> rename_i ev <;> rw [ev]
  · rename_i y
    obtain ⟨rfl, h1, h2⟩ := ho
    obtain ⟨⟨V, e1, hs⟩, h3⟩ := merged_all hP hk _ ev
    rw [List.nil_append] at e1
    rw [← e1] at hs
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
    have p0 := kind_first (poolAt d.plan k.val).1
    rw [← hp] at p0
    obtain ⟨l0, p0⟩ := List.getElem?_eq_some_iff.1 p0
    step as ⟨part, ep⟩
    obtain rfl : part = _ := ep.trans p0
    simp only [bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
    have h' : OnTable r d T'.val p.val { z with texts := y.2 } calls lanes := { h with texts := ⟨h2, h3.trans h.texts.2⟩ }
    step with hand_pool_spec p k _ y.1 hP hk h' h1 hs hc hl as ⟨r', held', p', a1, a2, a3, a4⟩
    have : r'.held.val.length = k.val := by rw [a2, h.held.length_eq, hz]
    step as ⟨v, hv⟩
    have le := (hP.pools.2 k.val hk).2.2.1
    have ko := kept_ok hP hk hs
    have hh : List.Forall₂ (fun a b => AreData a.val b) v.val (z.held ++ [if drawnLanes d.plan k.val = 0 then y.1 else settled d k.val y.1]) := by
      rw [hv, a2]; exact List.rel_append h.held (.cons a3 .nil)
    by_cases c : drawnLanes d.plan k.val = 0 <;> simp only [c, if_true, if_false] at a4 hh ko ⊢
    · exact ⟨rfl, OnTable.mono { a4 with held := hh } le_rfl (by omega), a1, _, rfl, ko⟩
    · exact ⟨rfl, OnTable.mono { a4 with held := hh } le_rfl (by omega), a1, _, rfl, ko⟩
  · subst ho
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
    exact ⟨rfl, rfl, rfl⟩

theorem pools_sum (P : Plan) (i : ℕ) (hi : i ≤ P.pools.val.length) : ((List.range i).map fun k => (poolAt P k).2.val).sum ≤ mass P := by
  have a := sum_le_range (l := List.range i) (n := P.pools.val.length) List.nodup_range (fun j m => by simp at m; omega) fun k => (poolAt P k).2.val
  have e : ((List.range P.pools.val.length).map fun k => (poolAt P k).2.val) = P.pools.val.map (·.2.val) :=
    List.ext_getElem (by simp) fun j h1 h2 => by simp [Build.poolAt_lt (show j < _ by simpa using h2)]
  have b := List.sum_le_sum (l := P.pools.val) (f := (·.2.val)) (g := fun x => x.2.val + 1) fun _ _ => by omega
  rw [e] at a
  unfold mass; omega

theorem pools_spec (r : relay.Relay) (d : Desk) (texts replies : Slice Text) (z : Table) (hP : Formed d.plan)
    (hz : z.held = []) (h : OnTable r d texts.val replies.val z 0 0) :
    relay.Relay.pools r texts replies ⦃ o r' texts' replies' => Phase r d ((List.range d.plan.pools.val.length).foldlM d.pool z)
      d.plan.pools.val.length (2 ^ 36) (fun y => HeldOk d.plan y.held) o r' texts' replies' ⦄ := by
  have ms := hP.mass; have := Build.pools_le d.plan
  unfold relay.Relay.pools relay.Relay.pools_loop
  rw [h.names.1]
  refine exit_loop _ (fun i (s : relay.Relay × Slice Text × Slice Text) => ∃ y, ((List.range d.plan.pools.val.length).take i).foldlM d.pool z = .ok y ∧
    OnTable s.1 d s.2.1.val s.2.2.val y i ((List.range i).map fun k => (poolAt d.plan k).2.val).sum ∧ s.1.view = r.view ∧ y.held.length = i ∧
    ∀ k < i, List.Forall₂ (fun v x => Desk.Keeps d.plan k x.2 v x.1) (y.held.getD k []) (partsOf (poolAt d.plan k).1).zipIdx) _ _ _
    ⟨z, rfl, h, rfl, by simp [hz], by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, T, p⟩ hk e ⟨y, h1, h2, h3, h4, h5⟩
    have hk' : k.val < d.plan.pools.val.length := by simpa using hk
    have := pools_sum d.plan k.val hk'.le
    simp only [relay.Relay.pools_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with pool_spec T p k hP hk' h2 h4 (by omega) (by omega) as ⟨o, x', T', p', e3⟩
    have nx := foldlM_next (i := k.val) (by simpa using hk') h1
    have er := fun e => foldlM_error (e := e) (i := k.val) (by simpa using hk') h1
    simp only [List.getElem_range] at nx er
    unfold Phase at e3
    split at e3 <;> rename_i ev
    · obtain ⟨rfl, e4, e5, V, e6, e7⟩ := e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inl ⟨_, rfl, _, nx.trans ev, by simpa [List.range_succ] using e4, e5.trans h3, by simp [e6, h4], fun j hj => ?_⟩
      rw [e6]
      by_cases c : j = k.val
      · subst c; rw [List.getD_append_right _ _ _ _ h4.le]; simpa [h4] using e7
      · rw [List.getD_append _ _ _ _ (by omega)]; exact h5 j (by omega)
    · obtain ⟨rfl, e4, e5⟩ := e3
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok, residual_eq]
      refine .inr ⟨_, rfl, ?_⟩
      rw [er _ ev]
      exact ⟨rfl, e4.trans (h2.names.1.trans h.names.1.symm), e5.trans h3⟩
  · rintro it it' ⟨x, T, p⟩ e ⟨y, h1, h2, h3, h4, h5⟩
    simp only [relay.Relay.pools_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have := pools_sum d.plan _ le_rfl
    rw [List.take_of_length_le (by simp)] at h1
    rw [h1]
    simp only [alloc.vec.Vec.len_val] at h2 h4 h5
    exact ⟨rfl, h2.mono le_rfl (this.trans (by omega)), h3, h4, fun k hk => h5 k (h4 ▸ hk)⟩

end Refine.LargeEngine
