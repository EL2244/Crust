import Refine.NunatakCores.Proof.Batch.Tags.Slots
/-! # The factors of the numbers -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open seed_engine (run.Run)
open Refine.SeedEngine.Batch.Proof (cell_spec)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : run.Run} {x x' : Party}
open Fips204 (Rq ntt intt)
open Refine.Mldsa (IsMatrix)
variable {p : Profile} {o : items.Order} {A : U32} {l : Layout}

theorem red_iff {v : List U32} : Red v ↔ ∀ i < v.length, (nats v)[i]! < q :=
  ⟨fun h i _ => nats_get v i ▸ red_get h i, fun h a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← getElem!_pos v i hi, ← nats_get]; exact h i hi⟩
theorem fromSlot_get (p : Profile) {n c : ℕ} (s : ℕ) (part all : List ℕ) (hl : all.length = c * n) {i : ℕ} (hi : i < all.length) :
    (fromSlot p n s part all)[i]! = if slotOf p n (i % n) = s then
      part[i / n * (inSlot p n s).length + (inSlot p n s).idxOf (i % n)]! else all[i]! := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at hl; omega
  have h1 : i / n < all.length / n := by
    rw [hl, Nat.mul_div_cancel _ hn]; exact (Nat.div_lt_iff_lt_mul hn).2 (hl ▸ hi)
  rw [fromSlot, scattered, getElem!_pos _ i (by simpa using hi), List.getElem_mapIdx, getElem!_pos all i hi]
  simp only [h1, true_and, mem_inSlot, Nat.mod_lt i hn]
theorem fromSlot_length_at {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (part all : List T) : (fromSlot p n s part all).length = all.length := by
  simp [fromSlot, scattered]

/-- The weights of sum t by place. All places are written, so the earlier words do not matter. -/
theorem weights_spec (L : Live r x) (H : Lays p o A l x.plan) (he : p.form = .Exact) (t : Usize) (w : alloc.vec.Vec U32) {v : List ℕ}
    (ht : t.val < 9) (hw : w.val.length = attempts o * 1536) (hr : Red w.val)
    (e : each p.slots.val (List.replicate (attempts o * 1536) 0) (fun all s => match (slot l s).ties with
      | none => pure all
      | some y => do
        let l := x.link.elim [] (·.weights.getD y.tie.val [])
        need (l.length = 9 ∧ l[t.val]!.length = lanes p o 1 s ∧ ∀ a ∈ l[t.val]!, a < q)
        pure (fromSlot p (block p) s l[t.val]! all)) = .ok v) :
    batch.Batch.factors_loop0_loop0 ⟨0#usize, p.slots⟩ r l.slots p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits
      p.masks p.slots p.approvers p.sealed w t ⦃ z => nats z.val = v ∧ Red z.val ∧ z.val.length = attempts o * 1536 ⦄ := by
  have hp := H.row
  have hb := hp.block_eq
  have h64 := H.accepts.2.1
  have hN : attempts o * 1536 = attempts o * p.stages.val * block p := by rw [Nat.mul_assoc, hb.1]
  unfold batch.Batch.factors_loop0_loop0
  refine each_loop _ (fun s z a => z.val.length = attempts o * 1536 ∧ a.length = attempts o * 1536 ∧ Red z.val ∧
    ∀ i < attempts o * 1536, slotOf p (block p) (i % block p) < s → (nats z.val)[i]! = a[i]!) _ _ w e
    ⟨hw, by simp, hr, fun _ _ h => absurd h (by omega)⟩ ?_ ?_
  · rintro s it it' z a a' hs en ⟨z1, a1, z2, z3⟩ ea
    simp only [batch.Batch.factors_loop0_loop0.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slot_at H s hs) fun c hc => ?_
    subst hc
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 ((H.upper hs).ties.1.2 he)
    simp only [eu, bind_ok, pure_ok, need_ok] at ea
    obtain ⟨_, ⟨n1, n2, n3⟩, rfl⟩ := ea
    simp only [batch.read_weights, eu, bind_assoc]
    refine spec_bind (block_spec hp) fun n hn => ?_
    refine spec_bind (runs_at H hs).2 fun v hv => ?_
    refine spec_bind ((tells L.W r x L.ok L.runs).2.2.2.2 u.tie).2.2.2 fun all hall => ?_
    rw [← hall] at n1 n2 n3 ⊢
    rw [List.length_map] at n1
    step as ⟨part, hpart⟩
    have ep : (all.val.map (nats ·.val))[t.val]! = nats part.val := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, hpart]
    rw [ep] at n2 n3 ⊢
    refine spec_bind (scatter_slot_at L.W hp _ part.deref n v (.inr hn) hs (hn ▸ hv) (by show z.val.length < _; omega) ?_) fun g hg => ?_
    · rw [deref_val]
      show z.val.length / n.val * _ ≤ part.val.length
      rw [z1, hN, hn, Nat.mul_div_cancel _ (by omega), ← List.length_map (f := fun a : U32 => a.val)]
      exact (show _ = _ from n2).ge
    rw [hn, deref_val] at hg
    have e1 : nats g.val = fromSlot p (block p) s.val (nats part.val) (nats z.val) := hg
    have l1 : (nats z.val).length = attempts o * 1536 := by rw [nats, List.length_map, z1]
    have l2 : g.val.length = attempts o * 1536 := by
      rw [← List.length_map (f := fun a : U32 => a.val), show g.val.map _ = _ from e1, fromSlot_length_at, l1]
    refine (spec_ok _).2 ⟨_, rfl, l2, by rw [fromSlot_length_at, a1], red_iff.2 fun i hi => ?_, fun i hi c => ?_⟩
    · show (nats g.val)[i]! < q
      rw [e1, fromSlot_get p _ _ _ (l1.trans hN) (by rw [l1, ← l2]; exact hi)]
      split
      · rw [nats_get]; exact red_get (fun a ha => n3 _ (List.mem_map_of_mem ha)) _
      · rw [nats_get]; exact red_get z2 i
    · show (nats g.val)[i]! = _
      rw [e1, fromSlot_get p _ _ _ (l1.trans hN) (l1 ▸ hi), fromSlot_get p _ _ _ (a1.trans hN) (a1 ▸ hi)]
      split
      · rfl
      · exact z3 i hi (by omega)
  · rintro it it' z en ⟨z1, a1, z2, z3⟩
    simp only [batch.Batch.factors_loop0_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by rw [nats, List.length_map, z1, a1]) fun i h1 h2 => ?_, z2, z1⟩
    rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2]
    exact z3 i (a1 ▸ h2) (hp.slotOf_lt (.inr rfl) _)

/-- The factors of one attempt. -/
def column (A : Mat) (a : Vector Rq 6) : List Fq := flat (Vector.ofFn fun s : Fin 5 => conj (intt (Vector.ofFn fun i =>
  -eighth * ∑ r : Fin 6, A[r][s][i] * (ntt (conj a[r]))[i])))
theorem transposed_eq (A : Mat) (w : List Fq) : transposed A w = (List.range (w.length / 1536)).flatMap fun k => column A (polysAt 6 w k) := rfl
theorem columns_spec (W : Words64) {M : Mat} (a : mldsa.ring.Matrix) (w all : alloc.vec.Vec U32) (n : Usize) (ha : IsMatrix a M) (hn : n.val ≤ 64)
    (hw : w.val.length = n.val * 1536) (hr : Red w.val) (h0 : all.val = []) :
    batch.Batch.factors_loop0_loop1 ⟨0#usize, n⟩ a w all ⦃ z => HoldsQ z.val (transposed M (w.val.map res)) ∧ z.val.length = n.val * 1280 ⦄ := by
  have len (k : ℕ) : ((List.range k).flatMap fun k => column M (polysAt 6 (w.val.map res) k)).length = k * 1280 :=
    runs_length _ _ _ fun _ => flat_length _
  unfold batch.Batch.factors_loop0_loop1
  refine index_loop _ (fun k z => HoldsQ z.val ((List.range k).flatMap fun k => column M (polysAt 6 (w.val.map res) k))) _ _ _ _ (by simp)
    (by simp [HoldsQ, h0, Red]) ?_ ?_
  · intro k it it' z hk en hz
    simp only [batch.Batch.factors_loop0_loop1.body, en, bind_tc_ok]
    have c := core_val
    step as ⟨i, hi⟩
    step as ⟨s, s1, s2⟩
    have sl : 1536 ≤ s.val.length := by rw [s1, List.length_drop, hi, c]; omega
    have zl := hz.length
    rw [len] at zl
    refine spec_bind (transposed_spec W a s z ha sl (fun u hu => hr u (List.mem_of_mem_drop (s1 ▸ hu))) (by omega) hz.1) fun g hg => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.flatMap_append, ← hz.2]
    convert hg using 2
    rw [transposed_eq, List.length_take, List.length_map, min_eq_left sl]
    simp only [Nat.div_self (show 0 < 1536 by decide), List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [← polysAt_drop, s1, hi, c]
    refine congrArg _ (byPlace_congr fun j hj => ?_)
    simp only [Nat.mul_zero, Nat.zero_add]
    have : 1536 ≤ ((w.val.drop (256 * 6 * k.val)).map res).length := by simp; omega
    show _ = (List.take 1536 ((w.val.drop (256 * 6 * k.val)).map res))[j]!
    rw [getElem!_pos (List.take _ _) j (by simp at this ⊢; omega), List.getElem_take, getElem!_pos _ j (by omega)]
  · intro it it' z en hz
    simp only [batch.Batch.factors_loop0_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [hz.length, len]⟩
    rwa [transposed_eq, List.length_map, hw, Nat.mul_div_cancel _ (by decide)]

/-- The lists of numbers of each slot. -/
def Rows (k : ℕ) (f : List (alloc.vec.Vec (alloc.vec.Vec U32))) (g : ℕ → List (List ℕ)) : Prop :=
  f.length = k ∧ ∀ s (h : s < f.length), f[s].val.map (nats ·.val) = g s
theorem parts_spec {P : Plan} (W : Words64) (H : Lays p o A l P) (f : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32))) (all : alloc.vec.Vec U32)
    {g : ℕ → List (List ℕ)} (hf : Rows p.slots.val f.val g) (hg : ∀ s, (g s).length < 9) (ha : all.val.length < 2 ^ 32) :
    batch.Batch.factors_loop0_loop2 ⟨0#usize, p.slots⟩ l.slots f all ⦃ z =>
      Rows p.slots.val z.val fun s => g s ++ [toSlot p 1280 s (nats all.val)] ⦄ := by
  unfold batch.Batch.factors_loop0_loop2
  refine index_loop _ (fun k z => Rows p.slots.val z.val fun s => if s < k then g s ++ [toSlot p 1280 s (nats all.val)] else g s) _ _ _ _ (by simp)
    (by simpa using hf) ?_ ?_
  · intro s it it' z hs en ⟨z1, z2⟩
    simp only [batch.Batch.factors_loop0_loop2.body, en, bind_tc_ok]
    step as ⟨v, back, hv, hb⟩
    refine spec_bind (slot_at H s hs) fun c hc => ?_
    subst hc
    refine spec_bind (runs_at H hs).1 fun u hu => ?_
    refine spec_bind (gather_slot_at W H.row all.deref _ u (.inl nonce_val) hs (nonce_val ▸ hu) (by rwa [deref_val])) fun d hd => ?_
    have e0 := z2 s.val (by omega)
    simp only [lt_irrefl, if_false, ← hv] at e0
    have vl : v.val.length < 9 := by have := hg s.val; rwa [← e0, List.length_map] at this
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hb, z1], fun k hk => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · rename_i c
      subst c
      rw [if_pos (by omega), hv', List.map_append, e0, List.map_singleton, hd, nonce_val, deref_val]
    · rw [z2 k (by simpa [hb] using hk)]
      beta_reduce
      by_cases c : k < s.val
      · rw [if_pos c, if_pos (by omega)]
      · rw [if_neg c, if_neg (by omega)]
  · intro it it' z en ⟨z1, z2⟩
    simp only [batch.Batch.factors_loop0_loop2.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, z1, fun s h => (z2 s h).trans (if_pos (by omega))⟩

theorem factors_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (he : sh.group.profile.form = .Exact)
    (e : factors sh.group.profile (matrix sh.group) y = .ok y') : batch.Batch.factors b sh ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  have H := h.layout.2
  have h64 := H.accepts.2.1
  have L := h.live W
  simp only [factors, bind_ok, pure_ok] at e
  obtain ⟨all, e1, x', e2, rfl⟩ := e
  obtain ⟨a1, a2⟩ := mapM_ok e1
  rw [List.length_range] at a1 a2
  unfold batch.Batch.factors
  rw [h.layout.1]
  refine spec_bind (Batch.Proof.fromElem_spec _ _ (Batch.Proof.vecClone_eq _ (Batch.Proof.vecClone_eq _ fun _ => rfl) _) _) fun f hf => ?_
  step as ⟨v, hv⟩
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun w hw => ?_
  have cl : v.val.length = attempts y.order * 1536 := by rw [hv, h.core.1.length, h.core.2]
  refine spec_bind (Pₘ := fun z => Rows sh.group.profile.slots.val z.val fun s => all.map (toSlot sh.group.profile 1280 s)) ?_ fun f1 ⟨f1l, f1r⟩ => ?_
  · unfold batch.Batch.factors_loop0
    have nine : seed_engine.program.SUMS.val = 9 := by unfold seed_engine.program.SUMS; rfl
    refine index_loop _ (fun t z => Rows sh.group.profile.slots.val z.1.val (fun s => (all.take t).map (toSlot sh.group.profile 1280 s)) ∧
      z.2.val.length = attempts y.order * 1536 ∧ Red z.2.val) _ _ _ (f, w) (by simp)
      ⟨⟨by simp [hf], fun s _ => by simp [hf]⟩, by simp [hw, cl], fun a ha => by rw [hw] at ha; rw [List.eq_of_mem_replicate ha]; decide⟩ ?_ ?_
    · rintro t it it' ⟨g, u⟩ ht en ⟨g1, u1, u2⟩
      dsimp only at g1 u1 u2
      rw [nine] at ht
      have et := a2 t.val ht
      simp only [getElem!_pos (List.range 9) t.val (by simpa using ht), List.getElem_range, bind_ok, pure_ok, h.core.2] at et
      obtain ⟨ws, e3, e4⟩ := et
      simp only [batch.Batch.factors_loop0.body, en, bind_tc_ok]
      refine spec_bind (weights_spec L H he t u ht u1 u2 e3) fun u' ⟨k1, k2, k3⟩ => ?_
      step as ⟨z, hz⟩
      have c := core_val
      step as ⟨n, hn⟩
      have en' : n.val = attempts y.order := by rw [hn, c]; simp [k3]
      refine spec_bind (columns_spec W sh.group.a u' (alloc.vec.Vec.with_capacity U32 z.len) n hs.group.matrix.2 (en' ▸ h64) (en' ▸ k3) k2
        (by simp [alloc.vec.Vec.with_capacity])) fun c1 ⟨c2, c3⟩ => ?_
      refine spec_bind (parts_spec W H g c1 g1 (fun s => by simp; omega) (by omega)) fun g' hg' => ?_
      refine (spec_ok _).2 ⟨_, rfl, ?_, k3, k2⟩
      have e5 : nats c1.val = all[t.val]! := by
        rw [← e4, ← k1, show asQ (nats u'.val) = u'.val.map res by simp [asQ, nats, res], ← c2.2, List.map_map]
        exact List.map_congr_left fun a ha => (ZMod.val_cast_of_lt (c2.1 a ha)).symm
      rw [e5] at hg'
      convert hg' using 2 with s
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, getElem!_pos all _ (by omega)]; rfl
    · rintro it it' ⟨g, u⟩ en ⟨g1, -⟩
      simp only [batch.Batch.factors_loop0.body, en, bind_tc_ok]
      rw [nine, ← a1, List.take_length] at g1
      exact (spec_ok _).2 ⟨_, rfl, g1⟩
  refine spec_bind (Pₘ := fun r' => Live r' x' ∧ Still y.x x') ?_ fun r' ⟨L', s'⟩ => ?_
  · unfold batch.Batch.factors_loop1
    refine each_loop _ (fun i s a => Live s.1 a ∧ Still y.x a ∧ s.2.val.length = sh.group.profile.slots.val ∧
      ∀ k, i ≤ k → s.2.val[k]? = f1.val[k]?) _ _ (b.run, f1) e2 ⟨L, .refl _, f1l, fun _ _ => rfl⟩ ?_ ?_
    · rintro i it it' ⟨r1, d⟩ a a' hi en ⟨L1, s1, l1, k1⟩ ea
      dsimp only at L1 l1 k1
      simp only [batch.Batch.factors_loop1.body, en, bind_tc_ok]
      refine spec_bind (slot_at H i hi) fun c hc => ?_
      subst hc
      obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 ((H.upper hi).ties.1.2 he)
      obtain ⟨k, ek, -⟩ := ((H.upper hi).ties.2 u eu).2.2.2
      simp only [eu, ek, Option.map_some, bind_ok, pure_ok, need_ok] at ea ⊢
      obtain ⟨_, m, rfl⟩ := ea
      refine take_at d i (by omega) (f := fun c w => do let r2 ← run.Run.give_factors r1 (.Given k) c; ok (ControlFlow.cont (it', r2, w)))
        fun w wl wk => ?_
      have ed : d.val[i.val] = f1.val[i.val] := by
        have := k1 i.val le_rfl
        rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      have er := f1r i.val (by omega)
      beta_reduce at er
      rw [← er, ← ed] at m ⊢
      refine spec_bind ((gifts W r1 a L1.ok L1.runs k 0).2.2.2.2.2.2 _ m) fun r2 L2 => ?_
      exact (spec_ok _).2 ⟨_, rfl, ⟨W, L1.ok, L2⟩, s1, wl.trans l1, fun k hk => (wk k (by omega)).trans (k1 k (by omega))⟩
    · rintro it it' ⟨r1, d⟩ en ⟨L1, s1, -⟩
      simp only [batch.Batch.factors_loop1.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, L1, s1⟩
  · have k := h.with L' s'
    exact (spec_ok _).2 ⟨⟨k.run, ⟨rfl, k.layout.2⟩, k.rank, k.nonce, k.core, k.carried, k.g, k.own, k.masks, k.joint, k.difference⟩, rfl, rfl, s'⟩

end Refine.NunatakCores.Prep
