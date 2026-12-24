import Refine.LargeEngine.Proof.Run.Take.Keep
/-! The slices of Deal: drawn vectors, pool by pool, and chosen vectors. -/
noncomputable section
namespace Refine.LargeEngine.Reply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof

theorem draft_at {v : alloc.vec.Vec (alloc.vec.Vec base.Data)} {D : List (List Vector)} (h : List.Forall₂ (fun a b => AreData a.val b) v.val D)
    (a b : Usize) {ρ : Ring} {planes n : ℕ} (hs : Sized ((D.getD a.val []).getD b.val none) ρ planes n) :
    ∃ x d, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v a = ok x ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) x b = ok d ∧ IsData d (some (ρ, gridAt (D.getD a.val []) b.val)) := by
  obtain ⟨e, -, -⟩ := hs.grid
  have h2 : b.val < (D.getD a.val []).length := lt_of_getD (d := none) (by rw [e]; simp)
  have h1 : a.val < v.val.length := h.length_eq ▸ lt_of_getD (d := []) (List.ne_nil_of_length_pos (by omega))
  have k := forall₂_getD h h1 []
  have h3 : b.val < v.val[a.val].val.length := k.length_eq ▸ h2
  have k' := forall₂_getD k h3 none
  rw [e] at k'
  exact ⟨_, _, Build.idx _ _ h1, Build.idx _ _ h3, k'⟩
theorem drawn_code {P : Plan} (hP : Formed P) {k i : ℕ} (hi : i ∈ drawnOf P k) : i < P.nodes.val.length ∧ 1 ≤ (nodeAt P i).count.val ∧
    ((poolAt P k).1 = .Source (nodeAt P i).ring (nodeAt P i).shape ∨ (poolAt P k).1 = .Lift (nodeAt P i).ring) := by
  obtain ⟨h1, x, e, rfl⟩ : i < P.nodes.val.length ∧ ∃ x, (nodeAt P i).op = .Drawn x ∧ x.pool.val = k := by simpa [drawnOf] using hi
  obtain ⟨h2, -, -, h⟩ := hP.nodes i h1
  rw [e] at h
  exact ⟨h1, h2, h.2.2.imp (·.2.1) (·.2.2.1)⟩
theorem parts_head (code : program.Code) : ∃ l, partsOf code = (ringOf code, some (kindOf code)) :: l := by cases code <;> exact ⟨_, rfl⟩
theorem filter_at {p : ℕ → Bool} {n i : ℕ} (hi : i < n) (h : p i = true) :
    ((List.range n).filter p)[((List.range i).filter p).length]? = some i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [Nat.add_assoc, List.range_add, List.filter_append, List.getElem?_append_right le_rfl, Nat.sub_self, List.range_succ_eq_map]
  simp [h]

variable {r : run.Run} {s : Party} {t : Text} {z : Taking} {calls : ℕ} {p : ℕ → Prop}
section
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ]
theorem take_drawn_spec (hO : On r s) (hA : At s r t z calls p) (k lanes : Usize) (nodes : Slice Usize) (hc : calls < 2 ^ 50)
    (hk : k.val < s.plan.pools.val.length) (hn : nats nodes.val = drawnOf s.plan k.val) (hl : lanes.val = drawnLanes s.plan k.val)
    (hρ : ringOf (poolAt s.plan k.val).1 = ρ) (pos : lanes > 0#usize) :
    run.Run.take_drawn H r (kindOf (poolAt s.plan k.val).1, k) (nodes, lanes) t ⦃ o r' t' =>
      Done r s (s.takePool z k.val) (calls + 1) (fun j => p j ∨ j ∈ drawnOf s.plan k.val) () o r' t' ⦄ := by
  have := Calls.words64 H.BaseInst
  have hP := hO.ready.plan.1
  have pos : drawnLanes s.plan k.val ≠ 0 := by scalar_tac
  obtain ⟨l, el⟩ := parts_head (poolAt s.plan k.val).1
  have hs := forall₂_getD ((hO.ready.drafts hO.live).2.1 _ hk).flip (i := 0) (by simp [el]) none
  simp only [el, List.getElem_cons_zero, hρ] at hs
  obtain ⟨x, d, e1, e2, hd⟩ := draft_at hO.drafts k 0#usize hs
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil (drawnOf s.plan k.val) fun e => pos (by simp [drawnLanes, e])
  have good := (hP.pools.2 _ hk).1
  have use : InUse s.plan.terms ρ (kindOf (poolAt s.plan k.val).1) ∧ kindOf (poolAt s.plan k.val).1 ≠ .Gate := by
    rcases (drawn_code hP hi).2.2 with e | e <;> rw [e] at good hρ ⊢ <;> subst hρ
    · exact ⟨good, nofun⟩
    · exact ⟨.inl (by rcases good with c | c <;> simp [ringOf, Admits, c]), nofun⟩
  have := Build.pools_le s.plan; have := hP.mass
  simp only [run.Run.take_drawn, uncurry_apply_pair, e1, e2, bind_tc_ok, Party.takePool, if_neg pos, hρ]
  step with Calls.Base.RING_spec H.BaseInst as ⟨σ, hσ⟩
  step with Calls.Ring.planes_spec as ⟨w, hw⟩
  rw [hσ] at hw
  step with gathered_spec H r.plan (hO.plan ▸ hP) k.val (hO.plan ▸ hk) nodes lanes w d _ (hO.plan ▸ hn) (hO.plan ▸ hl) hd
    (hw.trans (Sized.grid hs).2.1.symm).le (hO.plan ▸ (Sized.grid hs).2.2) as ⟨y, hy⟩
  rw [hO.plan, hw] at hy
  rw [← hn]
  exact slices_spec H hO hA _ k y _ nodes hy (gathered_shape ..).1 use.1 use.2 (by omega) hc (fun j hj => by
    obtain ⟨a, -, e | e⟩ := drawn_code hP (hn ▸ hj) <;> exact ⟨a, by rw [← hρ, e]; rfl⟩) (by rw [hn, (gathered_shape ..).2]; rfl)
theorem take_sums_spec (hO : On r s) (hA : At s r t z calls p) (i a : Usize) (hc : calls < 2 ^ 50) (v : Vector)
    (hi : ((chosenAt s.plan).zip (s.drafts.getD s.plan.pools.val.length []))[a.val]? = some (i.val, v)) (hρ : (nodeAt s.plan i.val).ring = ρ) :
    run.Run.take_sums H r i a t ⦃ o r' t' => Done r s (s.takeChosen z (i.val, v)) (calls + 1) (fun j => p j ∨ j ∈ [i.val]) 1#usize o r' t' ⦄ := by
  have := Calls.words64 H.BaseInst
  have hP := hO.ready.plan.1
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
  obtain ⟨lt, n, e⟩ : i.val < s.plan.nodes.val.length ∧ ∃ run, (nodeAt s.plan i.val).op = .Chosen run := by
    simpa [chosenAt] using List.mem_of_getElem? h1
  obtain ⟨h3, h1⟩ := List.getElem?_eq_some_iff.1 h1
  have ev : (s.drafts.getD s.plan.pools.val.length []).getD a.val none = v := by rw [List.getD_eq_getElem?_getD, h2]; rfl
  have hs := forall₂_getD (hO.ready.drafts hO.live).2.2 h3 none
  simp only [h1, hρ] at hs
  have el : (alloc.vec.Vec.len r.plan.pools).val = s.plan.pools.val.length := by simp [hO.plan]
  obtain ⟨x, d, e1, e2, hd⟩ := draft_at hO.drafts (alloc.vec.Vec.len r.plan.pools) a (el ▸ hs)
  rw [el, gridAt, ev] at hd
  rw [ev] at hs
  obtain ⟨-, -, -, good⟩ := hP.nodes _ lt
  rw [e, hρ] at good
  have use : InUse s.plan.terms ρ (.Aimed (nodeAt s.plan i.val).shape) := .inl (by rcases good.2.2.1 with c | c <;> simp [Admits, c, good.2.1])
  have := Build.nodes_le s.plan; have := hP.mass
  have en : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) r.plan.nodes i = ok (nodeAt s.plan i.val) := by
    rw [hO.plan, Build.idx _ _ lt, Build.nodeAt_lt lt]
  simp only [run.Run.take_sums, en, e1, e2, bind_tc_ok, Party.takeChosen, hρ]
  step with Calls.seen_spec H d _ hd as ⟨y, hy, _⟩
  step with Calls.Planes.clone_spec _ H.BaseInst as ⟨y', hy'⟩
  step with turns_spec H hO hA _ i y' _ (hy' ▸ hy) (Sized.grid hs).2.1 use nofun (by omega) hc as ⟨o, turns, t', x', k1, k2, k3⟩
  obtain ⟨_, u, rfl, e, k4, k5⟩ | ⟨u, rfl, e⟩ := matches_cases k1 <;> rw [e]
  · simp only [branchOk, bind_tc_ok]
    obtain ⟨e3, e4⟩ := takeSlices_shape e
    have := hA.points.length_eq; have := hA.filled.1
    step with Calls.Held.hold_spec H as ⟨d', _, hd'⟩
    step as ⟨_, back, _, hb⟩
    subst hρ
    refine ⟨rfl, rfl, ?_, k4, ⟨k2, k3⟩,
      filled_mono (filled_set hA.filled (e3.trans (Sized.grid hs).2.1) (e4.trans (Sized.grid hs).2.2)) fun _ _ c => by simpa using c⟩
    simpa [hb, AreData] using set₂ hA.points ((hd' _).2 k5) _
  · simp only [branchErr, fromErr, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
end

variable [W : Fact Words64]
theorem take_pool_spec (hO : On r s) (hA : At s r t z calls p) (k : Usize) (hc : calls < 2 ^ 50) (hk : k.val < s.plan.pools.val.length) :
    run.Run.take_pool r k t ⦃ o r' t' => Done r s (s.takePool z k.val) (calls + 1) (fun j => p j ∨ j ∈ drawnOf s.plan k.val) () o r' t' ⦄ := by
  have hP := hO.ready.plan.1
  unfold run.Run.take_pool
  rw [hO.plan]
  refine spec_bind ((ordered_holds W.out _ hP).1 k).2.2 ?_
  rintro ⟨nodes, lanes⟩ ⟨hn, hl⟩
  rw [Build.idx _ _ hk, bind_tc_ok, ← Build.poolAt_lt hk, Build.unc]
  step with ((pooled_holds W.out).1 _).1 as ⟨v, hv⟩
  obtain ⟨l, el⟩ := parts_head (poolAt s.plan k.val).1
  rw [← alloc.vec.Vec.index_slice_index, Build.idx' (x := (ringOf (poolAt s.plan k.val).1, some (kindOf (poolAt s.plan k.val).1))) (by simp [hv, el])]
  simp only [bind_tc_ok, uncurry_apply_pair]
  split
  · have hn : nats (alloc.vec.Vec.deref nodes).val = drawnOf s.plan k.val := by simpa using hn
    rw [Build.ringEq, bind_tc_ok]
    generalize e : ringOf (poolAt s.plan k.val).1 = ρ
    cases ρ <;> simp only [reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true] <;>
      exact take_drawn_spec _ hO hA k lanes _ hc hk hn hl e ‹_›
  · have e : drawnLanes s.plan k.val = 0 := by scalar_tac
    rw [Party.takePool, if_pos e]
    refine (spec_ok _).2 ⟨rfl, rfl, hA.mono (by omega) fun j _ c => c.resolve_right fun d => ?_⟩
    have := (drawn_code hP d).2.1
    have := Build.le_sum (fun i => (nodeAt s.plan i).count.val) d
    unfold drawnLanes at e; omega
theorem take_pools_spec (hO : On r s) (hA : At s r t z calls p) (hc : calls < 2 ^ 49) : run.Run.take_pools r t ⦃ o r' t' =>
    Done r s ((List.range s.plan.pools.val.length).foldlM s.takePool z) (calls + s.plan.pools.val.length)
      (fun j => p j ∨ ∃ k < s.plan.pools.val.length, j ∈ drawnOf s.plan k) () o r' t' ⦄ := by
  have := Build.pools_le s.plan; have := hO.ready.plan.1.mass
  unfold run.Run.take_pools run.Run.take_pools_loop
  refine exit_loop _ (fun i (y : run.Run × Text) => ∃ z', Sofar r s s.takePool (List.range s.plan.pools.val.length) (drawnOf s.plan) z calls p
    i y.1 y.2 z') _ _ _ ⟨z, .zero hA⟩ ?_ ?_
  · rintro i it it' ⟨r', t'⟩ hi e ⟨z', h⟩
    have hi : i.val < s.plan.pools.val.length := by simpa [hO.plan] using hi
    simp only [run.Run.take_pools_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with take_pool_spec (hO.same h.1) h.2.2 i (by omega) hi as ⟨o, r'', t'', hd⟩
    obtain ⟨rfl, k⟩ | ⟨x, rfl, k⟩ := h.next (by simpa using hi) (by rw [List.getElem_range]; exact hd)
    · simp only [branchOk, bind_tc_ok]
      exact (spec_ok _).2 (.inl ⟨_, rfl, k⟩)
    · simp only [branchErr, fromErr, bind_tc_ok]
      exact (spec_ok _).2 (.inr ⟨_, rfl, k _ _⟩)
  · rintro it it' ⟨r', t'⟩ e ⟨z', h⟩
    simp only [run.Run.take_pools_loop.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len r.plan.pools).val = (List.range s.plan.pools.val.length).length by simp [hO.plan]] at h
    exact (spec_ok _).2 ⟨_, rfl, h.done.mono (by simp) fun _ _ c => by simpa using c⟩
theorem take_node_spec (hO : On r s) (i a : Usize) (lt : i.val < s.plan.nodes.val.length) :
    (¬ (∃ run, (nodeAt s.plan i.val).op = .Chosen run) → run.Run.take_node r i a t = ok (.Ok 0#usize, r, t)) ∧
    (At s r t z calls p → calls < 2 ^ 50 → ∀ v, ((chosenAt s.plan).zip (s.drafts.getD s.plan.pools.val.length []))[a.val]? = some (i.val, v) →
      run.Run.take_node r i a t ⦃ o r' t' =>
        Done r s (s.takeChosen z (i.val, v)) (calls + 1) (fun j => p j ∨ j ∈ [i.val]) 1#usize o r' t' ⦄) := by
  have en : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) r.plan.nodes i = ok (nodeAt s.plan i.val) := by
    rw [hO.plan, Build.idx _ _ lt, Build.nodeAt_lt lt]
  simp only [run.Run.take_node, en, bind_tc_ok]
  refine ⟨fun c => ?_, fun hA hc v hv => ?_⟩
  · cases e : (nodeAt s.plan i.val).op <;> first | rfl | exact (c ⟨_, e⟩).elim
  · obtain ⟨-, n, e⟩ : _ ∧ ∃ run, (nodeAt s.plan i.val).op = .Chosen run := by
      simpa [chosenAt] using List.mem_of_getElem? (List.getElem?_zip_eq_some.1 hv).1
    obtain ⟨-, -, -, good⟩ := hO.ready.plan.1.nodes _ lt
    rw [e] at good ⊢
    generalize e' : (nodeAt s.plan i.val).ring = ρ at good
    cases ρ <;> first | exact absurd rfl good.2.1 | exact take_sums_spec _ hO hA i a hc v hv e'
theorem take_chosen_spec (hO : On r s) (hA : At s r t z calls p) (hc : calls < 2 ^ 49) : run.Run.take_chosen r t ⦃ o r' t' =>
    Done r s (((chosenAt s.plan).zip (s.drafts.getD s.plan.pools.val.length [])).foldlM s.takeChosen z) (calls + s.plan.nodes.val.length)
      (fun j => p j ∨ j ∈ chosenAt s.plan) () o r' t' ⦄ := by
  have := Build.nodes_le s.plan; have := hO.ready.plan.1.mass; have := Build.umax
  have len := (hO.ready.drafts hO.live).2.2.length_eq
  generalize el : (chosenAt s.plan).zip (s.drafts.getD s.plan.pools.val.length []) = l
  have ll : l.length = (chosenAt s.plan).length := by rw [← el, List.length_zip, ← len, min_self]
  have le : (chosenAt s.plan).length ≤ s.plan.nodes.val.length := (List.length_filter_le ..).trans (by simp)
  unfold run.Run.take_chosen run.Run.take_chosen_loop
  refine exit_loop _ (fun i (y : run.Run × Text × Usize) =>
    y.2.2.val = ((List.range i).filter fun i => ∃ run, (nodeAt s.plan i).op = .Chosen run).length ∧
      ∃ z', Sofar r s s.takeChosen l (fun x => [x.1]) z calls p y.2.2.val y.1 y.2.1 z') _ _ _ ⟨rfl, z, .zero hA⟩ ?_ ?_
  · rintro i it it' ⟨r', t', a⟩ hi e ⟨ha, z', h⟩
    have hi : i.val < s.plan.nodes.val.length := by simpa [hO.plan] using hi
    dsimp only at ha h
    simp only [run.Run.take_chosen_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.range_succ, List.filter_append, List.length_append, ← ha]
    by_cases c : ∃ run, (nodeAt s.plan i.val).op = .Chosen run
    · have e1 : (chosenAt s.plan)[a.val]? = some i.val := ha ▸ filter_at hi (by simpa using c)
      have lt : a.val < l.length := ll ▸ (List.getElem?_eq_some_iff.1 e1).1
      have e2 : l[a.val] = (i.val, l[a.val].2) := by
        subst el
        rw [List.getElem_zip, (List.getElem?_eq_some_iff.1 e1).2]
      step with (take_node_spec (hO.same h.1) i a hi).2 h.2.2 (by omega) l[a.val].2 (by rw [el, ← e2]; simp) as ⟨o, r'', t'', hd⟩
      obtain ⟨rfl, k⟩ | ⟨x, rfl, k⟩ := h.next lt (by rw [e2]; exact hd)
      · simp only [branchOk, bind_tc_ok]
        step as ⟨a', ha'⟩
        exact .inl ⟨_, rfl, by simpa [c] using ha', by simpa [ha'] using k⟩
      · simp only [branchErr, fromErr, bind_tc_ok]
        exact (spec_ok _).2 (.inr ⟨_, rfl, k _ _⟩)
    · rw [(take_node_spec (z := z) (calls := 0) (p := p) (hO.same h.1) i a hi).1 c]
      simp only [branchOk, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a', ha'⟩
      exact .inl ⟨_, rfl, by simpa [c] using ha', z', by simpa [ha'] using h⟩
  · rintro it it' ⟨r', t', a⟩ e ⟨ha, z', h⟩
    simp only [run.Run.take_chosen_loop.body, e, bind_tc_ok]
    rw [show a.val = l.length by simpa [hO.plan, ll, chosenAt] using ha] at h
    refine (spec_ok _).2 ⟨_, rfl, h.done.mono (by omega) fun j _ c => c.imp_right fun d => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem d
    exact ⟨l[n], List.getElem_mem _, by subst el; simp⟩

end Refine.LargeEngine.Reply
