import Refine.LargeEngine.Proof.Run.Take.Pools
/-! The slices of a round of places, class by class. -/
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

/-- What a place makes. -/
structure OutOk (P : Plan) (st : Step) : Prop where
  lt : st.out.val < P.nodes.val.length
  use : CodeOk P.terms.slots.val (.Source (nodeAt P st.out.val).ring (nodeAt P st.out.val).shape)
  plain : kindNumber st ≠ 2 → (nodeAt P st.out.val).ring = st.ring ∧ (nodeAt P st.out.val).shape = .Lanes ∧ countAt P st.out = st.count.val
  words : ∀ w, (st.kind = .Gate w ∨ ∃ t, st.kind = .Values t w) →
    ∃ code, Lies P w code (countAt P st.out) ∧ ringOf code = (nodeAt P st.out.val).ring
  iota : ∀ m a f x z w, st.kind = .Lift m a f x z w → w.val < P.nodes.val.length ∧ (nodeAt P w.val).ring = st.ring ∧ countAt P w = st.count.val
theorem out_ok {P : Plan} (hP : Formed P) {i : ℕ} (hi : i < P.steps.val.length) : OutOk P (stepAt P i) := by
  obtain ⟨-, -, -, h0, h⟩ := hP.steps i hi
  have lanes : CodeOk P.terms.slots.val (.Source (stepAt P i).ring .Lanes) := .inl (by simp [Admits, h0])
  cases e : (stepAt P i).kind <;> rw [e] at h
  · obtain ⟨-, -, ⟨a, b, c, d⟩, -, h, -⟩ := h
    refine ⟨a, by rwa [b, d], fun _ => ⟨b, d, c⟩, fun w k => ?_, by simp [e]⟩
    obtain rfl : _ = w := by simpa [e] using k
    exact ⟨_, c ▸ h, by rw [b]; split <;> rfl⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, ⟨a, b, c, d⟩, -, h, -⟩ := h
    refine ⟨a, by rwa [b, d], fun _ => ⟨b, d, c⟩, by simp [e], fun m a f x z w k => ?_⟩
    rw [e] at k; cases k
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · obtain ⟨-, ⟨a, b, c, d⟩, -, ⟨h, -⟩, -⟩ := h
    refine ⟨a, ?_, fun k => (k (by simp [kindNumber, e])).elim, fun w k => ?_, by simp [e]⟩
    · rw [b, d, ← h.2.1]; exact (hP.pools.2 _ h.1).1
    · obtain rfl : _ = w := by simpa [e] using k
      exact ⟨.Source _ _, c ▸ h, b.symm⟩
def draftNext (s : Party) (y : Grid × ℕ) (st : Step) : Grid × ℕ := let n := countAt s.plan st.out
  (match st.kind with | .Gate w | .Values _ w => y.1.addAt y.2 (wordsIn s.drafts w 0 n) | _ => y.1, y.2 + n)
def iotaOf (st : Step) : Option ℕ := match st.kind with | .Lift _ _ _ _ _ iota => some iota.val | _ => none
def firstOut (P : Plan) (c : Class) : Node := nodeAt P (stepAt P (c.steps.headD 0)).out.val
def newNodes (P : Plan) (c : Class) : List ℕ := (c.steps.map (stepAt P)).map (·.out.val) ++ (c.steps.map (stepAt P)).filterMap iotaOf
theorem takeClass_eq (s : Party) (z : Taking) (c : Class × ℕ) : s.takeClass z c =
    s.sliced (firstOut s.plan c.1).ring (.Aimed (firstOut s.plan c.1).shape) (s.round + c.2) ((c.1.steps.map (stepAt s.plan)).foldl (draftNext s)
      (.zero (coords (firstOut s.plan c.1).ring) (newLanes s.plan c.1), 0)).1 (newNodes s.plan c.1) z := rfl
section
variable {P : Plan} {round : ℕ} {c : Class} (hP : Formed P) (h : ClassOk P round c)
include hP h
theorem class_out {i : ℕ} (hi : i ∈ c.steps) :
    (nodeAt P (stepAt P i).out.val).ring = (firstOut P c).ring ∧ (nodeAt P (stepAt P i).out.val).shape = (firstOut P c).shape := by
  by_cases e : c.kind = 2
  · obtain ⟨j, e⟩ := h.single e
    obtain rfl : i = j := by simpa [e] using hi
    simp [firstOut, e]
  · obtain ⟨a, -, b, d⟩ := h.steps _ hi
    obtain ⟨a', -, b', d'⟩ := h.steps _ h.head
    have k := (out_ok hP a).plain (d ▸ e)
    have k' := (out_ok hP a').plain (d' ▸ e)
    exact ⟨by rw [firstOut, k.1, k'.1, b, b'], by rw [firstOut, k.2.1, k'.2.1]⟩
theorem class_nodes {j : ℕ} (hj : j ∈ newNodes P c) : j < P.nodes.val.length ∧ (nodeAt P j).ring = (firstOut P c).ring := by
  simp only [newNodes, List.mem_append, List.mem_map, List.mem_filterMap, exists_exists_and_eq_and] at hj
  obtain ⟨i, hi, rfl⟩ | ⟨i, hi, e⟩ := hj
  · exact ⟨(out_ok hP (h.steps i hi).1).lt, (class_out hP h hi).1⟩
  · have k := out_ok hP (h.steps i hi).1
    unfold iotaOf at e
    split at e <;> cases e
    rename_i e
    exact ⟨(k.iota _ _ _ _ _ _ e).1, by rw [(k.iota _ _ _ _ _ _ e).2.1, ← (k.plain (by simp [kindNumber, e])).1, (class_out hP h hi).1]⟩
theorem class_sums : ((newNodes P c).map fun i => (nodeAt P i).count.val).sum ≤ newLanes P c ∧ newLanes P c ≤ mass P + 1 ∧ c.kind < 3 := by
  have key : ∀ l : List ℕ, (∀ i ∈ l, i ∈ c.steps) → (((l.map (stepAt P)).filterMap iotaOf).map fun i => (nodeAt P i).count.val).sum =
      if c.kind = 1 then (l.map fun i => (stepAt P i).count.val).sum else 0 := fun l hl => by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨a, -, -, d⟩ := h.steps i (hl i (by simp))
      have := ih fun j hj => hl j (by simp [hj])
      have k := (out_ok hP a).iota
      cases e : (stepAt P i).kind <;> simp only [kindNumber, e] at d <;>
        simp only [List.map_cons, List.filterMap_cons, iotaOf, e, List.sum_cons, ← d] at this ⊢
      · simpa using this
      · simp only [if_true] at this ⊢
        rw [this]; exact congrArg (· + _) (k _ _ _ _ _ _ e).2.2
      · simpa using this
  have kind : c.kind < 3 := by rw [← (h.steps _ h.head).2.2.2, kindNumber]; split <;> omega
  have := h.mass; have := Build.count_le P (stepAt P (c.steps.headD 0)).out.val
  rw [newNodes, List.map_append, List.sum_append, key _ fun _ h => h, ← h.lanes, List.map_map, List.map_map, newLanes]
  by_cases e : c.kind = 2
  · obtain ⟨j, e'⟩ := h.single e
    simpa [e, e', countAt] using Build.count_le ..
  · have : (c.steps.map (((fun i => (nodeAt P i).count.val) ∘ fun s : Step => s.out.val) ∘ stepAt P)).sum = c.lanes := by
      rw [h.lanes]; exact congrArg _ (List.map_congr_left fun i hi => ((out_ok hP (h.steps i hi).1).plain ((h.steps i hi).2.2.2 ▸ e)).2.2)
    rw [this]
    split_ifs <;> omega
end

variable {r : run.Run} {s : Party} {t : Text} {z : Taking} {calls round : ℕ} {p : ℕ → Prop}
section
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ]
theorem drafts_of_spec (hO : On r s) (c : places.Class) (h : ClassOk s.plan round (classOf c)) (x : Planes Self (UScalar ty)) (g : Grid)
    (hx : Holds ρ x g) (hg : g.planes = coords ρ ∧ g.count = newLanes s.plan (classOf c)) (hρ : (firstOut s.plan (classOf c)).ring = ρ) :
    run.Run.drafts_of H r c x ⦃ (nodes, shape) x' => let y := (((classOf c).steps.map (stepAt s.plan)).foldl (draftNext s) (g, 0)).1
      nats nodes.val = newNodes s.plan (classOf c) ∧ shape = (firstOut s.plan (classOf c)).shape ∧ Holds ρ x' y ∧
        y.planes = g.planes ∧ y.count = g.count ⦄ := by
  have := Calls.words64 H.BaseInst
  have hP := hO.ready.plan.1
  have := Build.umax; have := hP.mass; have := Build.steps_le s.plan
  obtain ⟨room, cap, -⟩ := class_sums hP h
  have few : c.steps.val.length ≤ s.plan.steps.val.length := by
    simpa [classOf] using (List.subperm_of_subset h.nodup fun i hi => List.mem_range.2 (h.steps i hi).1).length_le
  replace room : (((classOf c).steps.map (stepAt s.plan)).map fun st => countAt s.plan st.out).sum ≤ g.count := by
    rw [newNodes, List.map_append, List.sum_append, ← hg.2, List.map_map (l := List.map _ _)] at room
    exact (Nat.le_add_right ..).trans room
  unfold newNodes
  generalize el : (classOf c).steps.map (stepAt s.plan) = l at room ⊢
  have ll : l.length = c.steps.val.length := by simp [← el, classOf]
  unfold run.Run.drafts_of
  apply spec_bind (Pₘ := fun (y : Planes Self (UScalar ty) × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Shape) =>
    let u := (l.foldl (draftNext s) (g, 0)).1
    Holds ρ y.1 u ∧ nats y.2.1.val = l.map (·.out.val) ∧ nats y.2.2.1.val = l.filterMap iotaOf ∧
      y.2.2.2 = (firstOut s.plan (classOf c)).shape ∧ u.planes = g.planes ∧ u.count = g.count)
  · unfold run.Run.drafts_of_loop
    refine index_loop _ (fun i (y : Planes Self (UScalar ty) × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Shape × Usize) =>
      let u := (l.take i).foldl (draftNext s) (g, 0)
      Holds ρ y.1 u.1 ∧ nats y.2.1.val = (l.take i).map (·.out.val) ∧ nats y.2.2.1.val = (l.take i).filterMap iotaOf ∧
        (i ≠ 0 → y.2.2.2.1 = (firstOut s.plan (classOf c)).shape) ∧ u.1.planes = g.planes ∧ u.1.count = g.count ∧ y.2.2.2.2.val = u.2 ∧
        u.2 = ((l.take i).map fun st => countAt s.plan st.out).sum) _ _ _ _ (by simp) ⟨hx, rfl, rfl, nofun, rfl, rfl, rfl, rfl⟩ ?_ ?_
    · rintro i it it' ⟨x, nodes, more, shape, a⟩ hi e ⟨h1, h2, h3, -, h4, h5, h6, h7⟩
      have hi : i.val < c.steps.val.length := by simpa using hi
      have hi' : i.val < l.length := ll ▸ hi
      have mem : c.steps.val[i.val].val ∈ (classOf c).steps := List.mem_map_of_mem (List.getElem_mem hi)
      have es : l[i.val] = stepAt s.plan c.steps.val[i.val].val := by subst el; simp [classOf, nats]
      have lt := (h.steps _ mem).1
      have k := out_ok hP lt
      obtain ⟨k1, k2⟩ := class_out hP h mem
      have part := (((List.take_sublist (i.val + 1) l).map fun st => countAt s.plan st.out).sum_le_sum fun _ _ => Nat.zero_le _).trans room
      have n1 : nodes.val.length ≤ l.length := by simpa using (congrArg List.length h2).le.trans (by simp)
      have n2 : more.val.length ≤ l.length := by
        simpa using (congrArg List.length h3).le.trans ((List.length_filterMap_le ..).trans (List.length_take_le' ..))
      simp only [List.take_succ_eq_append_getElem hi', List.foldl_append, List.map_append, List.filterMap_append, List.sum_append,
        List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, es] at part ⊢
      generalize List.foldl (draftNext s) (g, 0) _ = u at *
      dsimp only at h1 h2 h3 h6
      simp only [run.Run.drafts_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, hO.plan]
      rw [Build.idx _ _ hi, bind_tc_ok, Build.idx _ _ lt, bind_tc_ok, ← Build.stepAt_lt lt, Build.idx _ _ k.lt, bind_tc_ok, ← Build.nodeAt_lt k.lt]
      generalize stepAt s.plan c.steps.val[i.val].val = st at *
      step as ⟨nodes', hn⟩
      apply spec_bind (Pₘ := fun (y : Planes Self (UScalar ty) × alloc.vec.Vec Usize × Node) => Holds ρ y.1 (draftNext s u st).1 ∧
        nats y.2.1.val = nats more.val ++ [st].filterMap iotaOf ∧ y.2.2 = nodeAt s.plan st.out.val ∧
        (draftNext s u st).1.planes = u.1.planes ∧ (draftNext s u st).1.count = u.1.count)
      · have add : ∀ w, (st.kind = .Gate w ∨ ∃ t, st.kind = .Values t w) → (do
            let p ← run.Run.draft H r w 0#usize (nodeAt s.plan st.out.val).count
            base.Planes.add_at H.BaseInst x a p) ⦃ y => Holds ρ y (u.1.addAt u.2 (wordsIn s.drafts w 0 (countAt s.plan st.out))) ⦄ := fun w hw => by
          obtain ⟨code, c1, c2⟩ := k.words w hw
          obtain ⟨m, em⟩ := parts_head code
          have hs := hO.ready.part hO.live c1 (part := 0) (ρ := ρ) (by simp [em, c2, k1, hρ])
          step with draft_spec H r s.drafts w 0#usize _ _ _ hO.drafts hs c1.2.2 as ⟨y, hy⟩
          rw [← h6]
          exact Calls.Planes.add_at_spec H.BaseInst x _ h1 y _ hy a (by rw [h4, hg.1]; exact (hs.wordsIn_planes _).ge)
            (by rw [wordsIn_count, h5]; unfold countAt at part h7; omega)
        cases ek : st.kind <;> simp only [draftNext, iotaOf, ek, List.filterMap_cons, List.filterMap_nil, List.append_nil]
        · rw [← bind_assoc]
          exact spec_bind (add _ (.inl ek)) fun y hy => (spec_ok _).2 ⟨hy, rfl, rfl, rfl, rfl⟩
        · step as ⟨more', hm⟩
          exact ⟨h1, by simp [hm, nats]⟩
        · rw [← bind_assoc]
          exact spec_bind (add _ (.inr ⟨_, ek⟩)) fun y hy => (spec_ok _).2 ⟨hy, rfl, rfl, rfl, rfl⟩
      rintro ⟨x', more', n⟩ ⟨a1, a2, rfl, a3, a4⟩
      simp only [uncurry_apply_pair]
      unfold countAt at part h7
      step as ⟨a', ha⟩
      exact ⟨_, rfl, a1, by simp [hn, ← h2, nats], by rw [← h3]; exact a2, fun _ => k2, a3.trans h4, a4.trans h5,
        by simp [draftNext, countAt]; omega, by simp [draftNext, countAt, h7]⟩
    · rintro it it' ⟨x, nodes, more, shape, a⟩ e ⟨h1, h2, h3, h4, h5, h6, -⟩
      simp only [run.Run.drafts_of_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by simp [ll])] at h1 h2 h3 h5 h6
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4 (by simpa [classOf, nats] using h.some), h5, h6⟩
  rintro ⟨x, nodes, more, shape⟩ ⟨h1, h2, h3, h4, h5, h6⟩
  have n1 : nodes.val.length ≤ l.length := by simpa using (congrArg List.length h2).le
  have n2 : more.val.length ≤ l.length := by simpa using (congrArg List.length h3).le.trans (List.length_filterMap_le ..)
  simp only [uncurry_apply_pair]
  step with extend_spec' core.clone.CloneUsize (fun _ => rfl) nodes (alloc.vec.Vec.deref more) (by simp; omega) as ⟨v, hv⟩
  exact ⟨by rw [hv, nats_append, deref_val, h2, h3], h4, h1, h5, h6⟩
theorem take_class_spec (hO : On r s) (hA : At s r t z calls p) (c : places.Class) (h : ClassOk s.plan round (classOf c)) (shift : Usize) (k : ℕ)
    (hk : shift.val = s.round + k) (hs : shift.val < 2 ^ 62) (hc : calls < 2 ^ 50) (hρ : (firstOut s.plan (classOf c)).ring = ρ) :
    run.Run.take_class H r c shift t ⦃ o r' t' =>
      Done r s (s.takeClass z (classOf c, k)) (calls + 1) (fun j => p j ∨ j ∈ newNodes s.plan (classOf c)) () o r' t' ⦄ := by
  have := Calls.words64 H.BaseInst
  have hP := hO.ready.plan.1
  have := Build.umax; have := hP.mass; have := h.mass; have := ring_sizes ρ
  obtain ⟨room, cap, kind⟩ := class_sums hP h
  have e0 : c.steps.val[(0#usize : Usize).val]? = some (word ((classOf c).steps.headD 0)) := by
    have := h.some
    cases e : c.steps.val <;> simp_all [classOf, nats]
  have lt := (h.steps _ h.head).1
  have := Build.steps_le s.plan
  have ev : (word ((classOf c).steps.headD 0)).val = (classOf c).steps.headD 0 := Build.word_val (by omega)
  have k0 := out_ok hP lt
  unfold run.Run.take_class
  rw [Build.idx' e0, bind_tc_ok, hO.plan, Build.idx _ _ (ev.symm ▸ lt), bind_tc_ok, ← Build.stepAt_lt (ev.symm ▸ lt), ev, takeClass_eq, hρ, ← hk]
  have : c.lanes.val = (classOf c).lanes := rfl
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  · exact k0.lt
  step as ⟨lanes, hl⟩
  · exact kind
  have el : lanes.val = newLanes s.plan (classOf c) := by
    rw [← Build.nodeAt_lt k0.lt] at hn
    have : c.kind.val = 0 ∨ c.kind.val = 1 ∨ c.kind.val = 2 := by have : c.kind.val < 3 := kind; omega
    rcases this with e | e | e <;> simp [hl, e, newLanes, classOf, hi, hn, countAt]
  step with Calls.Base.RING_spec H.BaseInst as ⟨σ, hσ⟩
  step with Calls.Ring.planes_spec as ⟨w, hw⟩
  rw [hσ] at hw
  step with Calls.Planes.new_spec H.BaseInst w lanes (by omega) (by omega) as ⟨x, hx⟩
  rw [hw, el] at hx
  refine spec_bind (drafts_of_spec H hO c h x _ hx ⟨rfl, rfl⟩ hρ) ?_
  rintro ⟨⟨nodes, shape⟩, x'⟩ ⟨h1, rfl, h2, h3, h4⟩
  have h1 : nats (alloc.vec.Vec.deref nodes).val = newNodes s.plan (classOf c) := by simpa using h1
  rw [← h1, ← hO.plan]
  exact slices_spec H hO hA _ shift x' _ _ (hO.plan ▸ h2) (hO.plan ▸ h3) (by rw [hO.plan, ← hρ]; exact k0.use) nofun hs hc
    (fun j hj => hρ ▸ class_nodes hP h (h1 ▸ hj)) (by rw [h1, hO.plan, h4]; exact room)
end

end Refine.LargeEngine.Reply
