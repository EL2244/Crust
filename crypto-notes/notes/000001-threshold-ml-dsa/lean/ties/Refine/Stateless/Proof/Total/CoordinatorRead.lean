import Refine.Stateless.Proof.LinkReply
import Refine.Stateless.Proof.StartPlan
/-! # The coordinator's reads of its jars -/
namespace Refine.Stateless.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open coordinator

theorem wide (h : Words64) : 2 ^ 62 ≤ Usize.max := by
  have := Usize.bounds_eq
  unfold Words64 at h
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits, h]
  norm_num
theorem bytes_vec (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) fun _ _ => rfl)
  unfold alloc.slice.Slice.to_vec
  rw [e]
  simp
theorem arr_get {T : Type} {n : Usize} (a : Std.Array T n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize a i ⦃ x => x ∈ a.val ∧ a.val[i.val]? = some x ⦄ := by
  step as ⟨x, ex⟩
  exact ⟨ex ▸ List.getElem_mem _, by rw [ex, List.getElem?_eq_getElem]⟩
theorem vec_get {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i ⦃ x => x ∈ v.val ⦄ := by
  step as ⟨x, ex⟩
  exact ex ▸ List.getElem_mem _
theorem vec_add {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 30) :
    alloc.vec.Vec.push v x ⦃ w => w.val = v.val ++ [x] ⦄ := by
  step as ⟨w, e⟩
  exact e
theorem vec_add' (W : Words64) {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 61) :
    alloc.vec.Vec.push v x ⦃ w => w.val = v.val ++ [x] ⦄ := by
  have := wide W
  step as ⟨w, e⟩
  exact e
theorem sizes_eq {n : Usize} (a b : Std.Array Usize n) :
    ∃ r, core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b = ok r := by
  obtain ⟨r, e, -⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a.to_slice
    b.to_slice fun x y => by simp)
  exact ⟨r, by rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]⟩
theorem sizes_ne {n : Usize} (a b : Std.Array Usize n) :
    ∃ r, core.array.equality.PartialEqArray.ne core.cmp.PartialEqUsize a b = ok r := by
  obtain ⟨r, e⟩ := sizes_eq a b
  exact ⟨!r, by simp [core.array.equality.PartialEqArray.ne, e]⟩
theorem min32 (x y : U32) : core.cmp.Ord.min.trait_default core.cmp.OrdU32 x y ⦃ r => r.val = min x.val y.val ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body]
  simp only [liftFun2, bind_tc_ok]
  by_cases h : y.val < x.val <;> simp [h, core.cmp.impls.PartialOrdU32.lt] <;> omega
theorem limit : params.LIMIT.val = 1024 := by unfold params.LIMIT; rfl
theorem parties : params.PARTIES.val = 4 := by unfold params.PARTIES; rfl

/-- A fact that a reader can give. -/
def Formed (f : link.Fact) : Prop := ∃ y, IsTold f y
theorem formed_low (ν a : U32) : Formed (.Low ν a) := ⟨.low ν.val a.val, rfl, rfl⟩
theorem formed_high (ν : U32) : Formed (.High ν) := ⟨.high ν.val, rfl⟩
/-- The order has triples of parties below 4, and the jars hold formed facts. -/
structure Shape (order : alloc.vec.Vec (Std.Array Usize 3#usize)) (jars : alloc.vec.Vec Holding) : Prop where
  order : order.val ≠ [] ∧ ∀ r ∈ order.val, ∀ x ∈ r.val, x.val < 4
  jars : ∀ h ∈ jars.val, Formed h.fact

theorem roles_ret (c : Coordinator) (h : Shape c.order c.jars) : Coordinator.roles c ⦃ r => ∀ x ∈ r.val, x.val < 4 ⦄ := by
  have := List.length_pos_iff.2 h.order.1
  unfold Coordinator.roles
  step as ⟨i, ei⟩
  refine spec_mono (vec_get _ _ ?_) fun r hr => h.order.2 r hr
  rw [ei]; exact Nat.mod_lt _ (by simpa using this)
theorem proof_in_ret (x : Holding) (p : Usize) (hp : p.val < 4) (o : Std.Array Usize 2#usize) (h : ∀ y ∈ o.val, y.val < 4) :
    proof_in x p o ⦃ _ => True ⦄ := by
  unfold proof_in
  step with arr_get as ⟨i, hi, _⟩
  have := h i hi
  step
  step
  step with arr_get as ⟨j, hj, _⟩
  have := h j hj
  step
  step
  step
  repeat' split
  all_goals simp
theorem others_of_ret (roles : Std.Array Usize 3#usize) (hr : ∀ x ∈ roles.val, x.val < 4) (m : Usize) (hm : m.val < 3) :
    others_of roles m ⦃ o => ∀ y ∈ o.val, y.val < 4 ⦄ := by
  unfold others_of others_of_loop
  refine index_loop _ (fun j (s : Std.Array Usize 2#usize × Usize) => (∀ y ∈ s.1.val, y.val < 4) ∧
    (m.val < j → s.2.val + 1 = j) ∧ (j ≤ m.val → s.2.val = j)) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, k⟩ hi en ⟨ha, hk⟩
    have hi : i.val < 3 := by simpa using hi
    simp only [others_of_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    dsimp only at hk ha
    by_cases ne : (i != m) = true
    · rw [if_pos ne]
      have ne : i.val ≠ m.val := fun e => by rw [UScalar.eq_of_val_eq e] at ne; simp at ne
      step with arr_get as ⟨x, hx, _⟩
      have hk2 : k.val < 2 := by omega
      step as ⟨a', ea⟩
      step as ⟨k', ek⟩
      refine ⟨_, rfl, fun y hy => ?_, by dsimp only; omega⟩
      rw [ea] at hy
      rcases List.mem_or_eq_of_mem_set (by simpa using hy) with u | rfl
      exacts [ha _ u, hr _ hx]
    · rw [if_neg ne]
      have e : i.val = m.val := by simpa using ne
      exact (spec_ok _).2 ⟨_, rfl, ha, by dsimp only; omega⟩
  · rintro it it' ⟨a, k⟩ en ⟨ha, -⟩
    simp only [others_of_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ha⟩
theorem proof_at_ret (c : Coordinator) (h : Shape c.order c.jars) (m : Usize) (hm : m.val < 3) (i : Usize)
    (hi : i.val < c.jars.val.length) : Coordinator.proof_at c m i ⦃ _ => True ⦄ := by
  unfold Coordinator.proof_at
  refine spec_bind (roles_ret c h) fun roles hr => ?_
  rw [alloc.vec.Vec.index_slice_index]
  refine spec_bind (vec_get _ i hi) fun x _ => ?_
  refine spec_bind (arr_get roles m hm) fun p ⟨hp, _⟩ => ?_
  exact spec_bind (others_of_ret roles hr m hm) fun o ho => proof_in_ret x p (hr p hp) o ho
theorem place_ret (c : Coordinator) (f : link.Fact) : Coordinator.place_in_jars c f ⦃ r => r.val ≤ c.jars.val.length ⦄ := by
  unfold Coordinator.place_in_jars Coordinator.place_in_jars_loop
  refine index_loop _ (fun _ (r : Usize) => r.val ≤ c.jars.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi en hr
    have hi : i.val < c.jars.val.length := by simpa using hi
    obtain ⟨x, get, -⟩ := spec_imp_exists (vec_get c.jars i hi)
    simp only [Coordinator.place_in_jars_loop.body, en, alloc.vec.Vec.index_slice_index, get, bind_tc_ok, Std.uncurry_apply_pair]
    step
    split_ifs
    all_goals exact (spec_ok _).2 ⟨_, rfl, by omega⟩
  · intro it it' r en hr
    simp only [Coordinator.place_in_jars_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem proof_of_ret (c : Coordinator) (h : Shape c.order c.jars) (m : Usize) (hm : m.val < 3) (f : link.Fact) :
    Coordinator.proof_of c m f ⦃ _ => True ⦄ := by
  unfold Coordinator.proof_of
  refine spec_bind (place_ret c f) fun i hi => ?_
  dsimp only
  split_ifs with e
  · simp
  · have : i.val ≠ c.jars.val.length := fun u => e (UScalar.eq_of_val_eq (by simpa using u))
    exact proof_at_ret c h m hm i (by omega)
theorem both_ret (c : Coordinator) (h : Shape c.order c.jars) (f : link.Fact) : Coordinator.both c f ⦃ _ => True ⦄ := by
  unfold Coordinator.both
  step with proof_of_ret c h as ⟨o⟩
  cases o
  · simp
  · simp only [Option.isSome_some, if_true]
    step with proof_of_ret c h
theorem given_ret (c : Coordinator) (h : Shape c.order c.jars) (m : Usize) (hm : m.val < 3) (f : link.Fact) :
    Coordinator.given c m f ⦃ o => ∀ g ∈ o, g.fact = f ⦄ := by
  unfold Coordinator.given
  step with proof_of_ret c h m hm as ⟨o⟩
  split
  · simp
  · step as ⟨g, e⟩
    simp [e]
/-- Formed facts, at most n of them. -/
def Gave (n : ℕ) (v : alloc.vec.Vec link.Given) : Prop := v.val.length ≤ n ∧ ∀ g ∈ v.val, Formed g.fact
theorem Gave.mono {n k v} (h : Gave n v) (e : n ≤ k) : Gave k v := ⟨h.1.trans e, h.2⟩
theorem Gave.push {n v} (h : Gave n v) (hn : n < 2 ^ 30) (g : link.Given) (hg : Formed g.fact) :
    alloc.vec.Vec.push v g ⦃ Gave (n + 1) ⦄ := by
  refine spec_mono (vec_add v g (h.1.trans_lt hn)) fun w e => ⟨by simp [e, h.1], fun x hx => ?_⟩
  rcases List.mem_append.1 (e ▸ hx) with u | u
  exacts [h.2 x u, List.mem_singleton.1 u ▸ hg]
theorem give_ret (c : Coordinator) (h : Shape c.order c.jars) (m : Usize) (hm : m.val < 3) (f : link.Fact) (hf : Formed f) {n v}
    (hv : Gave n v) (hn : n < 2 ^ 30) : Coordinator.give c m f v ⦃ Gave (n + 1) ⦄ := by
  unfold Coordinator.give
  step with given_ret c h m hm as ⟨o, ho⟩
  split
  · exact (spec_ok _).2 (hv.mono (by omega))
  · rename_i g
    exact hv.push hn g (ho g rfl ▸ hf)
theorem rounds_ret (f : link.Fact) (ν : U32) : rounds f ν ⦃ _ => True ⦄ := by unfold rounds; split <;> simp
theorem given_at_ret (c : Coordinator) (h : Shape c.order c.jars) (m : Usize) (hm : m.val < 3) (i : Usize)
    (hi : i.val < c.jars.val.length) : Coordinator.given_at c m i ⦃ o => ∀ g ∈ o, Formed g.fact ⦄ := by
  unfold Coordinator.given_at
  refine spec_bind (proof_at_ret c h m hm i hi) fun o _ => ?_
  cases o with
  | none => simp
  | some p =>
    simp only [alloc.vec.Vec.index_slice_index]
    refine spec_bind (vec_get _ i hi) fun x hx => spec_bind (fact_clone_spec _) fun g e => (spec_ok _).2 fun y ey => ?_
    obtain rfl := Option.some.inj ey
    exact e ▸ h.jars x hx
theorem rounding_ret (c : Coordinator) (h : Shape c.order c.jars) (m : Usize) (hm : m.val < 3) (ν : U32) :
    Coordinator.rounding c m ν ⦃ o => ∀ g ∈ o, Formed g.fact ⦄ := by
  unfold Coordinator.rounding Coordinator.rounding_loop
  refine index_loop _ (fun _ (o : Option link.Given) => ∀ g ∈ o, Formed g.fact) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi en hs
    have hi : i.val < c.jars.val.length := by simpa using hi
    obtain ⟨x, get, -⟩ := spec_imp_exists (vec_get c.jars i hi)
    simp only [Coordinator.rounding_loop.body, en, alloc.vec.Vec.index_slice_index, get, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · refine spec_bind (rounds_ret _ _) fun b _ => ?_
      split
      · exact spec_bind (given_at_ret c h m hm i hi) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
      · exact (spec_ok _).2 ⟨_, rfl, hs⟩
    · exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · intro it it' s en hs
    simp only [Coordinator.rounding_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem has_rounding_ret (c : Coordinator) (h : Shape c.order c.jars) (ν : U32) : Coordinator.has_rounding c ν ⦃ _ => True ⦄ := by
  unfold Coordinator.has_rounding
  step with rounding_ret c h as ⟨o⟩
  cases o
  · simp
  · simp only [Option.isSome_some, if_true]
    step with rounding_ret c h
theorem progress_ret (c : Coordinator) (h : Shape c.order c.jars) : Coordinator.progress c ⦃ _ => True ⦄ := by
  unfold Coordinator.progress Coordinator.progress_loop
  refine index_loop _ (fun j (n : Usize) => n.val ≤ j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi en hs
    have hi : i.val < c.jars.val.length := by simpa using hi
    have := c.jars.property
    simp only [Coordinator.progress_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (proof_at_ret c h 1#usize (by simp) i hi) fun o _ => ?_
    split
    · refine spec_bind (proof_at_ret c h 2#usize (by simp) i hi) fun o' _ => ?_
      split
      · step as ⟨n, en⟩
        exact ⟨_, rfl, by omega⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega⟩
  · intro it it' s en hs
    simp [Coordinator.progress_loop.body, en]

/-! ## The lists of a session -/

theorem first_listed_ret (s : link.Session) (ν : U32) : first_listed s ν ⦃ r => r.val ≤ 1024 ⦄ := by
  unfold first_listed first_listed_loop
  refine index_loop _ (fun _ (r : U32) => r.val ≤ 1024) _ _ _ _ (by simp) (by simp [limit]) ?_ ?_
  · intro i it it' r hi en hr
    have hi : i.val < s.items.val.length := by simpa using hi
    obtain ⟨⟨x, y⟩, get, -⟩ := spec_imp_exists (vec_get s.items i hi)
    simp only [first_listed_loop.body, en, alloc.vec.Vec.index_slice_index, get, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs
    all_goals exact (spec_ok _).2 ⟨_, rfl, by scalar_tac⟩
  · intro it it' r en hr
    simp only [first_listed_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem lists_ret (l : Slice U32) (ν : U32) : lists l ν ⦃ _ => True ⦄ := by
  unfold lists lists_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' r hi en _
    have hi : i.val < l.val.length := by simpa using hi
    simp only [lists_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step
    split <;> simp
  · intro it it' r en _
    simp [lists_loop.body, en]
theorem among_ret (l : Slice link.Fact) (f : link.Fact) : among l f ⦃ _ => True ⦄ := by
  unfold among among_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' r hi en _
    have hi : i.val < l.val.length := by simpa using hi
    simp only [among_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step
    step
    split <;> simp
  · intro it it' r en _
    simp [among_loop.body, en]
theorem decided_ret (l : Slice link.Fact) (f : link.Fact) : decided l f ⦃ _ => True ⦄ := by
  unfold decided
  split
  · unfold decided_loop
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · intro i it it' r hi en _
      have hi : i.val < l.val.length := by simpa using hi
      simp only [decided_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      step
      refine spec_bind (rounds_ret _ _) fun b _ => ?_
      split <;> simp
    · intro it it' r en _
      simp [decided_loop.body, en]
  all_goals exact among_ret _ _
theorem lists_item_ret (s : link.Session) (ν a : U32) : lists_item s ν a ⦃ _ => True ⦄ := by
  unfold lists_item lists_item_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' r hi en _
    have hi : i.val < s.items.val.length := by simpa using hi
    obtain ⟨⟨x, y⟩, get, -⟩ := spec_imp_exists (vec_get s.items i hi)
    simp only [lists_item_loop.body, en, alloc.vec.Vec.index_slice_index, get, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs <;> simp
  · intro it it' r en _
    simp [lists_item_loop.body, en]
theorem listed_fact_ret (s : link.Session) (f : link.Fact) : listed_fact s f ⦃ _ => True ⦄ := by
  have l (ν) : (do let v ← link.Session.nonces s; lists v.deref ν) ⦃ _ => True ⦄ :=
    spec_bind (nonces_total s) fun _ _ => lists_ret _ _
  unfold listed_fact
  refine spec_bind (kind_eq_spec _ _) fun x _ => ?_
  cases f <;> cases x <;> first | exact l _ | exact lists_item_ret _ _ _ | simp
theorem facts_of_nonce_ret (c : Coordinator) (h : Shape c.order c.jars) (m : Usize) (hm : m.val < 3) (s : link.Session) (ν : U32)
    {n v} (hv : Gave n v) (hn : n < 2 ^ 20) : Coordinator.facts_of_nonce c m s ν v ⦃ Gave (n + 1025) ⦄ := by
  unfold Coordinator.facts_of_nonce
  step with rounding_ret c h m hm as ⟨o, ho⟩
  refine spec_bind (Pₘ := Gave (n + 1)) ?_ fun w hw => ?_
  · split
    · exact (spec_ok _).2 (hv.mono (by omega))
    · rename_i g
      exact hv.push (by omega) g (ho g rfl)
  step with first_listed_ret as ⟨f, hf⟩
  unfold Coordinator.facts_of_nonce_loop
  refine span_loop steps32 _ (fun j u => Gave (n + 1 + j) u) _ _ _ _ hw ?_ ?_
  · intro i it it' u _ hi en hu
    simp only [Coordinator.facts_of_nonce_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (give_ret c h m hm _ (formed_low ν i) hu (by omega)) fun y hy => (spec_ok _).2 (.inl ⟨_, rfl, hy⟩)
  · intro it it' u en hu
    simp only [Coordinator.facts_of_nonce_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hu.mono (by simp; omega)⟩
theorem facts_for_ret (c : Coordinator) (h : Shape c.order c.jars) (m : Usize) (hm : m.val < 3) (s : link.Session)
    (hs : s.items.val.length ≤ 64) (hν : ∀ x ∈ s.items.val, x.1.val < 1024) : Coordinator.facts_for c m s ⦃ Gave (2 ^ 17) ⦄ := by
  unfold Coordinator.facts_for
  step with nonces_total as ⟨l, hl, _, ml⟩
  refine spec_bind (Pₘ := fun y => Gave (64 * 1025) y.1 ∧ y.2.val < 1024) ?_ fun ⟨w, g⟩ ⟨hw, hg⟩ => ?_
  · unfold Coordinator.facts_for_loop0
    refine index_loop _ (fun j (y : alloc.vec.Vec link.Given × U32) => Gave (j * 1025) y.1 ∧ y.2.val < 1024) _ _ _ _ (by simp)
      ⟨⟨by simp, by simp⟩, by simp⟩ ?_ ?_
    · rintro i it it' ⟨u, g⟩ hi en ⟨hu, -⟩
      have hi : i.val < l.val.length := by simpa using hi
      obtain ⟨x, get, hx⟩ := spec_imp_exists (vec_get l i hi)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ((ml x).1 hx)
      simp only [Coordinator.facts_for_loop0.body, en, alloc.vec.Vec.index_slice_index, get, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (facts_of_nonce_ret c h m hm s _ hu (by omega)) fun y hy =>
        (spec_ok _).2 ⟨_, rfl, hy.mono (by omega), hν z hz⟩
    · rintro it it' ⟨u, g⟩ en ⟨hu, hg⟩
      simp only [Coordinator.facts_for_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      have : (alloc.vec.Vec.len l).val ≤ 64 := by simpa using hl.trans hs
      exact (spec_ok _).2 ⟨_, rfl, hu.mono (Nat.mul_le_mul_right _ this), hg⟩
  unfold Coordinator.facts_for_loop1
  refine span_loop steps32 _ (fun j u => Gave (65600 + j) u) _ _ _ _ (hw.mono (by norm_num)) ?_ ?_
  · intro i it it' u _ hi en hu
    dsimp only at hg
    simp only [Coordinator.facts_for_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step with lists_ret
    split
    · exact (spec_ok _).2 (.inl ⟨_, rfl, hu.mono (by omega)⟩)
    · exact spec_bind (give_ret c h m hm _ (formed_high i) hu (by omega)) fun y hy => (spec_ok _).2 (.inl ⟨_, rfl, hy⟩)
  · intro it it' u en hu
    dsimp only at hg
    simp only [Coordinator.facts_for_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    have : max (0#u32).val g.val ≤ 1024 := by simp; omega
    exact (spec_ok _).2 ⟨_, rfl, hu.mono (by omega)⟩

end Refine.Stateless.Steer
