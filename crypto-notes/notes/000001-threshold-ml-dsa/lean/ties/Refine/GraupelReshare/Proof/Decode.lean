import Refine.GraupelReshare.Proof.Run
import Refine.Graupel.Proof.Rising
/-! # Tests of requests and committees -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace Decode
open RunProof
theorem rising_spec (l : Slice U8) (most : Usize) :
    graupel_reshare.rising l most ⦃ b => (b ↔ (nats l.val).Pairwise (· < ·) ∧ ∀ x ∈ nats l.val, 1 ≤ x ∧ x ≤ most.val) ⦄ := by
  have least : (1#usize).val = 1 := rfl
  have := usize_big
  unfold graupel_reshare.rising graupel_reshare.rising_loop
  refine index_loop _ (fun k (s : Bool × Usize) =>
    (s.1 ↔ ((nats l.val).take k).Pairwise (· < ·) ∧ ∀ x ∈ (nats l.val).take k, (1#usize).val ≤ x ∧ x ≤ most.val) ∧
    (s.1 → (1#usize).val ≤ s.2.val ∧ (∀ x ∈ (nats l.val).take k, x < s.2.val) ∧
      ∀ y, (1#usize).val ≤ y → (∀ x ∈ (nats l.val).take k, x < y) → s.2.val ≤ y)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨r, f⟩ hk hn ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk' : k.val < l.val.length := by scalar_tac
    have e : (nats l.val).take (k.val + 1) = (nats l.val).take k.val ++ [l.val[k.val].val] := by
      rw [List.take_add_one]; simp [nats, hk']
    have key : ∀ (r' : Bool) (f' : Usize), f'.val = l.val[k.val].val + 1 →
        (r' ↔ r ∧ f.val ≤ l.val[k.val].val ∧ l.val[k.val].val ≤ most.val) →
        (r' ↔ ((nats l.val).take (k.val + 1)).Pairwise (· < ·) ∧
          ∀ x ∈ (nats l.val).take (k.val + 1), (1#usize).val ≤ x ∧ x ≤ most.val) ∧
        (r' → (1#usize).val ≤ f'.val ∧ (∀ x ∈ (nats l.val).take (k.val + 1), x < f'.val) ∧
          ∀ y, (1#usize).val ≤ y → (∀ x ∈ (nats l.val).take (k.val + 1), x < y) → f'.val ≤ y) := by
      intro r' f' hf hr
      rw [e, hf, hr, List.pairwise_append]
      simp only [List.pairwise_singleton, List.mem_append, List.mem_singleton, forall_eq, true_and]
      refine ⟨⟨fun ⟨a, b, c⟩ => ?_, fun ⟨⟨a, b⟩, c⟩ => ?_⟩, fun ⟨a, b, c⟩ => ?_⟩
      · obtain ⟨u, v, w⟩ := h2 a
        obtain ⟨p, s⟩ := h1.1 a
        refine ⟨⟨p, fun x hx => lt_of_lt_of_le (v x hx) b⟩, ?_⟩
        rintro x (hx | rfl)
        exacts [s x hx, ⟨by omega, c⟩]
      · have hr := h1.2 ⟨a, fun x hx => c x (.inl hx)⟩
        exact ⟨hr, (h2 hr).2.2 _ (c _ (.inr rfl)).1 b, (c _ (.inr rfl)).2⟩
      · obtain ⟨u, v, w⟩ := h2 a
        refine ⟨by omega, ?_, fun y _ hy => hy _ (.inr rfl)⟩
        rintro x (hx | rfl)
        · have := v x hx; omega
        · omega
    simp only [graupel_reshare.rising_loop.body, hn, bind_tc_ok]
    cases r <;> simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok]
    · step*
    · simp only [bind_assoc_eq]
      step*
      split <;> simp only [bind_assoc_eq, bind_tc_ok] <;> step*
      all_goals exact ⟨_, rfl, key _ _ (by scalar_tac) (by simp; scalar_tac)⟩
  · rintro it it' ⟨r, f⟩ hn ⟨h1, -⟩
    simp only [graupel_reshare.rising_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, by simpa [List.take_of_length_le] using h1⟩

theorem listed_spec (key : Slice U8) (keys : Slice (alloc.vec.Vec U8)) (count : Usize) (h : count.val ≤ keys.length) :
    graupel_reshare.listed key keys count ⦃ b => (b ↔ ∃ j < count.val, keys.val[j]!.val = key.val) ⦄ := by
  unfold graupel_reshare.listed graupel_reshare.listed_loop
  refine index_loop _ (fun m (b : Bool) => b ↔ ∃ j < m, keys.val[j]!.val = key.val) _ _ _ _ (Nat.zero_le _) (by simp) ?_ ?_
  · intro m it it' b hm hit hb
    dsimp only
    rw [show graupel_reshare.listed_loop.body key keys it b = (if b then .ok (ControlFlow.cont (it', true)) else do
        let v ← Slice.index_usize keys m
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v ()
        let found1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s key
        .ok (ControlFlow.cont (it', found1))) from by simp only [graupel_reshare.listed_loop.body, hit, bind_tc_ok]; rfl]
    have hm' : m.val < keys.val.length := by scalar_tac
    cases b
    · simp only [Bool.false_eq_true, if_false]
      step as ⟨v, hv⟩
      rw [vec_full, bind_tc_ok, slice_eq, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [decide_eq_true_eq]
      have hb' : ¬ ∃ j < m.val, keys.val[j]!.val = key.val := by simpa using hb
      constructor
      · intro e; exact ⟨m.val, by omega, by rw [getElem!_pos keys.val m.val hm', ← hv]; exact e⟩
      · rintro ⟨j, hj, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact absurd ⟨j, hj, e⟩ hb'
        · rw [getElem!_pos keys.val m.val hm', ← hv] at e; exact e
    · simp only [if_true]
      exact ⟨_, rfl, ⟨fun _ => by obtain ⟨j, hj, e⟩ := hb.1 rfl; exact ⟨j, by omega, e⟩, fun _ => rfl⟩⟩
  · intro it it' b hit hb
    dsimp only
    rw [show graupel_reshare.listed_loop.body key keys it b = .ok (ControlFlow.done b) from by
      simp only [graupel_reshare.listed_loop.body, hit, bind_tc_ok]; rfl]
    exact ⟨_, rfl, hb⟩
theorem place_taken_spec (y : Slice (Str 129#usize)) (d : Str 64#usize) (p : U8) : graupel_reshare.place_taken y d p ⦃ b =>
    (b ↔ ∃ n ∈ y.val, (n.val.drop 64).take 64 = d.val ∧ n.val[128]? = some p) ⦄ := by
  let P (n : Str 129#usize) : Prop := (n.val.drop 64).take 64 = d.val ∧ n.val[128]? = some p
  unfold graupel_reshare.place_taken graupel_reshare.place_taken_loop
  refine index_loop _ (fun m (b : Bool) => b ↔ ∃ n ∈ y.val.take m, P n) _ _ _ _ (Nat.zero_le _) (by simp) ?_ ?_
  · intro m it it' b hm hit hb
    have hm' : m.val < y.val.length := by scalar_tac
    have more : (∃ n ∈ y.val.take (m.val + 1), P n) ↔ (∃ n ∈ y.val.take m.val, P n) ∨ P y.val[m.val] := by
      rw [List.take_succ_eq_append_getElem hm']
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    dsimp only
    rw [show graupel_reshare.place_taken_loop.body y d p it b = (if b then .ok (ControlFlow.cont (it', true)) else do
        let a ← Slice.index_usize y m
        let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) a
          { start := 64#usize, «end» := 128#usize }
        let s1 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) d ()
        let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
        if b then do
          let a1 ← Slice.index_usize y m
          let i ← Std.Array.index_usize a1 128#usize
          .ok (ControlFlow.cont (it', decide (i = p)))
        else .ok (ControlFlow.cont (it', false))) from by simp only [graupel_reshare.place_taken_loop.body, hit, bind_tc_ok]; rfl]
    cases b
    · have hb' : ¬ ∃ n ∈ y.val.take m.val, P n := by simpa using hb
      simp only [Bool.false_eq_true, if_false]
      step as ⟨a, ha⟩
      step as ⟨s, hs, ls⟩
      have es : s.val = (a.val.drop 64).take 64 := by rw [hs]; simp [List.slice]
      rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) d () =
        .ok d.to_slice from rfl, bind_tc_ok, slice_eq, bind_tc_ok, to_slice_val]
      split
      · rename_i e
        step as ⟨a', ha'⟩
        step as ⟨i, hi⟩
        refine ⟨_, rfl, ?_⟩
        rw [more, ← ha, decide_eq_true_eq]
        have ei : a.val[128]? = some i := by rw [hi, ha]; simp only [ha']; exact List.getElem?_eq_getElem _
        simp only [hb', false_or, P, ← es, ei, of_decide_eq_true e, true_and, Option.some.injEq]
      · rename_i e
        refine spec_ok_of ⟨_, rfl, ?_⟩
        rw [more, ← ha]
        simp only [hb', false_or, P, ← es, Bool.false_eq_true, false_iff]
        exact fun c => e (decide_eq_true c.1)
    · simp only [if_true]
      exact spec_ok_of ⟨_, rfl, iff_of_true rfl (more.2 (.inl (hb.1 rfl)))⟩
  · intro it it' b hit hb
    dsimp only
    rw [show graupel_reshare.place_taken_loop.body y d p it b = .ok (ControlFlow.done b) from by
      simp only [graupel_reshare.place_taken_loop.body, hit, bind_tc_ok]; rfl]
    exact spec_ok_of ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hb⟩
theorem nodup_iff {α : Type} [Inhabited α] (l : List α) : l.Nodup ↔ ∀ k < l.length, ∀ j < k, l[j]! ≠ l[k]! := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  constructor
  · intro h k hk j hj; rw [getElem!_pos l j (by omega), getElem!_pos l k hk]; exact h j k (by omega) hk hj
  · intro h i j hi hj hij; have := h j hj i hij; rwa [getElem!_pos l i hi, getElem!_pos l j hj] at this
theorem keys_apart_spec (old new : graupel_reshare.Committee) (ho : old.keys.length ≤ 2 ^ 10) (hn : new.keys.length ≤ 2 ^ 10) :
    graupel_reshare.keys_apart old new ⦃ b => (b ↔ (old.keys.val.map (·.val) ++ new.keys.val.map (·.val)).Nodup) ⦄ := by
  have := usize_big
  set A := old.keys.val.map (·.val)
  set B := new.keys.val.map (·.val)
  have hA : ∀ j < old.keys.val.length, A[j]! = old.keys.val[j]!.val := fun j hj => by
    simp only [A]; rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj, List.getElem_map]
  have hB : ∀ j < new.keys.val.length, B[j]! = new.keys.val[j]!.val := fun j hj => by
    simp only [B]; rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj, List.getElem_map]
  unfold graupel_reshare.keys_apart graupel_reshare.keys_apart_loop0 graupel_reshare.keys_apart_loop1
  step with all_loop (fun (p : Span × Bool) => graupel_reshare.keys_apart_loop0.body old.keys p.1 p.2) (fun k => ¬ ∃ j < k, old.keys.val[j]!.val = old.keys.val[k]!.val) 0#usize old.keys.len true (Nat.zero_le _)
      (fun k it it' x _ hk hit => by
        try dsimp only
        rw [show graupel_reshare.keys_apart_loop0.body old.keys it x = (if x then do
            let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) old.keys k
            let b ← graupel_reshare.listed v1.deref old.keys.deref k
            .ok (ControlFlow.cont (it', ¬ b)) else .ok (ControlFlow.cont (it', false))) from by
          simp only [graupel_reshare.keys_apart_loop0.body, hit, bind_tc_ok]; rfl]
        cases x
        · simp
        · simp only [if_true]
          step as ⟨v1, hv1⟩
          step with listed_spec v1.deref old.keys.deref k (by simp; scalar_tac) as ⟨b, hb⟩
          refine ⟨_, rfl, ?_⟩
          simp only [decide_eq_true_eq]
          rw [hb]
          have : v1 = old.keys.val[k.val]! := by rw [getElem!_pos _ _ (by scalar_tac)]; exact hv1
          simp [this, alloc.vec.Vec.deref])
      (fun it it' x hit => by
        try dsimp only
        rw [show graupel_reshare.keys_apart_loop0.body old.keys it x = .ok (ControlFlow.done x) from by
          simp only [graupel_reshare.keys_apart_loop0.body, hit, bind_tc_ok]; rfl]
        simp) as ⟨a0, ha0⟩
  step with all_loop (fun (p : Span × Bool) => graupel_reshare.keys_apart_loop1.body old.keys new.keys p.1 p.2)
      (fun k => (¬ ∃ j < k, new.keys.val[j]!.val = new.keys.val[k]!.val) ∧
        ¬ ∃ j < old.keys.val.length, old.keys.val[j]!.val = new.keys.val[k]!.val) 0#usize new.keys.len a0 (Nat.zero_le _)
      (fun k it it' x _ hk hit => by
        rw [show graupel_reshare.keys_apart_loop1.body old.keys new.keys it x = (if x then do
            let v2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) new.keys k
            let b ← graupel_reshare.listed v2.deref new.keys.deref k
            if b then .ok (ControlFlow.cont (it', false)) else do
              let v3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) new.keys k
              let b1 ← graupel_reshare.listed v3.deref old.keys.deref old.keys.len
              .ok (ControlFlow.cont (it', ¬ b1)) else .ok (ControlFlow.cont (it', false))) from by
          simp only [graupel_reshare.keys_apart_loop1.body, hit, bind_tc_ok]; rfl]
        have hk' : k.val < new.keys.val.length := by scalar_tac
        have hv : ∀ v : alloc.vec.Vec U8, v = new.keys.val[k.val] → v = new.keys.val[k.val]! := fun v h => by
          rw [getElem!_pos new.keys.val k.val hk']; exact h
        cases x
        · simp
        · simp only [if_true]
          step as ⟨v2, hv2⟩
          step with listed_spec v2.deref new.keys.deref k (by simp; scalar_tac) as ⟨b, hb⟩
          split
          · rename_i hb'
            refine ⟨_, rfl, ?_⟩
            simp only [Bool.false_eq_true, false_iff, true_and, not_and, not_not]
            intro h; exact absurd (hb.1 hb') (by simpa [hv v2 hv2, alloc.vec.Vec.deref] using h)
          · rename_i hb'
            step as ⟨v3, hv3⟩
            step with listed_spec v3.deref old.keys.deref old.keys.len (by simp) as ⟨b1, hb1⟩
            refine ⟨_, rfl, ?_⟩
            simp only [decide_eq_true_eq, true_and]
            rw [hb1]
            have e2 : ¬ ∃ j < k.val, new.keys.val[j]!.val = new.keys.val[k.val]!.val := fun h => hb' (hb.2 (by
              simpa [hv v2 hv2, alloc.vec.Vec.deref] using h))
            simp only [e2, not_false_eq_true, true_and]
            simp [hv v3 hv3, alloc.vec.Vec.deref])
      (fun it it' x hit => by
        rw [show graupel_reshare.keys_apart_loop1.body old.keys new.keys it x = .ok (ControlFlow.done x) from by
          simp only [graupel_reshare.keys_apart_loop1.body, hit, bind_tc_ok]; rfl]
        simp) as ⟨a1, ha1⟩
  rw [ha1, ha0]
  simp only [true_and, alloc.vec.Vec.len_val]
  rw [List.nodup_append, nodup_iff A, nodup_iff B]
  have lA : A.length = old.keys.val.length := by simp [A]
  have lB : B.length = new.keys.val.length := by simp [B]
  have e0 : old.keys.len.val = old.keys.val.length := by simp
  have e1 : new.keys.len.val = new.keys.val.length := by simp
  have e2 : old.keys.length = old.keys.val.length := rfl
  have e3 : new.keys.length = new.keys.val.length := rfl
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun k hk j hj => ?_, fun k hk j hj => ?_, fun a ha b hb e => ?_⟩
    · rw [hA j (by omega), hA k (by omega)]; exact fun e => h0 k (Nat.zero_le _) (by omega) ⟨j, hj, e⟩
    · rw [hB j (by omega), hB k (by omega)]; exact fun e => (h1 k (Nat.zero_le _) (by omega)).1 ⟨j, hj, e⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
      have := hA j (by omega); rw [getElem!_pos A j hj] at this
      have h' := hB k (by omega); rw [getElem!_pos B k hk] at h'
      rw [this, h'] at e
      exact (h1 k (Nat.zero_le _) (by omega)).2 ⟨j, by omega, e⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k _ hk ⟨j, hj, e⟩ => h0 k (by omega) j hj (by rw [hA j (by omega), hA k hk]; exact e),
      fun k _ hk => ⟨fun ⟨j, hj, e⟩ => h1 k (by omega) j hj (by rw [hB j (by omega), hB k hk]; exact e),
        fun ⟨j, hj, e⟩ => h2 _ (List.getElem_mem (show j < A.length by omega)) _ (List.getElem_mem (show k < B.length by omega)) ?_⟩⟩
    have := hA j hj; have h' := hB k hk
    rw [getElem!_pos A j (by omega)] at this; rw [getElem!_pos B k (by omega)] at h'
    rw [this, h']; exact e
theorem kem_key_val : graupel_reshare.KEM_KEY.val = 1568 := by unfold graupel_reshare.KEM_KEY; rfl
/-- The bytes of a key of the right length as an encapsulation key. -/
def capsuleOf (l : List U8) : Capsule := fun i => byte (l[i.val]!)
theorem are_capsuleOf {l : List U8} (h : l.length = 1568) : Are l (capsuleOf l) := by
  unfold Are capsuleOf
  refine List.ext_getElem (by rw [List.length_ofFn, bytes_length, h]) fun i h1 h2 => ?_
  simp only [bytes, List.getElem_map, List.getElem_ofFn]
  rw [getElem!_pos l i (by simpa [bytes] using h1)]
theorem are_unique {l : List U8} {x y : Capsule} (hx : Are l x) (hy : Are l y) : x = y := List.ofFn_injective (hx.symm.trans hy)
variable (C : Setting) in
theorem valid_spec (x : graupel_reshare.Committee) (hb : x.keys.length ≤ 2 ^ 10) :
    @graupel_reshare.Committee.valid C.X x ⦃ b => (b ↔ Sound C.M x) ⦄ := by
  have := usize_big
  have e2 : x.keys.length = x.keys.val.length := rfl
  unfold graupel_reshare.Committee.valid graupel_reshare.Committee.valid_loop
  simp only [lift, bind_tc_ok]
  have hmax : graupel.MAX_PARTIES.val = 128 := by unfold graupel.MAX_PARTIES; rfl
  rw [show (if 2#usize ≤ UScalar.cast .Usize x.threshold then if UScalar.cast .Usize x.threshold ≤ x.keys.len then
      Result.ok (decide (x.keys.len ≤ graupel.MAX_PARTIES)) else Result.ok false else Result.ok false) =
      Result.ok (decide (2 ≤ x.threshold.val ∧ x.threshold.val ≤ x.keys.val.length ∧ x.keys.val.length ≤ 128)) from by
    split_ifs <;> simp_all <;> scalar_tac, bind_tc_ok]
  step with all_loop (fun (p : Span × Bool) => @graupel_reshare.Committee.valid_loop.body C.X x.keys p.1 p.2)
      (fun k => x.keys.val[k]!.val.length = 1568 ∧ ∃ ek, Are x.keys.val[k]!.val ek ∧ C.M.valid ek) 0#usize x.keys.len _ (Nat.zero_le _)
      (fun k it it' w _ hk hit => by
        rw [show @graupel_reshare.Committee.valid_loop.body C.X x.keys it w = (if w then do
            let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) x.keys k
            if v1.len = graupel_reshare.KEM_KEY then do
              let v2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) x.keys k
              let valid1 ← @graupel_reshare.ext.valid_key C.X v2.deref
              .ok (ControlFlow.cont (it', valid1))
            else .ok (ControlFlow.cont (it', false)) else .ok (ControlFlow.cont (it', false))) from by
          simp only [graupel_reshare.Committee.valid_loop.body, hit, bind_tc_ok]; rfl]
        have hk' : k.val < x.keys.val.length := by scalar_tac
        cases w
        · simp
        · simp only [if_true]
          step as ⟨v1, hv1⟩
          have ev : x.keys.val[k.val]! = v1 := by rw [getElem!_pos x.keys.val k.val hk']; exact hv1.symm
          split
          · rename_i hl
            have hl' : v1.val.length = 1568 := by rw [← kem_key_val, ← hl]; simp
            step as ⟨v2, hv2⟩
            have ev2 : v2 = v1 := by rw [hv2, ← hv1]
            unfold graupel_reshare.ext.valid_key
            have hA : Are v2.deref.val (capsuleOf v1.val) := by simpa [ev2, alloc.vec.Vec.deref] using are_capsuleOf hl'
            step with C.kems.valid_key v2.deref (capsuleOf v1.val) hA as ⟨b, hb'⟩
            refine ⟨_, rfl, ?_⟩
            rw [hb', ev]
            constructor
            · intro h; exact ⟨hl', _, are_capsuleOf hl', h⟩
            · rintro ⟨-, ek, h1, h2⟩; rwa [are_unique (are_capsuleOf hl') h1]
          · rename_i hl
            refine ⟨_, rfl, ?_⟩
            simp only [Bool.false_eq_true, false_iff, not_and]
            intro h _; rw [ev] at h; exact hl (UScalar.eq_of_val_eq (by rw [kem_key_val]; simpa using h)))
      (fun it it' w hit => by
        rw [show @graupel_reshare.Committee.valid_loop.body C.X x.keys it w = .ok (ControlFlow.done w) from by
          simp only [graupel_reshare.Committee.valid_loop.body, hit, bind_tc_ok]; rfl]
        simp) as ⟨b, hb'⟩
  rw [hb']
  simp only [decide_eq_true_eq, Sound]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, by rw [e2]; exact h2, by rw [e2]; exact h3, fun k hk => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hk
    obtain ⟨-, ek, h5, h6⟩ := h4 j (Nat.zero_le _) (by simpa using hj)
    rw [getElem!_pos x.keys.val j hj] at h5
    exact ⟨ek, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, by rw [← e2]; exact h2, by rw [← e2]; exact h3⟩, fun j _ hj => ?_⟩
    have hj' : j < x.keys.val.length := by simpa using hj
    obtain ⟨ek, h5, h6⟩ := h4 _ (List.getElem_mem hj')
    rw [getElem!_pos x.keys.val j hj']
    refine ⟨?_, ek, h5, h6⟩
    have := congrArg List.length h5; rw [bytes_length, List.length_ofFn] at this; exact this
end Decode
end Refine.GraupelReshare
