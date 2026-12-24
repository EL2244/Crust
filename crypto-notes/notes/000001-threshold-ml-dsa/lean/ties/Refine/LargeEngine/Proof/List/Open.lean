import Refine.LargeEngine.Proof.List.Extend
/-! # All parts in turn -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem openPart_length {t : Terms} {p : Part} {b : Bytes} {x} (h : openPart t p b = .ok x) (j : ℕ) : (x.2 j).length = partBytes p := by
  simp only [openPart] at h
  split at h
  · cases h
  rcases e : gridOf p.ring (bitsOf p.ring) ((p.degree.val + 1) * coords p.ring) p.count.val b with _ | K <;> rw [e] at h <;> cases h
  have := (gridOf_shape e).2
  dsimp only
  split <;> rw [grid_length, partBytes, ← this] <;> rfl
/-- The bytes that are read before a refusal. -/
def capped (n : ℕ) (l : List Part) : ℕ := (l.map fun p => min n (p.degree.val + 1) * partBytes p).sum
theorem capped_le (n : ℕ) (l : List Part) : capped n l ≤ handedBytes l :=
  List.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (min_le_right ..)

variable [W : Fact Words64]
theorem one_spec (t : Terms) (p : Part) (given : Slice U8) (a : Usize) (all : Slice (alloc.vec.Vec U8)) (ht : Valid t)
    (hp : p.count.val < 2 ^ 35 ∧ p.degree.val < 2 ^ 10) (room : a.val + min t.n.val (p.degree.val + 1) * partBytes p ≤ given.val.length)
    (la : all.val.length = t.n.val) (small : ∀ j < t.n.val, all.val[j]!.val.length < 2 ^ 59) :
    list.one t p given a all ⦃ r all' => all'.val.length = t.n.val ∧ Matches (fun d x => p.degree.val < t.n.val ∧ Opened t.n.val all.val all'.val d x) r
      (openPart t p (((bytes given.val).drop a.val).take ((p.degree.val + 1) * partBytes p))) ⦄ := by
  have := umax; have := ht.small; have := handed_le hp; have := given.property
  unfold list.one
  step as ⟨i, hi⟩
  step with part_bytes_spec p hp.1 as ⟨j, hj⟩
  step with Usize.mul_spec (x := i) (y := j) (by rw [hi, hj]; scalar_tac) as ⟨len, hl⟩
  rw [hi, hj] at hl
  step as ⟨k, hk⟩
  split <;> rename_i c
  · simp only [openPart]
    rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨la, rfl⟩
  have c : p.degree.val + t.f.val < t.n.val := by scalar_tac
  rw [min_eq_right (by omega)] at room
  split <;> rename_i ring
  all_goals
    step as ⟨e, he⟩
    step as ⟨s, hs, ls⟩
    refine spec_mono (extend_part _ t p s all ht ring hp.1 c la small) fun ⟨r, all'⟩ ⟨h1, h2⟩ => ⟨h1, ?_⟩
    rw [hs, he, hl, List.slice, Nat.add_sub_cancel_left, bytes_take, bytes_drop] at h2
    generalize openPart t p _ = y at h2 ⊢
    cases r <;> cases y <;> first | exact h2 | exact ⟨by omega, h2⟩
theorem open_spec (t : Terms) (l : Slice Part) (given : Slice U8) (ht : Valid t) (hl : PartsOk l.val) (room : capped t.n.val l.val ≤ given.val.length) :
    list.open t l given ⦃ r => Matches (fun a b => AreData a.1.val b.1 ∧ a.2.val.length = t.n.val ∧ ∀ j < t.n.val, bytes a.2.val[j]!.val = b.2 j)
      r (openParts t l.val (bytes given.val)) ⦄ := by
  have := umax; have := ht.small; have := hl.1; have := given.property
  unfold list.open
  dsimp only
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) t.n (Rust.vec_clone _) as ⟨all, ha, la⟩
  have L : list.open_loop ⟨0#usize, l.len⟩ t.n t.f t.slots t.base t.numbers l given (alloc.vec.Vec.with_capacity base.Data l.len) all 0#usize none
      ⦃ out all' fault => match fault with
        | none => ∃ v F, openParts t l.val (bytes given.val) = .ok (v, F) ∧ AreData out.val v ∧ all'.val.length = t.n.val ∧
          ∀ j < t.n.val, bytes all'.val[j]!.val = F j
        | some e => openParts t l.val (bytes given.val) = .error e ⦄ := by
    unfold list.open_loop
    refine index_loop _ (fun i (x : alloc.vec.Vec base.Data × alloc.vec.Vec (alloc.vec.Vec U8) × Usize × Option Abort) => match x.2.2.2 with
      | none => x.2.2.1.val = capped t.n.val (l.val.take i) ∧ x.1.val.length ≤ i ∧ x.2.1.val.length = t.n.val ∧ ∃ (v : List Vector) (F : ℕ → Bytes), AreData x.1.val v ∧
        (∀ j < t.n.val, bytes x.2.1.val[j]!.val = F j ∧ (F j).length ≤ 2 ^ 42 * i) ∧ openParts t l.val (bytes given.val) =
          (openParts t (l.val.drop i) ((bytes given.val).drop x.2.2.1.val)).map fun y => (v ++ y.1, fun j => F j ++ y.2 j)
      | some e => openParts t l.val (bytes given.val) = .error e) _ _ _ _ (by simp) ?_ ?_ ?_
    · refine ⟨rfl, le_rfl, la, [], fun _ => [], .nil, fun j hj => ?_, ?_⟩
      · rw [ha, getElem!_pos _ j (by simpa using hj)]; simp
      · simp only [List.drop_zero, UScalar.ofNatCore_val_eq, List.nil_append]
        cases openParts t l.val (bytes given.val) <;> rfl
    · rintro i it it' ⟨out, all, a, _ | fault⟩ hi e h
      swap
      · simp only [list.open_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
      obtain ⟨h1, h2, h3, v, F, h4, h5, h6⟩ := h
      dsimp only at h1 h2 h3 h4 h5 h6
      have hi : i.val < l.val.length := by simpa using hi
      have fine := hl.2 _ (List.getElem_mem hi)
      have e1 := sum_take (fun p => min t.n.val (p.degree.val + 1) * partBytes p) l.val hi
      have b1 := take_le (fun p => min t.n.val (p.degree.val + 1) * partBytes p) l.val (i.val + 1)
      have := handed_le fine; have := partBytes_le fine.1
      have := capped_le t.n.val l.val; have := sizes_le hl
      unfold capped at *
      simp only [list.open_loop.body, e, bind_tc_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, if_true, lift,
        alloc.vec.Vec.deref_mut]
      step as ⟨p, hp⟩
      subst hp
      step with one_spec t _ given a all.slice ht fine (by omega) h3 (fun j hj => by
        have := h5 j hj
        have : all.val[j]!.val.length = (F j).length := by rw [← this.1, bytes_length]
        show all.val[j]!.val.length < _
        omega) as ⟨r, all', a1, a2⟩
      rw [List.drop_eq_getElem_cons hi, openParts] at h6
      have rest (x : alloc.vec.Vec base.Data × Option Abort) {post} (h : ∀ a' : Usize, a'.val = a.val + (l.val[i.val].degree.val + 1) * partBytes l.val[i.val] →
          post (ControlFlow.cont (it', x.1, ⟨all'⟩, a', x.2))) : (do
            let p1 ← l.index_usize i
            let i5 ← p1.degree + 1#usize
            let p2 ← l.index_usize i
            let i6 ← list.Part.bytes p2
            let i7 ← i5 * i6
            let at1 ← a + i7
            ok (ControlFlow.cont (it', x.1, (⟨all'⟩ : alloc.vec.Vec (alloc.vec.Vec U8)), at1, x.2)) : Result (ControlFlow _ (alloc.vec.Vec base.Data × alloc.vec.Vec (alloc.vec.Vec U8) × Option Abort))) ⦃ post ⦄ := by
        step as ⟨p, hp⟩
        subst hp
        step as ⟨z, hz⟩
        step as ⟨p, hp⟩
        subst hp
        step with part_bytes_spec _ fine.1 as ⟨u, hu⟩
        step with Usize.mul_spec (x := z) (y := u) (by rw [hz, hu]; scalar_tac) as ⟨w, hw⟩
        rw [hz, hu] at hw
        step as ⟨a', ha'⟩
        exact h a' (by omega)
      generalize ey : openPart t l.val[i.val] _ = y at a2 h6
      rcases r with d | why <;> rcases y with y | y
      · exact a2.elim
      · obtain ⟨deg, a2, a3⟩ := a2
        rw [min_eq_right (by omega)] at e1
        dsimp only
        step as ⟨out', ho⟩
        refine rest (out', none) fun a' ha' => ⟨_, rfl, by dsimp only; omega, by simp [ho]; omega, a1, v ++ [y.1], fun j => F j ++ y.2 j,
          ho ▸ List.rel_append h4 (.cons a2 .nil), fun j hj => ⟨(a3 j hj).trans (congrArg (· ++ y.2 j) (h5 j hj).1), ?_⟩, ?_⟩
        · have := (h5 j hj).2
          rw [List.length_append, openPart_length ey]; omega
        · rw [h6, ha', List.drop_drop]
          cases openParts t (l.val.drop (i.val + 1)) _ <;> simp [Except.map, Bind.bind, Except.bind, pure, Except.pure]
      · obtain rfl : why = y := a2
        simp only [bind_tc_ok, uncurry_apply_pair]
        exact rest (out, some why) fun a' _ => ⟨_, rfl, h6⟩
      · exact a2.elim
    · rintro it it' ⟨out, all, a, fault⟩ e h
      simp only [list.open_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rcases fault with _ | fault
      · obtain ⟨-, -, h3, v, F, h4, h5, h6⟩ := h
        refine ⟨v, F, ?_, h4, h3, fun j hj => (h5 j hj).1⟩
        rw [h6, List.drop_of_length_le (by simp)]; simp [openParts, Except.map]
      · exact h
  step with L as ⟨out, all', fault, h⟩
  rcases fault with _ | fault
  · obtain ⟨v, F, e, h⟩ := h
    rw [e]; exact (spec_ok _).2 h
  · rw [show openParts t l.val (bytes given.val) = _ from h]; exact (spec_ok _).2 rfl

end Refine.LargeEngine.Proof.Pairs
