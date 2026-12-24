import Refine.LargeEngine.Proof.Program.Code
/-! # Sums, joins and picks -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program}

theorem take_snoc {α : Type} (l : List α) {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
theorem readyOf_snoc (P : Plan) (l : List Wire) (w : Wire) : readyOf P (l ++ [w]) = max (readyOf P l) (nodeAt P w.val).ready.val := by
  simp only [readyOf, List.map_append, List.map_cons, List.map_nil, most_snoc]
theorem ite_ok {α : Type} (p : Prop) [Decidable p] (a b : α) : (if decide p = true then ok a else ok b : Result α) = ok (if p then a else b) := by
  split <;> simp_all
theorem head_eq {α β : Type} (l : Slice α) (f : α → β) :
    (do let b ← core.slice.Slice.is_empty l
        if b then ok none else do let x ← Slice.index_usize l 0#usize; ok (some (f x)) : Result (Option β)) = ok (l.val.map f).head? := by
  rcases e : l.val with _ | ⟨x, r⟩
  · simp [core.slice.Slice.is_empty, e]
  · rw [sidx _ _ (by simp [e])]; simp [core.slice.Slice.is_empty, e]

variable [W : Fact Words64]
theorem readyOf_lt (P : Plan) (l : List Wire) : readyOf P l < 2 ^ 64 := by
  refine lt_of_le_of_lt (most_le (n := Usize.max) fun x hx => ?_) (by rw [umax]; omega)
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; scalar_tac

theorem sum_loop_eq (c : Program) (l : Slice (Wire × U64)) (ρ : Ring) (k : Usize) (m : U64) :
    Program.sum_loop ⟨0#usize, l.len⟩ c l ρ k 0#usize .Equal m = ok (ruled c (∀ x ∈ l.val, Open c.plan x.1 ∧ x.2.val ≤ m.val ∧
      ∃ s, Laned' s ∧ Has c.plan x.1 ρ k.val s), word (readyOf c.plan (l.val.map (·.1))),
      if ∀ x ∈ l.val, (nodeAt c.plan x.1.val).shape = .Equal then .Equal else .Lanes) := by
  refine eq_ok (index_loop _ (fun i s => s = (ruled c (∀ x ∈ l.val.take i, Open c.plan x.1 ∧ x.2.val ≤ m.val ∧ ∃ s, Laned' s ∧ Has c.plan x.1 ρ k.val s),
    word (readyOf c.plan ((l.val.take i).map (·.1))), if ∀ x ∈ l.val.take i, (nodeAt c.plan x.1.val).shape = .Equal then .Equal else .Lanes))
    _ _ _ _ (by simp) (by simp [ruled_true, readyOf, most]) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hi : i.val < l.val.length := by simpa using hi
    have g : (if decide ((nodeAt c.plan l.val[i.val].1.val).ring = ρ) = true then
        if (nodeAt c.plan l.val[i.val].1.val).count = k then ok (decide (l.val[i.val].2 ≤ m)) else ok false else ok false : Result Bool) =
        ok (decide ((nodeAt c.plan l.val[i.val].1.val).ring = ρ ∧ (nodeAt c.plan l.val[i.val].1.val).count = k ∧ l.val[i.val].2.val ≤ m.val)) := by
      split_ifs <;> simp_all
    simp only [Program.sum_loop.body, step_next e, bind_tc_ok, unc, sidx _ _ hi, at_some, ruled_plan, max_eq, shapeEq, ringEq, ite_ok, laned_eq,
      need_eq, ruled_ruled, g, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [take_snoc _ hi, List.map_append, List.map_cons, List.map_nil, readyOf_snoc, word_val (readyOf_lt ..)]
    refine Prod.ext (ruled_congr _ ?_) (Prod.ext rfl ?_)
    · simp only [List.forall_mem_append, List.forall_mem_singleton, Has, countAt, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨d, e, f⟩, g⟩; exact ⟨a, b, f, _, g, b.1, d, e, rfl⟩
      · rintro ⟨a, b, f, _, g, -, d, e, rfl⟩; exact ⟨⟨a, b⟩, ⟨d, e, f⟩, g⟩
    · simp only [List.forall_mem_append, List.forall_mem_singleton]
      by_cases a : (nodeAt c.plan l.val[i.val].1.val).shape = .Equal
      · simp only [a, if_true, and_true]
      · simp only [a, if_false, and_false]
  · rintro it it' _ e rfl
    simp [Program.sum_loop.body, step_next e, unc]
theorem sum_eq (h : mass c.plan < 2 ^ 50) (l : Slice (Wire × U64)) (a : U64) : Program.sum c l a = ok (sum l.val a c) := by
  unfold Program.sum
  have e0 := head_eq l (·.1)
  have e1 (p : Prop) [Decidable p] : (if decide p = true then (do let i ← Std.lift (UScalar.cast .U64 mldsa.ring.Q); i - 1#u64)
      else ok core.num.U64.MAX : Result U64) = ok (if p then 8380416#u64 else core.num.U64.MAX) := by
    by_cases hp : p <;> simp only [hp, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    refine eq_ok ?_
    simp only [Std.lift, bind_tc_ok]
    have : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by simp [mldsa.ring.Q]
    step as ⟨y, hy⟩
    exact UScalar.eq_of_val_eq (by simp; omega)
  have f (ρ : Ring) (x : U64) : x.val ≤ (if ρ = .Q then 8380416#u64 else core.num.U64.MAX).val ↔ Factor ρ x := by
    unfold Factor q
    split
    · simp [*]; omega
    · simp only [*, false_imp_iff, iff_true]; have := x.hBounds; simp [core.num.U64.MAX, U64.rMax] at *; omega
  rw [← bind_assoc_eq]
  refine (congrArg (· >>= _) e0).trans ?_
  simp only [bind_tc_ok, at_head, unc, ringEq, e1, need_eq, sum_loop_eq, ruled_ruled, ruled_plan, toVec_eq (BuiltinClone _) fun _ => rfl]
  rw [node_eq (by simp; omega), word_val (readyOf_lt ..)]
  simp only [sum, bind_run, plan_run, rule_run]
  congr 2
  refine ruled_congr _ ?_
  simp only [decide_eq_true_eq, UScalar.le_equiv, f, and_assoc]
  constructor
  · rintro ⟨⟨w, hw, _⟩, b, d⟩
    exact ⟨fun e => by simp [e] at hw, b, d⟩
  · rintro ⟨a, b, d⟩
    obtain ⟨x, r, e⟩ := List.exists_cons_of_ne_nil a
    exact ⟨⟨x.1, by simp [e], (d x (by simp [e])).1⟩, b, d⟩

theorem join_loop_eq (c : Program) (l : Slice Wire) (n : Node) (h : (l.val.map (countAt c.plan)).sum < 2 ^ 60) :
    Program.join_loop ⟨0#usize, l.len⟩ c l n 0#usize 0#usize = ok (ruled c (∀ w ∈ l.val, Open c.plan w ∧ Has c.plan w n.ring (countAt c.plan w) n.shape), n,
      word (readyOf c.plan l.val), word (l.val.map (countAt c.plan)).sum) := by
  refine eq_ok (index_loop _ (fun i s => s = (ruled c (∀ w ∈ l.val.take i, Open c.plan w ∧ Has c.plan w n.ring (countAt c.plan w) n.shape),
    word (readyOf c.plan (l.val.take i)), word ((l.val.take i).map (countAt c.plan)).sum))
    _ _ _ _ (by simp) (by simp [ruled_true, readyOf, most]) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hi : i.val < l.val.length := by simpa using hi
    have b : ((l.val.take (i.val + 1)).map (countAt c.plan)).sum ≤ (l.val.map (countAt c.plan)).sum :=
      ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
    rw [take_snoc _ hi, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b
    have v := word_val (n := ((l.val.take i.val).map (countAt c.plan)).sum) (by omega)
    have g (p q : Prop) [Decidable p] [Decidable q] : (if decide p = true then ok (decide q) else ok false : Result Bool) = ok (decide (p ∧ q)) := by
      split <;> simp_all
    simp only [Program.join_loop.body, step_next e, bind_tc_ok, unc, sidx _ _ hi, at_some, ruled_plan, max_eq, shapeEq, ringEq, g, need_eq,
      ruled_ruled, add_eq _ (nodeAt c.plan l.val[i.val].val).count (by rw [v]; have : countAt c.plan l.val[i.val] = (nodeAt c.plan l.val[i.val].val).count.val := rfl; omega), spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [take_snoc _ hi, readyOf_snoc, word_val (readyOf_lt ..), v]
    refine Prod.ext (ruled_congr _ ?_) (Prod.ext rfl (by rw [List.map_append, List.sum_append]; rfl))
    simp only [List.forall_mem_append, List.forall_mem_singleton, Has, decide_eq_true_eq, true_and, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun o => (and_iff_right o.1).symm
  · rintro it it' _ e rfl
    simp [Program.join_loop.body, step_next e, unc]
theorem join_eq (h : mass c.plan < 2 ^ 50) (l : Slice Wire) (hl : (l.val.map (countAt c.plan)).sum < 2 ^ 60) :
    Program.join c l = ok (join l.val c) := by
  unfold Program.join
  have e0 := head_eq l id
  rw [← bind_assoc_eq]
  refine (congrArg (· >>= _) e0).trans ?_
  simp only [bind_tc_ok, List.map_id, at_head, unc, join_loop_eq (ruled c _) l _ hl, ruled_ruled, ruled_plan,
    toVec_eq Wire.Insts.CoreCloneClone fun _ => rfl]
  rw [node_eq (by simp; omega), word_val (readyOf_lt ..), word_val (by omega)]
  simp only [join, bind_run, plan_run, rule_run]
  congr 2
  refine ruled_congr _ ?_
  constructor
  · rintro ⟨⟨w, hw, _⟩, d⟩
    exact ⟨fun e => by simp [e] at hw, d⟩
  · rintro ⟨a, d⟩
    obtain ⟨x, r, e⟩ := List.exists_cons_of_ne_nil a
    exact ⟨⟨x, by simp [e], (d x (by simp [e])).1⟩, d⟩

omit W in
theorem pick_loop_eq (c : Program) (l : alloc.vec.Vec (Usize × Bool)) (n : Node) :
    Program.pick_loop ⟨0#usize, l.len⟩ c l n = ok (ruled c (∀ x ∈ l.val, x.1.val < n.count.val), n) := by
  refine eq_ok (index_loop _ (fun i s => s = ruled c (∀ x ∈ l.val.take i, x.1.val < n.count.val)) _ _ _ _ (by simp) (by simp [ruled_true]) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hi : i.val < l.val.length := by simpa using hi
    simp only [Program.pick_loop.body, step_next e, bind_tc_ok, unc, idx _ _ hi, need_eq, ruled_ruled, spec_ok]
    refine ⟨_, rfl, ruled_congr _ ?_⟩
    rw [take_snoc _ hi]
    simp only [List.forall_mem_append, List.forall_mem_singleton, decide_eq_true_eq, UScalar.lt_equiv]
  · rintro it it' _ e rfl
    simp [Program.pick_loop.body, step_next e, unc]
theorem pick_eq (h : mass c.plan < 2 ^ 50) (w : Wire) (l : alloc.vec.Vec (Usize × Bool)) : Program.pick c w l = ok (pick w l c) := by
  unfold Program.pick
  simp only [at_some, bind_tc_ok, unc, pick_loop_eq, laned_eq, need_eq, ruled_ruled]
  rw [node_eq (by simp; omega)]
  simp only [pick, bind_run, plan_run, rule_run, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  congr 2
  exact ruled_congr _ (by simp only [decide_eq_true_eq]; tauto)

end Refine.LargeEngine.Build
