import Refine.LargeEngine.Proof.Program.Loops
/-! # Forms -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program} [W : Fact Words64]

theorem extend_eq (v : alloc.vec.Vec Wire) (a b : Wire) (h : v.val.length < 2 ^ 62) :
    alloc.vec.Vec.extend_from_slice Wire.Insts.CoreCloneClone v (Array.to_slice (Array.make 2#usize [a, b])) = ok (vec (v.val ++ [a, b])) := by
  refine eq_ok ?_
  have := umax
  apply spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega))
  intro r hr
  exact vec_eq (by simpa using hr)
theorem read_loop0_eq (l : alloc.vec.Vec (Wire × Wire)) (h : l.val.length < 2 ^ 60) :
    Program.read_loop0 ⟨0#usize, l.len⟩ l (alloc.vec.Vec.new _) = ok (vec (l.val.flatMap fun x => [x.1, x.2])) := by
  have len (m : List (Wire × Wire)) : (m.flatMap fun x => [x.1, x.2]).length = 2 * m.length := by
    induction m with
    | nil => rfl
    | cons x m ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  refine eq_ok (index_loop _ (fun i s => s = vec ((l.val.take i).flatMap fun x => [x.1, x.2])) _ _ _ _ (by simp) (vec_eq (by simp)) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hi : i.val < l.val.length := by simpa using hi
    have v := vec_val (l := (l.val.take i.val).flatMap fun x => [x.1, x.2]) (by rw [len]; simp; omega)
    simp only [Program.read_loop0.body, step_next e, bind_tc_ok, unc, idx _ _ hi, Std.lift, extend_eq _ _ _ (by rw [v, len]; simp; omega), spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [take_snoc _ hi, v, List.flatMap_append]; rfl
  · rintro it it' _ e rfl
    simp [Program.read_loop0.body, step_next e, unc]

/-- All wires are open, lie in the ring of the last one, have its count if there is no star, and have a shape that the place reads. -/
def Alike (P : Plan) (star equal : Prop) (l : List Wire) : Prop := ∀ w ∈ l, Open P w ∧ (nodeAt P w.val).ring = (firstOf P l.reverse).ring ∧
  ((nodeAt P w.val).count = (firstOf P l.reverse).count ∨ star) ∧ ((nodeAt P w.val).shape = .Equal ∨ (nodeAt P w.val).shape = .Lanes ∧ ¬ equal)
omit W in
theorem firstOf_snoc (P : Plan) (l : List Wire) (w : Wire) : firstOf P (l ++ [w]).reverse = nodeAt P w.val := by simp [firstOf]
omit W in
theorem alike_snoc (P : Plan) (star equal : Prop) (l : List Wire) (w : Wire) : Alike P star equal (l ++ [w]) ↔ (Alike P star equal l ∧ Open P w) ∧
    (l = [] ∨ (nodeAt P w.val).ring = (firstOf P l.reverse).ring ∧ ((nodeAt P w.val).count = (firstOf P l.reverse).count ∨ star)) ∧
    ((nodeAt P w.val).shape = .Equal ∨ (nodeAt P w.val).shape = .Lanes ∧ ¬ equal) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨m, x, rfl⟩
  · simp [Alike, firstOf]
  · rw [List.concat_eq_append]
    unfold Alike
    rw [firstOf_snoc, firstOf_snoc, List.forall_mem_append, List.forall_mem_singleton]
    constructor
    · rintro ⟨a, b, -, -, d⟩
      obtain ⟨-, x1, x2, -⟩ := a x (by simp)
      refine ⟨⟨fun y hy => ?_, b⟩, Or.inr ⟨x1.symm, x2.imp_left Eq.symm⟩, d⟩
      obtain ⟨y0, y1, y2, y3⟩ := a y hy
      exact ⟨y0, y1.trans x1.symm, by rcases y2 with y2 | y2; exacts [x2.imp_left fun e => y2.trans e.symm, Or.inr y2], y3⟩
    · rintro ⟨⟨a, b⟩, e | ⟨x1, x2⟩, d⟩
      · simp at e
      refine ⟨fun y hy => ?_, b, rfl, Or.inl rfl, d⟩
      obtain ⟨y0, y1, y2, y3⟩ := a y hy
      exact ⟨y0, y1.trans x1.symm, by rcases y2 with y2 | y2; exacts [x2.imp_left fun e => y2.trans e.symm, Or.inr y2], y3⟩
theorem read_loop1_eq (c : Program) (o : Option Star) (equal : Bool) (l : alloc.vec.Vec Wire) :
    Program.read_loop1 ⟨0#usize, l.len⟩ c o equal l .Bit 1#usize 1#usize = ok (ruled c (Alike c.plan (o.isSome = true) (equal = true) l.val),
      (firstOf c.plan l.val.reverse).ring, (firstOf c.plan l.val.reverse).count, word (max 1 (readyOf c.plan l.val))) := by
  refine eq_ok (index_loop _ (fun i s => s = (ruled c (Alike c.plan (o.isSome = true) (equal = true) (l.val.take i)),
      (firstOf c.plan (l.val.take i).reverse).ring, (firstOf c.plan (l.val.take i).reverse).count, word (max 1 (readyOf c.plan (l.val.take i)))))
    _ _ _ _ (by simp) (by simp [ruled_true, readyOf, most, Alike, firstOf, nodeAt]) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hi : i.val < l.val.length := by simpa using hi
    have v := word_val (n := max 1 (readyOf c.plan (l.val.take i.val))) (by have := readyOf_lt c.plan (l.val.take i.val); omega)
    generalize hn : nodeAt c.plan l.val[i.val].val = n
    generalize hp : firstOf c.plan (l.val.take i.val).reverse = p at *
    have g (a : Program) : (if i = 0#usize then ok (a, it', n, true) else (do
        let x ← (if decide (n.ring = p.ring) = true then (do
          let b2 : Bool ← if n.count = p.count then ok true else ok (core.option.Option.is_some o)
          ok (a, it', b2)) else ok (a, it', false) : Result (Program × Span × Bool))
        ok (x.1, x.2.1, n, x.2.2)) : Result (Program × Span × Node × Bool)) =
        ok (a, it', n, decide (l.val.take i.val = [] ∨ n.ring = p.ring ∧ (n.count = p.count ∨ o.isSome = true))) := by
      by_cases z : i = 0#usize
      · simp [z]
      · have : l.val.take i.val ≠ [] := by
          have : i.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq (by simpa using h))
          simp [this]; intro h; simp [h] at hi
        split_ifs <;> simp_all
    have g' (b : Prop) [Decidable b] : (if decide b = true then (do
        let b1 : Bool ← if decide (n.shape = .Equal) = true then ok true else if decide (n.shape = .Lanes) = true then ok (decide (¬ equal = true)) else ok false
        ok (n, b1)) else ok (n, false) : Result (Node × Bool)) = ok (n, decide (b ∧ (n.shape = .Equal ∨ n.shape = .Lanes ∧ ¬ equal = true))) := by
      split_ifs <;> simp_all
    simp only [Program.read_loop1.body, step_next e, bind_tc_ok, unc', idx _ _ hi, at_some, ruled_plan, hn, ringEq, shapeEq]
    rw [g, bind_tc_ok]
    dsimp only
    rw [g', bind_tc_ok]
    simp only [max_eq, need_eq, bind_tc_ok, ruled_ruled, spec_ok, v]
    refine ⟨_, rfl, ?_⟩
    rw [take_snoc _ hi, firstOf_snoc, readyOf_snoc, hn, max_assoc]
    refine Prod.ext (ruled_congr _ ?_) rfl
    rw [alike_snoc, hn, hp, decide_eq_true_eq]
  · rintro it it' _ e rfl
    simp [Program.read_loop1.body, step_next e, unc]

omit W in
theorem reads_plain (P : Plan) (f : Form) (equal : Prop) (e : f.star = none) :
    Reads P f equal ↔ formWires f ≠ [] ∧ Alike P False equal (formWires f) := by
  have hc : formCount P f = (firstOf P (formWires f).reverse).count.val := by simp [formCount, e]
  constructor
  · rintro ⟨o, h⟩
    refine ⟨h.some, fun w hw => ?_⟩
    obtain ⟨-, s, a, -, d, -, rfl⟩ := h.wires w hw
    exact ⟨o w hw, d, Or.inl (UScalar.eq_of_val_eq (hc ▸ h.plain e w hw)), a⟩
  · rintro ⟨a, h⟩
    refine ⟨fun w hw => (h w hw).1, a, fun w hw => ?_, fun _ w hw => ?_, by simp [e]⟩
    · obtain ⟨b, d, -, g⟩ := h w hw
      have := le_most (List.mem_map_of_mem (f := fun w : Wire => (nodeAt P w.val).ready.val) hw)
      exact ⟨by unfold formRound readyOf; omega, _, g, b.1, d, rfl, rfl⟩
    · obtain ⟨-, -, d, -⟩ := h w hw
      rw [hc, ← d.resolve_right id]; rfl
omit W in
theorem reads_star (P : Plan) (f : Form) (equal : Prop) {x : Star} (e : f.star = some x) : Reads P f equal ↔
    (f.products.val = [] ∧ f.linear = none ∧ (x.period.val = 128 ∨ x.period.val = 256) ∧ 1 ≤ x.runs.val ∧ x.period.val * x.runs.val ∣ countAt P x.x ∧
      (countAt P x.s = x.period.val * x.runs.val ∨ countAt P x.s = countAt P x.x)) ∧ (nodeAt P x.x.val).ring ≠ .Q ∧
      Alike P True equal (formWires f) := by
  have hx : x.x ∈ formWires f := by simp [formWires, e]
  constructor
  · rintro ⟨o, h⟩
    obtain ⟨a, b, d, g, i, j, k, -⟩ := h.star x (by simp [e])
    obtain ⟨-, -, -, -, r, -⟩ := h.wires _ hx
    refine ⟨⟨a, b, g, i, j, k⟩, r ▸ d, fun w hw => ?_⟩
    obtain ⟨-, s, a, -, d, -, rfl⟩ := h.wires w hw
    exact ⟨o w hw, d, Or.inr trivial, a⟩
  · rintro ⟨⟨a, b, g, i, j, k⟩, d, h⟩
    refine ⟨fun w hw => (h w hw).1, List.ne_nil_of_mem hx, fun w hw => ?_, by simp [e], fun y hy => ?_⟩
    · obtain ⟨b, d, -, g⟩ := h w hw
      have := le_most (List.mem_map_of_mem (f := fun w : Wire => (nodeAt P w.val).ready.val) hw)
      exact ⟨by unfold formRound readyOf; omega, _, g, b.1, d, rfl, rfl⟩
    · obtain rfl : x = y := by simpa [e] using hy
      refine ⟨a, b, by rw [formRing, ← (h _ hx).2.1]; exact d, g, i, j, k, ?_⟩
      simp only [formCount, e, Option.map_some, Option.getD_some, max_eq_left i]
      exact Nat.div_mul_cancel (dvd_of_mul_left_dvd j)

theorem read_eq (h : mass c.plan < 2 ^ 50) (hs : Sane c.plan) (f : Form) (equal : Bool) (hf : f.products.val.length < 2 ^ 50)
    (hr : ∀ x ∈ f.star, x.period.val < 2 ^ 10 → x.runs.val < 2 ^ 50) : Program.read c f equal =
      ok (((formRing c.plan f), word (formCount c.plan f), word (formRound c.plan f)), ruled c (Reads c.plan f (equal = true))) := by
  have len (m : List (Wire × Wire)) : (m.flatMap fun x => [x.1, x.2]).length = 2 * m.length := by
    induction m with
    | nil => rfl
    | cons x m ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
  have v0 := vec_val (l := f.products.val.flatMap fun x => [x.1, x.2]) (by rw [len]; omega)
  obtain ⟨m, hm⟩ : ∃ m, m = f.products.val.flatMap (fun x => [x.1, x.2]) ++ f.linear.toList := ⟨_, rfl⟩
  have lm : m.length < 2 ^ 60 := by have := f.linear.length_toList_le; rw [hm, List.length_append, len]; omega
  have v1 := vec_val (l := m) (by omega)
  have r1 := formRound_le hs f
  have r2 := last_le c.plan
  have r3 : (word (max 1 (readyOf c.plan (formWires f)))).val = _ := word_val (by unfold formRound at r1; omega)
  unfold Program.read
  simp only [read_loop0_eq _ (show f.products.val.length < 2 ^ 60 by omega), bind_tc_ok]
  refine bind_eq (vec m) ?_ ?_
  · cases e : f.linear with
    | none => simp [hm, e]
    | some w => simp only []; rw [push_eq _ _ (by rw [v0, len]; omega), snoc, v0, hm, e]; rfl
  cases e : f.star with
  | none =>
    have w : m = formWires f := by simp [formWires, hm, e]
    rw [w] at v1
    simp only [bind_tc_ok, unc', empty_eq, need_eq, read_loop1_eq, ruled_plan, ruled_ruled, v1, w]
    rw [add_eq _ _ (by rw [r3]; unfold formRound at r1; simp; omega), bind_tc_ok, r3]
    simp only [reads_plain _ _ _ e, formCount, e, Option.map_none, Option.getD_none, word_of_val]
    refine congrArg ok (Prod.ext rfl (ruled_congr _ (by simp)))
  | some x =>
    have w : m ++ [x.x, x.s] = formWires f := by simp [formWires, hm, e]
    have v2 := vec_val (l := formWires f) (by rw [← w]; simp; omega)
    have c1 := count_le c.plan x.x.val
    have em : m = [] ↔ f.products.val = [] ∧ f.linear = none := by
      rw [hm, List.append_eq_nil_iff, ← List.length_eq_zero_iff, len, Option.toList_eq_nil_iff]; simp
    simp only [count_eq, core.num.Usize.saturating_mul, bind_tc_ok, empty_eq, v1, bind_assoc_eq]
    generalize hz : (⟨BitVec.ofNat _ (min (x.period.val * x.runs.val) Usize.max)⟩ : Usize) = z
    refine bind_eq (decide (0 < z.val ∧ z.val ∣ countAt c.plan x.x ∧ (countAt c.plan x.s = z.val ∨ countAt c.plan x.s = countAt c.plan x.x))) ?_ ?_
    · by_cases pos : 0 < z.val
      · rw [if_pos (by simpa using pos), multiple_eq _ _ pos]
        simp only [bind_tc_ok, UScalar.eq_equiv, countAt, pos, true_and]
        split_ifs <;> simp_all
      · rw [if_neg (by simpa using pos)]; simp [pos]
    refine bind_eq (decide (f.products.val = [] ∧ f.linear = none ∧ (x.period.val = 128 ∨ x.period.val = 256) ∧ 1 ≤ x.runs.val ∧
      x.period.val * x.runs.val ∣ countAt c.plan x.x ∧
      (countAt c.plan x.s = x.period.val * x.runs.val ∨ countAt c.plan x.s = countAt c.plan x.x))) ?_ ?_
    · by_cases p : x.period.val = 128 ∨ x.period.val = 256
      · have := hr x (by simp [e]) (by omega)
        have zv : z.val = x.period.val * x.runs.val := by
          rw [← hz, min_eq_left (by rw [umax]; rcases p with p | p <;> rw [p] <;> omega)]
          exact word_val (by rcases p with p | p <;> rw [p] <;> omega)
        have pos : 0 < x.period.val * x.runs.val ↔ 1 ≤ x.runs.val := by rcases p with p | p <;> rw [p] <;> omega
        simp only [UScalar.eq_equiv, zv, em, pos, p, true_and, decide_eq_true_eq]
        split_ifs <;> simp_all
      · have p1 : x.period ≠ 128#usize := fun h => p (Or.inl (by simp [h]))
        have p2 : x.period ≠ 256#usize := fun h => p (Or.inr (by simp [h]))
        simp only [p, p1, p2, if_false]
        split_ifs <;> simp
    have mx : (word (max x.runs.val (1#usize).val)).val = max x.runs.val 1 := word_val (by have := x.runs.hBounds; have := umax; simp; scalar_tac)
    simp only [need_eq, at_some, bind_tc_ok, unc', ringNe, Std.lift, extend_eq _ _ _ (by rw [v1]; omega), v1, w, v2, empty_eq, e, read_loop1_eq,
      ruled_plan, ruled_ruled, count_eq, max_eq]
    rw [div_eq _ _ (by rw [mx]; omega), bind_tc_ok, add_eq _ _ (by rw [r3]; unfold formRound at r1; simp; omega), bind_tc_ok, r3, mx]
    simp only [reads_star _ _ _ e, formCount, e, Option.map_some, Option.getD_some]
    refine congrArg ok (Prod.ext rfl (ruled_congr _ ?_))
    have hx : x.x ∈ formWires f := by simp [formWires, e]
    simp only [decide_eq_true_eq, Option.isSome_some, List.ne_nil_of_mem hx, not_false_eq_true, and_true, eq_self]
    have k : Alike c.plan True (equal = true) (formWires f) → Open c.plan x.x := fun h => (h _ hx).1
    simp only [and_assoc]
    exact ⟨fun ⟨a, b, d, e, g, i, _, j, l⟩ => ⟨a, b, d, e, g, i, of_decide_eq_true j, l.2⟩,
      fun ⟨a, b, d, e, g, i, j, l⟩ => ⟨a, b, d, e, g, i, k l, decide_eq_true j, trivial, l⟩⟩

end Refine.LargeEngine.Build
