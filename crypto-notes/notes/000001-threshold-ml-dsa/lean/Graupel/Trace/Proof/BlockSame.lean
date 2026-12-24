import Graupel.Trace.Proof.PlanSame
open Graupel.Proof
/-! # The copy of the second part agrees with the program, so the list is read off it -/
namespace Graupel.Trace.Same
open Graupel.Proof.Noise.Slots (Slot OnRow Used headWeight)
open Graupel (maskSpot)
open Graupel.Trace.Copy (gone_eq hotRows picks halves headMarks)

/-! ## The patterns -/
theorem hot (s : Slot) : (s.1, s.2.1) ∈ hotRows ↔ ∃ k, OnRow k s := by
  simp only [hotRows, List.mem_ofFn, OnRow, Prod.ext_iff, Fin.ext_iff, eq_comm]
theorem picked (g : Fin 3) (s : Slot) : s ∈ picks g ↔
    s.1 = 0 ∧ ∃ k : Fin 7, k.val / 3 = g ∧ ∃ i : Fin 12, i.val < 5 ∧ maskSpot k i false = s.2 := by
  simp only [picks, List.mem_flatMap, List.mem_filter, List.mem_finRange, List.mem_map, true_and, decide_eq_true_eq, Prod.ext_iff (x := (_, _)) (y := s)]
  exact ⟨fun ⟨k, a, i, b, c, d⟩ => ⟨c.symm, k, a, i, b, d⟩, fun ⟨c, k, a, i, b, d⟩ => ⟨k, a, i, b, c.symm, d⟩⟩
open Classical in
theorem inside (c : List (ZMod P4)) (v : ℕ → ZMod P4) (h : c = (List.range 32).map v) (s : Slot) :
    (Pattern.rows hotRows c 0).value s = if s.2.2.val < 32 ∧ ∃ k, OnRow k s then v s.2.2 else 0 := by
  simp only [Pattern.value, hot, h]
  by_cases a : s.2.2.val < 32 <;> by_cases b : ∃ k, OnRow k s <;> simp [a, b, List.getD_eq_getElem?_getD]
open Classical in
theorem used (w : Fin 4) (v : ZMod P4) (s : Slot) :
    (Pattern.rows (if w.val < 3 then [] else hotRows) [] v).value s = if Used w s then v else 0 := by
  by_cases a : w.val < 3 <;> by_cases b : ∃ k, OnRow k s <;> simp [Pattern.value, Used, a, hot, ← not_exists, b]
theorem weighed (k : Fin 7) (n : Fin 4) (v : ZMod P4) (s : Slot) : (Pattern.marks (headMarks k n) v).value s = headWeight k n s * v := by
  have key (p : Spot) : (((0 : Fin 3), p) = s) = (s.1 = 0 ∧ p = s.2) := by rw [Prod.ext_iff, eq_comm (a := (0 : Fin 3))]
  rw [Pattern.value, headWeight]
  congr 1
  by_cases z : s.1 = 0 <;> fin_cases n <;>
    simp only [headMarks, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, key, z, true_and, false_and, ne_eq, not_true, not_false_eq_true, if_true, if_false, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_const_zero, Fin.zero_eta, Fin.mk_one]
theorem plain {e : ℕ} {p : Pattern} {v} (h : ∀ s, p.value s = v s) : Noise.Slots.plain e v = (Constant.plain e p).element :=
  funext h ▸ rfl

/-! ## The pieces -/
theorem onehot (x) : Same (Noise.Slots.onehot x) (Copy.onehot x) := by
  unfold Copy.onehot Noise.Slots.onehot
  refine bind (rescale ..) fun _ => bind (apply ..) fun _ => bind (mul ..) fun _ => bind (each fun g =>
    bind (ptdot ?_ zero.symm) fun _ => ite (pure _) (bind (apply ..) fun _ => apply ..)) fun _ => bind (add ..) fun _ =>
    bind (add ..) fun _ => bind (loop (fun _ _ => bind (apply ..) fun _ => add ..) _) fun y => bind (each fun _ => apply ..) fun _ =>
    bind (each fun i => bind (ptdot ?_ (plain (inside _ (fun _ => 385 * y.factor) (by simp)))) fun _ => rescale ..) fun _ =>
    bind (mul ..) fun _ => bind (mul ..) fun _ => bind (mul ..) fun _ => mul ..
  · exact congrArg (fun c => [(_, c)]) (plain fun s => by simp only [Pattern.value, picked])
  · exact congrArg (fun c => [(_, c)]) (plain (inside _ _ rfl))
theorem mix (x y) : Same (Noise.Slots.mix x y) (Copy.mix x y) := by
  unfold Copy.mix Noise.Slots.mix
  refine bind (each fun i => write rfl fun _ _ => ?_) fun _ => bind (each fun _ =>
    mixsum ?_ fun _ => ite (apply ..) (pure _)) fun _ => bind (add ..) fun _ => bind (add ..) fun _ =>
    loop (fun _ _ => bind (apply ..) fun _ => bind (sub ..) fun _ => bind (add ..) fun _ => pure _) _
  · by_cases h : i.val % 5 = 0 <;> simp only [h, if_true, if_false, Line.steps]
  · simp only [List.map_ofFn, Function.comp_def, Constant.element]
theorem wires (T) : Same (Noise.Slots.wires T) (Copy.wires T) := by
  unfold Copy.wires Noise.Slots.wires
  exact bind (each fun _ => add ..) fun _ => bind (each fun _ => apply ..) fun _ => bind (each fun _ => apply ..) fun _ =>
    bind (add ..) fun _ => bind (add ..) fun _ => bind (add ..) fun _ => bind (add ..) fun _ => pure _
theorem nonce (t sign) : Same (Noise.Slots.nonce t sign) (Copy.nonce t sign) := by
  unfold Copy.nonce Noise.Slots.nonce; rw [gone_eq]
  exact bind (mix ..) fun _ => bind (mix ..) fun _ => each fun w =>
    bind (ptdot (congrArg (fun c => [(_, c)]) (plain (used w _))) zero.symm) fun _ => bind (rescale ..) fun _ =>
    ite (bind (add ..) fun _ => mul ..) (bind (sub ..) fun _ => mul ..)
theorem toCoefficients (z) : Same (Noise.Slots.toCoefficients z) (Copy.toCoefficients z) := by
  unfold Copy.toCoefficients Noise.Slots.toCoefficients
  exact bind (loop (fun _ _ => bind (apply ..) fun _ => pure _) _) fun _ =>
    bind (each fun _ => ptdot (by simp only [List.map_map, Function.comp_def, Constant.element]) zero.symm) fun _ =>
    bind (loop (fun _ _ => bind (apply ..) fun _ => add ..) _) fun _ =>
    bind (loop (fun _ _ => bind (apply ..) fun _ => add ..) _) fun _ => bind (apply ..) fun _ => add ..
theorem firsts (c) : ∀ l, Same (Noise.Slots.firsts c l) (Copy.firsts c l)
  | [] | [_] => pure _
  | _ :: b :: t => bind (firsts c (b :: t)) fun _ => bind (apply ..) fun _ => add ..
theorem heads (unit sign) : Same (Noise.Slots.heads unit sign) (Copy.heads unit sign) := by
  unfold Copy.heads Noise.Slots.heads
  refine bind (loop (fun _ _ => bind (apply ..) fun _ => bind (add ..) fun _ => pure _) _) fun _ => bind (firsts ..) fun _ =>
    bind (firsts ..) fun _ => bind (sub ..) fun _ => bind (apply ..) fun _ => bind (mul ..) fun _ => bind (rescale ..) fun _ =>
    bind (rescale ..) fun _ => bind (mul ..) fun _ => bind (mul ..) fun _ => each fun k => bind (ptdot ?_ zero.symm) fun _ => rescale ..
  rw [List.map_ofFn]
  exact congrArg _ (funext fun n => congrArg _ (plain (weighed k n _)))
theorem finish (x hot) : Same (Noise.Slots.finish x hot) (Copy.finish x hot) := by
  unfold Copy.finish Noise.Slots.finish
  exact bind (each fun _ => bind (write rfl fun _ _ => rfl) fun _ => rescale ..) fun _ => bind (raise _) fun _ => bind (add ..) fun _ =>
    bind (each fun _ => bind (ptdot rfl zero.symm) fun _ => bind (add ..) fun _ => toCoefficients _) fun _ =>
    bind (each fun _ => rescale ..) fun _ => bind (each fun _ => ite (mul ..) (mulSum ..)) fun _ =>
    bind (each fun _ => apply ..) fun _ => pure _
theorem sample : Same Noise.Slots.sample Copy.sample := by
  unfold Copy.sample Noise.Slots.sample
  exact bind inputs fun _ => bind (each fun _ => bind (cellWire ..) fun _ => liftTable ..) fun _ =>
    bind (each fun _ => bind (quarter _) fun _ => signPair _) fun _ => bind (onehot _) fun _ => bind (each fun _ => liftSign _) fun _ =>
    bind (wires _) fun _ => bind (nonce ..) fun _ => bind (heads ..) fun _ => bind (finish ..) fun _ => pure _
theorem reads : Reads lines ∧ results = Noise.Slots.outputs := by
  obtain ⟨l, a, b⟩ := sample.out 0
  rw [lines, results, b]
  exact ⟨fun C α => by simp only [List.append_nil, List.reverse_reverse]; exact a ⟨C, α⟩, rfl⟩
end Graupel.Trace.Same
