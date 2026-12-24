import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Program
import Rust.MoulinMajorityFull.Funs.Key
open Moulin moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

def numCol (B w k j : ℕ) : Wv := ⟨B + j, k, w, 0⟩

theorem col_eq {B w k j : ℕ} (hj : j < w) : ((Wv.run B (w * k)).slice j (w * k)).every w = numCol B w k j := by
  simp only [Wv.slice, Wv.run, Wv.every, numCol, ne_eq, not_true_eq_false, if_false, one_mul]
  congr 1
  exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)

theorem numbers_loop_spec (c : program.Program) (width : Usize) {bits : program.Wires} {B k : ℕ}
    (hw : wv bits = Wv.run B (width.val * k)) (w0 : 0 < width.val) (w1 : width.val < 63) (k0 : 0 < k) (hB : B + width.val * k < 2 ^ 32)
    (s0 : alloc.vec.Vec (program.Wires × program.By)) (e0 : s0.val = []) :
    key.numbers_loop ⟨0#usize, width⟩ bits width s0 ⦃ s => List.Forall₂ (fun z y => IsW c z.1 y.1 ∧ IsBy z.2 y.2) s.val
      ((List.range width.val).map fun j => (numCol B width.val k j, By.num (2 ^ j))) ⦄ := by
  unfold key.numbers_loop
  refine span_loop _ (fun j (s : alloc.vec.Vec (program.Wires × program.By)) => List.Forall₂ (fun z y => IsW c z.1 y.1 ∧ IsBy z.2 y.2) s.val
      ((List.range j).map fun j => (numCol B width.val k j, By.num (2 ^ j)))) _ _ _ _ (by simp) (by simp [e0]) ?_ ?_
  · intro i it it' s _ hi e hs
    have := big
    unfold key.numbers_loop.body
    simp only [e, bind_tc_ok]
    have hv := isW_run c hw
    step with Wires.len_spec hv as ⟨l, hl⟩
    have wk : width.val ≤ width.val * k := Nat.le_mul_of_pos_right _ k0
    step with Wires.slice_spec hv ⟨i, l⟩ (by simp [hl, Wv.run]; omega) (by simp [hl, Wv.run]) (by simp [Wv.run]; omega) as ⟨w, hw1⟩
    step with Wires.every_spec hw1 (by simp [Wv.slice, Wv.run]) width w0 (by omega) (by simp [Wv.slice, Wv.run]; omega) as ⟨w2, hw2⟩
    rw [show l.val = width.val * k by simp [hl, Wv.run], col_eq hi] at hw2
    step as ⟨a, ha⟩
    have pa : a.val = 2 ^ i.val := by
      have lt : (2 : ℤ) ^ i.val < 2 ^ 63 := pow_lt_pow_right₀ (by norm_num) (by omega)
      have p : (0 : ℤ) < 2 ^ i.val := by positivity
      have s : I64.size = 2 ^ 64 := by simp [I64.size, I64.numBits]
      rw [ha, s, Int.shiftLeft_eq, one_mul]
      exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
    step as ⟨f, hf⟩
    rw [pa] at hf
    step with number_spec f (2 ^ i.val) (by simpa using hf) as ⟨b, hb⟩
    have ls : s.val.length = i.val := by simpa using hs.length_eq
    have ls' : s.val.length + 1 ≤ Usize.max := by omega
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', List.range_succ, List.map_append]
    exact List.rel_append hs (.cons ⟨hw2, hb⟩ .nil)
  · intro it it' s e hs
    unfold key.numbers_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

theorem sum_map_range (g : ℕ → Fp) (n : ℕ) : ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem numbers_spec (h : Is c m) (f : m.Fine pts) (width : Usize) {bits : program.Wires} {B k : ℕ} {b : Ys → ℕ → Fp}
    (hw : wv bits = Wv.run B (width.val * k)) (hb : Holds m bits (width.val * k) b) (w0 : 0 < width.val)
    (w1 : width.val < 63) (k0 : 0 < k) (fit : m.Fits k) :
    key.numbers c bits width ⦃ w c' => ∃ m', Added pts c m c' m' k ∧ wv w = Wv.run m.wires k ∧
      Holds m' w k (fun ys i => ∑ j ∈ Finset.range width.val, (2 : Fp) ^ j * b ys (width.val * i + j)) ∧ m'.kept = m.kept ⦄ := by
  unfold key.numbers
  have wk : width.val ≤ width.val * k := Nat.le_mul_of_pos_right _ k0
  have hm : B + width.val * k ≤ m.wires := by
    have := (hb.has.val (width.val * k - 1) (by omega)).1
    rw [hw] at this; simp [Wv.get, Wv.run] at this; omega
  have hw32 : m.wires < 2 ^ 32 - 1 := h.room.1.1
  step with numbers_loop_spec c width hw w0 w1 k0 (by omega) (alloc.vec.Vec.with_capacity (program.Wires × program.By) width)
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨s, hs⟩
  let l := (List.range width.val).map fun j => (numCol B width.val k j, By.num (2 ^ j))
  have hlen : (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len = k := by
    have e : List.range width.val = 0 :: (List.range (width.val - 1)).map (· + 1) := by
      rw [← List.range_succ_eq_map, Nat.sub_add_cancel w0]
    simp [l, e, numCol]
  have lenl : l.length = width.val := by simp [l]
  have made (j : ℕ) (hj : j < width.val) : m.Made (numCol B width.val k j) := fun i hi => by
    simp only [numCol] at hi
    simp only [Wv.get, numCol]
    have : width.val * i + j < width.val * k := by nlinarith
    simp; omega
  have hsl : (alloc.vec.Vec.deref s).val = s.val := by simp [alloc.vec.Vec.deref]
  have ls : s.val.length = width.val := by simpa using hs.length_eq
  step with lanes_spec h (alloc.vec.Vec.deref s) (by rw [hsl, ls]; omega) l (hsl ▸ hs)
    ⟨by simp [l]; omega, by rw [hlen]; unfold PreNode; have := fit.1; omega, fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      simp only [List.mem_range] at hj
      exact ⟨by rw [hlen]; rfl, made j hj, by simp [By.reads]⟩⟩
    (fun z hz s' f' e => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz; cases e) as ⟨w, c', hi, hw', he⟩
  have e1 : (m.lanes l).1 = Wv.run m.wires k := by simp only [Prog.lanes, Prog.node]; rw [hlen]
  have ww : wv w = Wv.run m.wires k := hw'.1.symm.trans e1
  refine ⟨(m.lanes l).2, ⟨hi, he, lanes_adds f hlen⟩, ww, ⟨by rw [ww]; rfl, ?_, ?_⟩, by simp [Prog.lanes, Prog.node]⟩
  · rw [ww, ← e1]
    refine (lanes_has m hlen).congr fun ys i hi' => ?_
    rw [← sum_map_range, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [List.mem_range] at hj
    have hv := (hb.has.val (width.val * i + j) (by nlinarith)).2 ys
    rw [hw] at hv
    simp only [Function.comp, By.lane, numCol, Wv.get, Wv.run, if_true] at hv ⊢
    rw [show B + j + width.val * i = B + 1 * (width.val * i + j) by ring, hv]
  · rw [ww, ← e1]
    refine lanes_ready fun z hz => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
    simp only [List.mem_range] at hj
    refine ⟨fun n => rfl, fun ⟨i, hi', e⟩ => hb.ready ⟨width.val * i + j, ?_, ?_⟩⟩
    · rw [hw]; simp only [numCol] at hi'; simp only [Wv.run]; nlinarith
    · rw [hw]; simp only [numCol, Wv.get, Wv.run] at e ⊢; rw [show B + 1 * (width.val * i + j) = B + j + width.val * i by ring]; simpa using e

end Refine.MoulinMajorityFull.Key
