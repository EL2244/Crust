import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.KeyMakingVecSq
import Refine.MoulinMajorityFull.Proof.Program
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

def slotWire (lists : List ℕ) (v : Wv) (mirrored : Bool) (j : ℕ) : ℕ := v.get lists (256 * (j % 11) + slotOf mirrored (j / 11))

theorem by_slot_inner_spec (h : Is c m) {w : program.Wires} {v : Wv} (hv : IsW c w v) (hm : m.Made v) (hl : v.len = 2816)
    (mirrored : Bool) (k : ℕ) (hk : k < 128) (slot : Usize) (hs : slot.val = slotOf mirrored k)
    (all : alloc.vec.Vec program.Wire) (ha : all.val.map (·.val) = (List.range (11 * k)).map (slotWire m.lists v mirrored)) :
    key.by_slot_loop0_loop0 ⟨0#usize, 11#usize⟩ c w all slot ⦃ all' =>
      all'.val.map (·.val) = (List.range (11 * k + 11)).map (slotWire m.lists v mirrored) ⦄ := by
  unfold key.by_slot_loop0_loop0
  have := big
  have s255 : slot.val ≤ 255 := by rw [hs]; unfold slotOf; split <;> omega
  refine span_loop _ (fun b (a : alloc.vec.Vec program.Wire) => a.val.map (·.val) = (List.range (11 * k + b)).map (slotWire m.lists v mirrored))
    _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · intro b it it' a _ hb e ha'
    have hb' : b.val < 11 := by simpa using hb
    unfold key.by_slot_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with at_spec h hv hm i1 (by rw [hi1, hi, hl]; omega) as ⟨x, hx⟩
    have la : a.val.length = 11 * k + b.val := by simpa using congrArg List.length ha'
    have la' : a.val.length + 1 ≤ Usize.max := by omega
    step as ⟨a', ha''⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha'', List.map_append, ha', ← Nat.add_assoc, List.range_succ, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, hx, hi1, hi, slotWire, List.cons.injEq, and_true]
    congr 2
    · omega
    · rw [show (11 * k + b.val) / 11 = k by omega, hs]
  · intro it it' a e ha'
    unfold key.by_slot_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ha'⟩

theorem by_slot_outer_spec (h : Is c m) {w : program.Wires} {v : Wv} (hv : IsW c w v) (hm : m.Made v) (hl : v.len = 2816)
    (mirrored : Bool) (all : alloc.vec.Vec program.Wire) (ha : all.val = []) :
    key.by_slot_loop0 ⟨0#usize, key.GRAM⟩ c w mirrored all ⦃ all' =>
      all'.val.map (·.val) = (List.range 1408).map (slotWire m.lists v mirrored) ⦄ := by
  unfold key.by_slot_loop0
  have := big
  have hg : key.GRAM.val = 128 := by simp [key.GRAM]
  refine span_loop _ (fun K (a : alloc.vec.Vec program.Wire) => a.val.map (·.val) = (List.range (11 * K)).map (slotWire m.lists v mirrored))
    _ _ _ _ (by simp) (by simp [ha]) ?_ ?_
  · intro k it it' a _ hk e ha'
    have hk' : k.val < 128 := by rw [hg] at hk; exact hk
    unfold key.by_slot_loop0.body
    simp only [e, bind_tc_ok]
    have tail (slot : Usize) (hs : slot.val = slotOf mirrored k.val) :
        (do
          let i ← key.S
          let i1 ← i / 256#usize
          let all1 ← key.by_slot_loop0_loop0 { start := 0#usize, «end» := i1 } c w a slot
          (ok (cont (it', all1)) : Result (ControlFlow (Span × alloc.vec.Vec program.Wire) (alloc.vec.Vec program.Wire))))
            ⦃ r => ∃ s', r = cont (it', s') ∧
            List.map (fun x => x.val) s'.val = List.map (slotWire m.lists v mirrored) (List.range (11 * (k.val + 1))) ⦄ := by
      step with S_spec as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have e11 : i1 = 11#usize := UScalar.eq_of_val_eq (by rw [hi1, hi]; rfl)
      rw [e11]
      step with by_slot_inner_spec h hv hm hl mirrored k.val hk' slot hs a ha' as ⟨a', ha''⟩
      exact ⟨_, rfl, by rw [ha'', Nat.mul_succ]⟩
    try dsimp only
    split
    · next hm' =>
      step as ⟨slot, hslot⟩
      exact tail slot (by rw [hslot]; simp [slotOf, hm'])
    · next hm' =>
      simp only [bind_tc_ok]
      exact tail k (by simp [slotOf, hm'])
  · intro it it' a e ha'
    unfold key.by_slot_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ha', hg]⟩

theorem by_slot_spec (h : Is c m) (f : m.Fine pts) {w : program.Wires} {v : Wv} {x : Ys → ℕ → Fp} (hv : IsW c w v)
    (hx : m.Has v 2816 x) (hr : ¬ m.Waits v) (mirrored : Bool) (fit : m.Fits 1408) :
    key.by_slot c w mirrored ⦃ r c' => ∃ m', Added pts c m c' m' 1408 ∧ IsW c' r (wv r) ∧
      m'.Has (wv r) 1408 (fun ys j => x ys (256 * (j % 11) + slotOf mirrored (j / 11))) ∧ ¬ m'.Waits (wv r) ⦄ := by
  unfold key.by_slot
  have hl := hx.len
  have hm := hx.made
  have := big
  have idx (j : ℕ) (hj : j < 1408) : 256 * (j % 11) + slotOf mirrored (j / 11) < 2816 := by
    have : j / 11 < 128 := by omega
    unfold slotOf; split <;> omega
  step with S_spec as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hg : key.GRAM.val = 128 := by simp [key.GRAM]
  have : key.GRAM.val * i1.val ≤ Usize.max := by rw [hg, hi1, hi]; omega
  step as ⟨i2, hi2⟩
  step with by_slot_outer_spec h hv hm hl mirrored (alloc.vec.Vec.with_capacity program.Wire i2)
    (by simp [alloc.vec.Vec.with_capacity]) as ⟨a, ha⟩
  have hsl : (alloc.vec.Vec.deref a).val.map (·.val) = (List.range 1408).map (slotWire m.lists v mirrored) := by
    simpa [alloc.vec.Vec.deref] using ha
  step with list_spec h (alloc.vec.Vec.deref a) (by rw [hsl]; unfold PreList; have := fit.2; simp; omega) as ⟨r, c', hi', hr', he⟩
  rw [hsl] at hi' hr'
  have wr : wv r = (m.list ((List.range 1408).map (slotWire m.lists v mirrored))).1 := hr'.1.symm
  refine ⟨_, ⟨hi', he, by simpa using list_adds f ((List.range 1408).map (slotWire m.lists v mirrored))⟩, wr ▸ hr', ?_, ?_⟩
  · rw [wr]
    refine list_has (by simp) fun j hj => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simpa [slotWire] using hx.val _ (hl ▸ idx j hj)
  · rw [wr]
    refine list_ready fun z hz => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
    simp only [List.mem_range] at hj
    by_contra q
    exact hr ⟨_, hl ▸ idx j hj, by simpa [slotWire] using q⟩

end Refine.MoulinMajorityFull.Key
