import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Program
import Rust.MoulinMajorityFull.Funs.PackedBlocks
open Moulin Moulin.Proof.Nonce
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Finset
open moulin_majority_full.program (Program)

theorem across_inner {c : Program} {m : Prog} (h : Is c m) {x : program.Wires} {vx : Wv} (hw : IsW c x vx)
    (hmade : m.Made vx) (cc bb aa : Usize) (hb : bb.val < 44) (ha : aa.val < 44) (hlen : vx.len = 44 * cc.val)
    (hx32 : vx.len < 2 ^ 32) (it : core.ops.range.Range Usize) (ws : alloc.vec.Vec program.Wire)
    (fs : alloc.vec.Vec field.Fp) (W : List ℕ) (K : List Fp) (h1 : it.start.val ≤ cc.val) (he : it.end = cc)
    (hb32 : W.length + cc.val < 2 ^ 32)
    (h3 : ws.val.map (·.val) = W ++ (List.range it.start.val).map fun i => vx.get m.lists (cc.val * bb.val + i))
    (h4 : (∀ z ∈ fs.val, FpOk z) ∧ fs.val.map fpOf = K ++ List.replicate it.start.val (Pal aa.val bb.val : Fp))
    (hk32 : K.length + cc.val < 2 ^ 32) :
    packed.blocks.across_units_loop0_loop0_loop0 it c x cc bb ws fs aa ⦃ r =>
      r.1.val.map (·.val) = W ++ (List.range cc.val).map (fun i => vx.get m.lists (cc.val * bb.val + i)) ∧
      (∀ z ∈ r.2.val, FpOk z) ∧ r.2.val.map fpOf = K ++ List.replicate cc.val (Pal aa.val bb.val : Fp) ⦄ := by
  unfold packed.blocks.across_units_loop0_loop0_loop0
  refine loop.spec_decr_nat (fun z => cc.val - z.1.start.val)
    (fun z => z.1.start.val ≤ cc.val ∧ z.1.end = cc ∧
      z.2.1.val.map (·.val) = W ++ (List.range z.1.start.val).map (fun i => vx.get m.lists (cc.val * bb.val + i)) ∧
      (∀ q ∈ z.2.2.val, FpOk q) ∧ z.2.2.val.map fpOf = K ++ List.replicate z.1.start.val (Pal aa.val bb.val : Fp))
    _ _ _ ?_ ⟨h1, he, h3, h4⟩
  rintro ⟨it', ws', fs'⟩ ⟨a1, a2, a3, a4, a5⟩
  unfold packed.blocks.across_units_loop0_loop0_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨i, it'', hq, hs, he'⟩
    subst hq
    simp only []
    have hic : it'.start.val < cc.val := by rw [a2] at hlt; exact hlt
    have hcb : cc.val * bb.val + it'.start.val < vx.len := by
      rw [hlen]; have : cc.val * bb.val + cc.val ≤ 44 * cc.val := by
        rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hwl : ws'.val.length = W.length + it'.start.val := by
      have := congrArg List.length a3; simpa using this
    have hfl : fs'.val.length = K.length + it'.start.val := by
      have := congrArg List.length a5; simpa using this
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with at_spec h hw hmade i2 (by rw [hi2, hi1]; exact hcb) as ⟨w, hw'⟩
    step as ⟨ws'', hws⟩
    step with pal_spec aa bb ha hb as ⟨p, hp⟩
    step with fp_from_i64_spec p as ⟨fp, hfp1, hfp2⟩
    step as ⟨fs'', hfs⟩
    refine ⟨by omega, by rw [he', a2], ?_, ?_, ?_, by omega⟩
    · rw [hws, hs, List.map_append, a3, List.range_succ, List.map_append, List.append_assoc]
      simp [hw', hi2, hi1]
    · intro q hq; rw [hfs] at hq; simp at hq; rcases hq with hq | rfl; exact a4 q hq; exact hfp1
    · rw [hfs, hs, List.map_append, a5, List.replicate_succ', List.append_assoc]
      simp [hfp2, hp]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨q, it'', hq, hr'⟩
    subst hq
    simp only [spec_ok]
    have : it'.start.val = cc.val := by rw [a2] at hlt; omega
    rw [this] at a3 a5
    exact ⟨a3, a4, a5⟩

theorem across_middle {c : Program} {m : Prog} (h : Is c m) {x : program.Wires} {vx : Wv} (hw : IsW c x vx)
    (hmade : m.Made vx) (cc bb : Usize) (hc0 : 0 < cc.val) (hb : bb.val < 44) (hlen : vx.len = 44 * cc.val)
    (hx32 : vx.len < 2 ^ 32) (it : core.ops.range.Range Usize) (ws : alloc.vec.Vec program.Wire)
    (fs : alloc.vec.Vec field.Fp) (h1 : it.start.val ≤ 44) (he : it.end.val = 44)
    (h3 : ws.val.map (·.val) = (List.range (it.start.val * cc.val)).map fun p => vx.get m.lists (cc.val * bb.val + p % cc.val))
    (h4 : (∀ z ∈ fs.val, FpOk z) ∧
      fs.val.map fpOf = (List.range (it.start.val * cc.val)).map fun p => (Pal (p / cc.val) bb.val : Fp)) :
    packed.blocks.across_units_loop0_loop0 it c x cc bb ws fs ⦃ r =>
      r.1.val.map (·.val) = (List.range (44 * cc.val)).map (fun p => vx.get m.lists (cc.val * bb.val + p % cc.val)) ∧
      (∀ z ∈ r.2.val, FpOk z) ∧ r.2.val.map fpOf = (List.range (44 * cc.val)).map fun p => (Pal (p / cc.val) bb.val : Fp) ⦄ := by
  unfold packed.blocks.across_units_loop0_loop0
  refine loop.spec_decr_nat (fun z => 44 - z.1.start.val)
    (fun z => z.1.start.val ≤ 44 ∧ z.1.end = it.end ∧
      z.2.1.val.map (·.val) = (List.range (z.1.start.val * cc.val)).map (fun p => vx.get m.lists (cc.val * bb.val + p % cc.val)) ∧
      (∀ q ∈ z.2.2.val, FpOk q) ∧
      z.2.2.val.map fpOf = (List.range (z.1.start.val * cc.val)).map fun p => (Pal (p / cc.val) bb.val : Fp))
    _ _ _ ?_ ⟨h1, rfl, h3, h4⟩
  rintro ⟨it', ws', fs'⟩ ⟨a1, a2, a3, a4, a5⟩
  unfold packed.blocks.across_units_loop0_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨a, it'', hq, hs, he'⟩
    subst hq
    simp only []
    have ha : it'.start.val < 44 := by rw [a2, he] at hlt; exact hlt
    have hac : it'.start.val * cc.val + cc.val ≤ 44 * cc.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha
    step with across_inner h hw hmade cc bb it'.start hb ha hlen hx32 { start := 0#usize, «end» := cc } ws' fs'
      ((List.range (it'.start.val * cc.val)).map fun p => vx.get m.lists (cc.val * bb.val + p % cc.val))
      ((List.range (it'.start.val * cc.val)).map fun p => (Pal (p / cc.val) bb.val : Fp))
      (Nat.zero_le _) rfl (by simp; omega) (by simpa using a3) ⟨a4, by simpa using a5⟩ (by simp; omega) as ⟨ws'', fs'', hr1, hr2, hr3⟩
    refine ⟨by omega, by rw [he', a2], ?_, hr2, ?_, by omega⟩
    · rw [hr1, hs, show (it'.start.val + 1) * cc.val = it'.start.val * cc.val + cc.val by ring, List.range_add,
        List.map_append, List.map_map]
      congr 1; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      simp only [Function.comp]; rw [Nat.mul_add_mod_of_lt hi]
    · rw [hr3, hs, show (it'.start.val + 1) * cc.val = it'.start.val * cc.val + cc.val by ring, List.range_add,
        List.map_append, List.map_map]
      congr 1
      symm; rw [List.eq_replicate_iff]
      refine ⟨by simp, fun y hy => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      rw [List.mem_range] at hi
      simp only [Function.comp]
      rw [show (it'.start.val * cc.val + i) / cc.val = it'.start.val by
        rw [Nat.mul_comm, Nat.mul_add_div hc0, Nat.div_eq_of_lt hi, Nat.add_zero]]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨q, it'', hq, hr'⟩
    subst hq
    simp only [spec_ok]
    have : it'.start.val = 44 := by rw [a2, he] at hlt; omega
    rw [this] at a3 a5
    exact ⟨a3, a4, a5⟩

def lb (m : Prog) (vx : Wv) (n b : ℕ) : List ℕ := (List.range (44 * n)).map fun p => vx.get m.lists (n * b + p % n)
def kb (n b : ℕ) : List Fp := (List.range (44 * n)).map fun p => (Pal (p / n) b : Fp)
def insModel (m : Prog) (n B : ℕ) : List (Wv × By) := (List.range B).map fun b =>
  (⟨m.lists.length + 44 * n * b, 44 * n, 1, 1⟩, .kept 1 (m.kept.length + if m.follows then 0 else 44 * n * b))
def AcrossInv (pts : Bool → ℕ → Fp) (c : Program) (m : Prog) (vx : Wv) (n B : ℕ) (c' : Program)
    (ins : alloc.vec.Vec (program.Wires × program.By)) : Prop :=
  ∃ m', Added pts c m c' m' (44 * n * B) ∧ m'.lists = m.lists ++ (List.range B).flatMap (lb m vx n) ∧
    m'.kept = (if m.follows then m.kept else m.kept ++ (List.range B).flatMap (kb n)) ∧
    List.Forall₂ (fun z y => IsW c' z.1 y.1 ∧ IsBy z.2 y.2) ins.val (insModel m n B)

theorem lb_length (m : Prog) (vx : Wv) (n b : ℕ) : (lb m vx n b).length = 44 * n := by simp [lb]
theorem kb_length (n b : ℕ) : (kb n b).length = 44 * n := by simp [kb]
theorem flat_length (m : Prog) (vx : Wv) (n B : ℕ) : ((List.range B).flatMap (lb m vx n)).length = 44 * n * B := by
  induction B with
  | zero => simp
  | succ B ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [lb_length]; ring
theorem flatk_length (n B : ℕ) : ((List.range B).flatMap (kb n)).length = 44 * n * B := by
  induction B with
  | zero => simp
  | succ B ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [kb_length]; ring
end Refine.MoulinMajorityFull.Packed
