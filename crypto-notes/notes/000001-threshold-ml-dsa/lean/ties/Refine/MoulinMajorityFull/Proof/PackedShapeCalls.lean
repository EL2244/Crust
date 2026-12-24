import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.AbsQuorum
import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.CodeStd
import Refine.MoulinMajorityFull.Proof.PackedShapeIs
import Refine.MoulinMajorityFull.Proof.PackedShapeTurn
import Rust.MoulinMajorityFull.Funs.PackedShape
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.shape moulin_majority_full.packed.shape.Shape.impl
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority Finset
variable {G : Setup} {t : MoulinMajority.Task G}

theorem sPts_length (t : MoulinMajority.Task G) : (sPts t).length = #t.parties := by simp [sPts, holders]
theorem signersSort (t : MoulinMajority.Task G) : holders t true = t.partyList.take #t.signers := by
  have all : t.signers = t.parties → holders t true = t.partyList.take #t.signers := fun e => by
    rw [holders, if_pos rfl, e, List.take_of_length_le (by simp [Task.partyList])]; rfl
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> try exact all rfl
  have nd := (Finset.sort_nodup (s := S) (r := (· ≤ ·))).sublist (List.take_sublist w _)
  refine ((List.toFinset_sort _ nd).2 ((Finset.pairwise_sort (s := S) (r := (· ≤ ·))).sublist (List.take_sublist _ _))).trans ?_
  rw [show #(Task.batch S key ⟨K, k + 1, w⟩).signers = _ from List.toFinset_card_of_nodup nd, List.length_take, ← List.take_take]
  exact congrArg _ List.take_length.symm
theorem wPts_eq (t : MoulinMajority.Task G) : wPts t = (sPts t).take #t.signers := by
  rw [wPts, sPts, signersSort, List.map_take]; rfl

@[step] theorem shape_of_spec {c : quorum.Quorum} (h : QuorumIs c t) (hk : t.slots ≠ 0) : packed.shape.Shape.of c ⦃ s => ShapeIs s t ⦄ := by
  unfold packed.shape.Shape.of
  simp only [Code.vec_clone, bind_tc_ok, spec_ok]
  refine ⟨?_, h.f, ?_, h.w⟩
  · rw [h.old]; rfl
  · rw [h.k, if_neg hk]

variable {s : packed.shape.Shape}
theorem shape_parties_length (h : ShapeIs s t) : s.parties.val.length = #t.parties := by
  rw [← sPts_length, sPts, ← h.parties, List.length_map]

@[step] theorem shape_m_spec (h : ShapeIs s t) : s.m ⦃ r => r.val = #t.parties ⦄ := by
  unfold packed.shape.Shape.m; simp [shape_parties_length h]
@[step] theorem shape_f_spec (h : ShapeIs s t) : packed.shape.Shape.impl.f s ⦃ r => r.val = t.f ⦄ := by
  unfold packed.shape.Shape.impl.f; simp [h.f]
@[step] theorem shape_k_spec (h : ShapeIs s t) : packed.shape.Shape.impl.k s ⦃ r => r.val = t.slots ⦄ := by
  unfold packed.shape.Shape.impl.k; simp [h.k]
@[step] theorem shape_parties_spec (h : ShapeIs s t) : parties s ⦃ r => r.val.map (·.val) = sPts t ⦄ := by
  unfold parties; simp only [spec_ok, Code.deref_val]; exact h.parties
@[step] theorem shape_keeps_spec (h : ShapeIs s t) (p : Usize) : s.keeps p ⦃ b => b = decide (p.val < #t.signers) ⦄ := by
  unfold packed.shape.Shape.keeps; simp [h.w]
@[step] theorem shape_signers_spec (h : ShapeIs s t) (hw : #t.signers ≤ #t.parties) :
    s.signers ⦃ r => r.val.map (·.val) = wPts t ⦄ := by
  unfold Shape.signers
  have hl := shape_parties_length h
  have hw' : s.w.val ≤ s.parties.length := by simp only [Code.nums]; rw [h.w, hl]; exact hw
  step as ⟨r, e, _⟩
  rw [e, List.slice, List.drop_zero, Nat.sub_zero, List.map_take, h.parties, h.w, wPts_eq]
  rfl

@[step] theorem is_zero_party_spec (count f place g : Usize) (hc : 0 < count.val)
    (hb : place.val + count.val ≤ Usize.max) :
    is_zero_party count f place g ⦃ b => b = decide (turnPlace count.val place.val g.val < f.val) ⦄ := by
  unfold is_zero_party
  have hr := Nat.mod_lt g.val hc
  step*
  unfold turnPlace
  rw [decide_eq_decide]
  simp_all

@[step] theorem packs_spec (m f tt k w : Usize) (hb : 2 * (f.val + k.val) + 1 ≤ Usize.max) :
    packed.shape.packs m f tt k w ⦃ b => b = decide (2 ≤ k.val ∧ 2 * (f.val + k.val - 1) + 1 ≤ m.val ∧ tt.val ≤ w.val ∧ w.val ≤ m.val) ⦄ := by
  unfold packed.shape.packs
  split
  · step*
  · simp_all

open Refine.MoulinMajorityFull.Turns in
@[step] theorem zero_parties_spec (seats : Slice U8) (f g : Usize) (hn : 0 < seats.val.length) (hf : f.val ≤ seats.val.length)
    (hb : g.val + f.val ≤ Usize.max) :
    zero_parties seats f g ⦃ r => r.val = (seats.val.rotate g.val).take f.val ⦄ := by
  unfold zero_parties zero_parties_loop
  refine span_loop _ (fun j (v : alloc.vec.Vec U8) => v.val = (seats.val.rotate g.val).take j) _ _ _ _ (by simp)
    (by simp [Code.with_capacity_val]) ?_ ?_
  · intro j it it' v hj e I
    simp only [zero_parties_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    have hj' : j.val < (seats.val.rotate g.val).length := by rw [List.length_rotate]; omega
    simp only [out1_post, I, List.take_add_one, List.getElem?_eq_getElem hj', List.getElem_rotate, Option.toList_some]
    simp_all [Nat.add_comm]
  · intro it it' v e I
    simp only [zero_parties_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

open Refine.MoulinMajorityFull.Turns in
@[step] theorem given_count_spec (count f place total : Usize) (hc : 0 < count.val) (hf : f.val ≤ count.val)
    (hp : place.val < count.val) (hb : place.val + count.val ≤ Usize.max) :
    packed.shape.given_count count f place total ⦃ r =>
      r.val = (List.range total.val).countP (fun g => decide (f.val ≤ turnPlace count.val place.val g)) ⦄ := by
  unfold packed.shape.given_count packed.shape.given_count_loop
  have hm : total.val / count.val * (count.val - f.val) ≤ total.val := by
    calc total.val / count.val * (count.val - f.val) ≤ total.val / count.val * count.val := Nat.mul_le_mul_left _ (by omega)
      _ ≤ total.val := Nat.div_mul_le_self _ _
  step*
  rw [count_turns hp]
  have hr := Nat.mod_lt total.val hc
  refine span_loop _ (fun g (o : Usize) => o.val = total.val / count.val * (count.val - f.val) +
    (List.range g).countP (fun g => decide (f.val ≤ turnPlace count.val place.val g))) _ _ _ _ (by simp) (by simp_all) ?_ ?_
  · intro g it it' o hg e I
    simp only [packed.shape.given_count_loop.body, e, bind_tc_ok]
    step with is_zero_party_spec count f place g hc hb as ⟨b, hb'⟩
    have hcnt : (List.range g.val).countP (fun g => decide (f.val ≤ turnPlace count.val place.val g)) ≤ g.val :=
      List.countP_le_length.trans (by simp)
    have htot : total.val / count.val * (count.val - f.val) + total.val % count.val ≤ total.val := by
      have := Nat.div_add_mod total.val count.val
      have : total.val / count.val * (count.val - f.val) ≤ total.val / count.val * count.val := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm count.val] at *; omega
    split
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [I, List.range_succ, List.countP_append]; simp_all
    · step*
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.countP_append]; simp_all; omega
  · intro it it' o e I
    simp only [packed.shape.given_count_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
end Refine.MoulinMajorityFull.Packed
