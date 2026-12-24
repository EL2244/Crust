import Refine.GlazeSamples.Proof.Inner.Outer
import Refine.GlazeSamples.Proof.Vector
/-! # Vectors and inner products compute the text -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Outer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset Own Classical
open Glaze (Runs)
open GlazeLasting.Matrix (fold_all)
open MoulinUnaided.Ring (big)

def Ends (label : inner.Label) (rank n : ℕ) : Prop := (Vector.vector label n rank).isSome
theorem clone_two (a : Two) : (core.clone.CloneArray 4#usize core.clone.CloneU64).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a fun _ _ => rfl); exact e
theorem over_runs [Wide.Laws] [L : Vector.Laws] (w : Long) (label : inner.Label) (rank : Usize) (parts : Slice inner.Part) (h1 : 1 ≤ rank.val) (h2 : rank.val ≤ 39)
    (ne : parts.val ≠ []) (hs : Small (spans parts.val)) : Runs (inner.Vectors.over label rank parts) («public» (Vector.fields label) rank.val (spans parts.val))
      fun v V => IsPublic v rank.val (spans parts.val) V := by
  have nD := degree_val; have big' := w
  set V : ℕ → List ℕ := fun n => (Vector.vector label n rank.val).getD []
  have q2 : Q2 < 2 ^ 176 := by unfold Q2 GlazeLasting.Q; decide
  unfold inner.Vectors.over inner.Vectors.over_loop
  refine Runs.step (spec_mono (numbers_spec w parts hs) fun nums ⟨few, mem⟩ => ?_)
  refine Runs.step ?_; step as ⟨size, hz⟩
  rw [nD] at hz
  have : nums.val.length * size.val ≤ 2 ^ 42 * (256 * 39) := Nat.mul_le_mul few (by omega)
  refine Runs.step ?_; step as ⟨all, ha⟩
  rw [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ha
  obtain ⟨b, eb⟩ := batch_zero
  refine Runs.step (spec_mono (filled _ _ (clone_two _) _) fun hat eh => ?_)
  simp only [eb, bind_tc_ok]
  refine Runs.step (spec_mono (filled _ b rfl _) fun four e4 => ?_)
  have run := Runs.index_loop (fun (iter1, hat1, four1) => inner.Vectors.over_loop.body label rank nums size iter1 hat1 four1)
    (fun _ i => if Ends label rank.val nums.val[i]!.val then some () else none)
    (fun k (s : alloc.vec.Vec Two × alloc.vec.Vec inner.primes.Batch) _ => s.2.val.length = 256 ∧ s.1.val.length = nums.val.length * size.val ∧
      ∀ e < k, ∀ i < 256, ∀ u < rank.val, Paired 1 s.1.val[rank.val * (256 * e + i) + u]! (ntt (fun t => (((V nums.val[e]!.val)[256 * u + t]! : ℕ) : W)) i))
    (fun g _ => g.val.length = nums.val.length * size.val ∧ ∀ e < nums.val.length, ∀ i < 256, ∀ u < rank.val,
      Paired 1 g.val[rank.val * (256 * e + i) + u]! (ntt (fun t => (((V nums.val[e]!.val)[256 * u + t]! : ℕ) : W)) i))
    0#usize nums.len (hat, four) () (by simp) ⟨by rw [e4, List.length_replicate, nD], by rw [eh, List.length_replicate, ha], by simp⟩ ?_ ?_
  · rw [fold_all] at run
    have same : (∀ i ∈ List.range' (0#usize).val (nums.len.val - (0#usize).val), Ends label rank.val nums.val[i]!.val) ↔
        ∀ n, Serves (spans parts.val) n → (vector (Vector.fields label) n rank.val).isSome := by
      refine ⟨fun h n hn => ?_, fun h i hi => h _ ((mem _).1 ?_)⟩
      · obtain ⟨x, m, rfl⟩ := List.mem_map.1 ((mem n).2 hn)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
        have := h i (by simpa using hi)
        rwa [getElem!_pos nums.val i hi] at this
      · have hi : i < nums.val.length := by simpa using hi
        rw [getElem!_pos nums.val i hi]; exact List.mem_map_of_mem (List.getElem_mem hi)
    rw [«public»]
    split
    · rw [if_pos (same.2 ‹_›)] at run
      refine spec_bind run fun g ⟨lg, G⟩ => spec_bind (at_spec parts 0#usize (List.length_pos_iff.2 ne)) fun p ep => (spec_ok _).2 ⟨?_, fun ps xs m x hw hx => ?_⟩
      · obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil ne
        simp [ep, e, spans]
      · refine inner_spec w (v := ⟨rank, p, nums, g⟩) (V := V) ps xs ⟨⟨h1, h2⟩, few, hz ▸ lg, G⟩ (fun e _ j => ?_) hw.1 (fun y my => (mem _).2 (hw.2 y my)) hx
        dsimp only [V]
        cases z : Vector.vector label nums.val[e]!.val rank.val with
        | none => simp
        | some y =>
          by_cases c : j < y.length
          · rw [Option.getD_some, getElem!_pos y j c]; exact ((Vector.shaped _ _ _ y z).2 _ (List.getElem_mem c)).trans q2
          · rw [Option.getD_some, getElem!_neg y j c]; decide
    · rw [if_neg fun h => ‹¬ _› (same.1 h)] at run
      rw [show loop _ _ = _ from run]; exact bind_tc_div _
  · rintro i it it' ⟨g, f⟩ _ _ hi e ⟨I, J, K⟩
    have hi : i.val < nums.val.length := by simpa using hi
    dsimp only at I J K
    simp only [inner.Vectors.over_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine Runs.step (spec_mono (vec_at nums i hi) fun n en => ?_)
    have lt : n.val < 2 ^ 32 := by
      obtain ⟨p, m, -, b⟩ := (mem n.val).1 (by rw [en, getElem!_pos nums.val _ hi]; exact List.mem_map_of_mem (List.getElem_mem hi))
      have := hs.2.2 p m; omega
    have R := L.vector label n rank lt (by omega)
    rw [← en]
    cases z : Vector.vector label n.val rank.val with
    | none => rw [z] at R; rw [if_neg (by simp [Ends, z]), show label.vector n rank = _ from R]; exact bind_tc_div _
    | some y =>
      rw [z] at R
      rw [if_pos (by simp [Ends, z])]
      have ly := (Vector.shaped _ _ _ y z).1
      refine spec_bind R fun va hva => ?_
      have lv : va.val.length = 256 * rank.val := by rw [← ly]; simpa using congrArg List.length hva
      have ev (j : ℕ) : big va.val[j]! = (y[j]! : ℕ) := by
        by_cases c : j < y.length
        · have := congrArg (·[j]!) hva
          simpa [c, lv, ← ly] using this
        · rw [getElem!_neg y j c, getElem!_neg va.val j (by omega)]; decide
      have : size.val * (i.val + 1) ≤ size.val * nums.val.length := Nat.mul_le_mul_left _ hi
      rw [Nat.mul_comm _ nums.val.length] at this
      have : size.val * i.val ≤ size.val * (i.val + 1) := Nat.mul_le_mul_left _ (by omega)
      step as ⟨i1, q1⟩; step as ⟨i2, q2⟩; step as ⟨i3, q3⟩
      rw [q2, Nat.mul_succ] at q3
      rw [Nat.mul_succ] at *
      refine spec_bind (vec_range_mut g i1 i3 (by omega) (by omega)) fun ⟨s, back⟩ ⟨⟨c1, _⟩, c3⟩ => ?_
      refine spec_bind (spread_spec w _ rank _ s h2 (by rwa [deref_val]) (fun v m => ?_) I (by omega)) fun ⟨f', s'⟩ ⟨r1, r2, r3⟩ => ?_
      · rw [deref_val] at m
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
        rw [← getElem!_pos va.val j hj, ev]; positivity
      · obtain ⟨p, p'⟩ := c3 s' (by rw [show s'.val.length = _ from r2]; omega)
        refine (spec_ok _).2 ⟨_, rfl, r1, p.trans J, fun e he j hj u hu => ?_⟩
        dsimp only at *
        have lt := place_lt hj hu
        have ex : rank.val * (256 * e + j) + u = size.val * e + (rank.val * j + u) := by rw [hz]; ring
        rw [p', ex]
        by_cases c : e = i.val
        · rw [c, if_pos (by omega), q1, Nat.add_sub_cancel_left, ← en]
          simpa only [V, z, Option.getD_some, deref_val, ev, Int.cast_natCast] using r3 j hj u hu hu
        · have : size.val * (e + 1) ≤ size.val * i.val := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_succ] at this
          rw [if_neg (by omega), ← ex]; exact K e (by omega) j hj u hu
  · rintro it it' ⟨g, f⟩ _ e ⟨-, J, K⟩
    simp only [inner.Vectors.over_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J, by simpa using K⟩

end Refine.GlazeSamples.Inner.Outer

theorem Refine.GlazeSamples.Inner.claim : Refine.GlazeSamples.Inner.Claim := fun w _ _ =>
  ⟨Outer.over_runs w.max, fun label rank first count h1 h2 hs =>
    by simpa [glaze_lasting_samples.inner.Vectors.new, Aeneas.Std.lift, spans] using Outer.over_runs w.max label rank (Aeneas.Std.Array.make 1#usize [⟨first, count⟩]).to_slice h1 h2 (by simp) (by simpa [spans] using hs),
    fun h => (Aeneas.Std.WP.spec_ok _).2 h.1⟩
