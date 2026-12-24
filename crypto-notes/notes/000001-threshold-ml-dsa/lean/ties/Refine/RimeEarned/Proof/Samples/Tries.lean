import Refine.RimeEarned.Proof.Samples.Read
import Refine.RimeEarned.Proof.Spectrum
import Refine.RimeEarned.Proof.Fit
import Refine.RimeEarned.Proof.Frame
/-! # The tries of a sample -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Samples
open Basics Drawn
theorem branch_some {α : Type} (a : α) : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some a) = ok (.Continue a) := rfl
theorem branch_none {α : Type} : core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option α) = ok (.Break none) := rfl
theorem residual_none {α : Type} :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual α none = ok none := rfl
/-- u holds c' and its autocorrelation. -/
def Found (ρ : Row) (u : spectrum.Sparse × Array I32 128#usize) (z : R) : Prop :=
  (IsSparse u.1 z ∧ u.1.len.val = ρ.P.tau - 1) ∧ IntsAre' 128 u.2.val (auto z)
variable {t : spectrum.Tables}
theorem passing_spec (h : IsRow x ρ) (ht : spectrum.Tables.new = ok t) (b : Array U8 136#usize) :
    samples.passing x t b ⦃ (Option.Rel (Found ρ) · (passing ρ (bytes b.val))) ⦄ := by
  have := h.sizes.shape
  unfold samples.passing passing
  refine spec_bind (row_terms_spec h) fun n en => spec_bind (terms_spec b n (by omega)) fun o ho => ?_
  rw [en] at ho
  generalize terms _ (bytes b.val) = w at ho
  rcases ho with ⟨hz, hc⟩ | _
  · have hb := hz.ball (by omega)
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (of_signs_spec _ hb hc) fun c hc => spec_bind (sparse_auto_spec hc) fun au hau =>
      spec_bind (flat_spec h hb au hau) fun p hp => ?_
    rw [Option.filter_some]
    split
    · next q =>
      refine spec_bind (sparse_spectrum_spec hc ht) fun sp hsp => spec_bind (peak_spec h sp hsp) fun p' hp' => ?_
      split
      · next q' => rw [spec_ok, if_pos (decide_eq_true ⟨hp.1 q, hp'.1 q'⟩)]; exact .some ⟨⟨hc, hc.len.2.symm.trans hz.2⟩, hau⟩
      · next q' => rw [spec_ok, if_neg fun d => q' (hp'.2 (of_decide_eq_true d).2)]; exact .none
    · next q => rw [spec_ok, if_neg fun d => q (hp.2 (of_decide_eq_true d).1)]; exact .none
  · simp only [branch_none, bind_tc_ok, residual_none, spec_ok]; exact .none
theorem tries_val : samples.TRIES.val = 8 := by unfold samples.TRIES; rfl
theorem attempt_spec (C : Laws φ) (h : IsRow x ρ) (ht : spectrum.Tables.new = ok t) (key label) (s r : U32) (hs : s.val < 2 ^ 20)
    (hr : r.val < 256) : samples.attempt x t key label s r
      ⦃ (Option.Rel (Found ρ) · (passing ρ (φ.block (bytes key.val) 19 (256 * s.val + r.val) (bytes label.val)))) ⦄ := by
  have et := tries_val
  unfold samples.attempt
  step as ⟨i, hi⟩
  have hi : i.val = 256 * s.val := by
    rw [hi, et, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]; omega
  step as ⟨f, c1⟩
  rw [hi] at c1
  simp only [lift, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  generalize Array.repeat 1#usize (Array.repeat 136#usize 0#u8) = z
  have lz : z.to_slice.length = 1 := by simp
  refine spec_bind (C.f key frame.AGAIN f label z.to_slice (by omega) (by omega)) fun o ho => ?_
  rw [lz, c1, show frame.AGAIN.val = 19 by unfold frame.AGAIN; rfl] at ho
  have lo : o.val.length = 1 := by simpa using congrArg List.length ho
  step
  refine spec_bind (array_index _ 0#usize (by simp)) fun a ha => ?_
  rw [Array.from_slice_val _ _ lo] at ha
  have e : bytes a.val = φ.block (bytes key.val) 19 (256 * s.val + r.val) (bytes label.val) := by
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 lo
    rw [hw] at ha ho
    rw [ha]; simpa using ho
  exact e ▸ passing_spec h ht a
theorem sample_loop_spec (C : Laws φ) (h : IsRow x ρ) (ht : spectrum.Tables.new = ok t) (key label) (s : U32) (hs : s.val < 2 ^ 20) :
    samples.sample_loop x t key label s none 0#u32
      ⦃ (Option.Rel (Found ρ) · (tried φ ρ (bytes key.val) (bytes label.val) s.val 256)) ⦄ := by
  have et := tries_val
  unfold samples.sample_loop
  refine loop.spec_decr_nat (fun y : Option (spectrum.Sparse × Array I32 128#usize) × U32 => 256 - y.2.val) (fun y => y.2.val ≤ 256 ∧
    Option.Rel (Found ρ) y.1 (tried φ ρ (bytes key.val) (bytes label.val) s.val y.2.val)) _ _ _ ?_ ⟨by simp, .none⟩
  rintro ⟨y, r⟩ ⟨h1, h3⟩
  dsimp only at h1 h3
  unfold samples.sample_loop.body
  generalize e : tried φ ρ (bytes key.val) (bytes label.val) s.val r.val = w at h3
  rcases h3 with h3 | _
  · rw [tried_stays _ _ _ _ _ e h1]
    exact (spec_ok _).2 (.some h3)
  · show (1#u32 <<< samples.TRIES >>= _) ⦃ _ ⦄
    step as ⟨i, hi⟩
    have hi : i.val = 256 := by rw [hi, et]; simp [U32.size, U32.numBits]
    split
    · next c =>
      have c : r.val < 256 := hi ▸ c
      refine spec_bind (attempt_spec C h ht key label s r hs c) fun u hu => ?_
      step as ⟨r1, h4⟩
      exact ⟨by omega, by rw [h4, tried_succ, e]; exact hu, by omega⟩
    · next c =>
      have c : ¬ r.val < 256 := hi ▸ c
      rw [show 256 = r.val by omega, e]
      exact (spec_ok _).2 .none
theorem sample_spec (C : Laws φ) (h : IsRow x ρ) (ht : spectrum.Tables.new = ok t) (key label) (s : U32) (hs : s.val < 2 ^ 20)
    (v : Slice (Array U8 136#usize)) (hv : v.val.length = 3 ∧
      ∀ k < 3, bytes (v.val[k]!).val = φ.block (bytes key.val) 16 (3 * s.val + k) (bytes label.val)) :
    samples.sample x t key label s v ⦃ (Option.Rel (IsSample ρ) · (placed φ ρ (bytes key.val) (bytes label.val) s.val)) ⦄ := by
  unfold samples.sample placed
  refine spec_bind (sample_loop_spec C h ht key label s hs) fun u hu => ?_
  generalize tried φ ρ _ _ s.val 256 = w at hu
  rcases hu with @⟨⟨c, au⟩, z, hu⟩ | _
  · simp only [branch_some, bind_tc_ok]
    refine spec_bind (read_sets_spec h v hv.1) fun p hp => ?_
    rw [List.flatMap_congr fun k hk => hv.2 k (List.mem_range.1 hk)] at hp
    rw [Option.bind_some]
    generalize sets ρ _ = I at hp
    rcases hp with hp | _
    · simp only [branch_some, bind_tc_ok, spec_ok]; exact .some ⟨hu.1, hu.2, hp⟩
    · simp only [branch_none, bind_tc_ok, residual_none, spec_ok]; exact .none
  · simp only [branch_none, bind_tc_ok, residual_none, spec_ok]; exact .none
theorem batch_loop_spec (C : Laws φ) (h : IsRow x ρ) (ht : spectrum.Tables.new = ok t) (key label) (first : U32) (n : Usize)
    (hc : n.val ≤ 64 ∧ first.val + n.val ≤ 2 ^ 20) (v : alloc.vec.Vec (Array U8 136#usize)) (hv : v.val.length = 3 * n.val ∧
      ∀ k < 3 * n.val, bytes (v.val[k]!).val = φ.block (bytes key.val) 16 (3 * first.val + k) (bytes label.val)) :
    samples.batch_loop ⟨0#usize, n⟩ x t key label first v (alloc.vec.Vec.with_capacity samples.Sample n) 0#u64 ⦃ r =>
      ∃ ys, List.Forall₂ (IsSample ρ) r.1.val ys ∧ ys.length + r.2.val = n.val ∧ ∀ P : R × List ℕ → Prop,
        #{k ∈ range n.val | ∀ y ∈ placed φ ρ (bytes key.val) (bytes label.val) (first.val + k), P y} = r.2.val + ys.countP (P ·) ⦄ := by
  have := usize_big
  unfold samples.batch_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec samples.Sample × U64) => ∃ ys, List.Forall₂ (IsSample ρ) r.1.val ys ∧
    ys.length + r.2.val = j ∧ ∀ P : R × List ℕ → Prop,
      #{k ∈ range j | ∀ y ∈ placed φ ρ (bytes key.val) (bytes label.val) (first.val + k), P y} = r.2.val + ys.countP (P ·))
    _ _ _ _ (by simp) ⟨[], by simp, rfl, fun P => by rw [card_filter]; rfl⟩ ?_ ?_
  · rintro j it it' ⟨out, short⟩ hj e ⟨ys, p1, p2, p3⟩
    have hj : j.val < n.val := hj
    dsimp only at p1 p2 p3
    have lo := p1.length_eq
    unfold samples.batch_loop.body
    simp only [e, bind_tc_ok, lift]
    have c1 : (UScalar.cast .U32 j).val = j.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
    step as ⟨s, hs⟩
    have hs : s.val = first.val + j.val := hs.trans (congrArg _ c1)
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, d⟩ v.slice (by show a.val ≤ d.val; omega)
      (by show d.val ≤ v.val.length; omega)) fun w ⟨e1, e2⟩ => ?_
    have e1 : w.val = List.slice a.val d.val v.val := e1
    refine spec_bind (sample_spec C h ht key label s (by omega) w
      ⟨by have : w.val.length = d.val - a.val := e2; omega, fun k hk => ?_⟩) fun o ho => ?_
    · rw [e1, get_slice _ _ _ (by omega), hv.2 _ (by omega), hs, ha, mul_add, add_assoc]
    rw [hs] at ho
    simp only [card_filter, sum_range_succ] at p3 ⊢
    generalize placed φ ρ _ _ (first.val + j.val) = y at ho
    rcases ho with @⟨u, y, hu⟩ | _
    · step as ⟨out1, h5⟩
      refine ⟨_, rfl, ys ++ [y], ?_, by simp; omega, fun P => ?_⟩
      · dsimp only; rw [h5]; exact List.rel_append p1 (.cons hu .nil)
      · rw [p3 P, List.countP_append, List.countP_singleton, add_assoc]; simp
    · step as ⟨short1, h5⟩
      refine ⟨_, rfl, ys, p1, by dsimp only; omega, fun P => ?_⟩
      rw [p3 P, if_pos (by simp)]; dsimp only; omega
  · rintro it it' ⟨out, short⟩ e h
    unfold samples.batch_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem batch_spec (C : Laws φ) (h : IsRow x ρ) (ht : spectrum.Tables.new = ok t) (key label) (first : U64) (count : Usize)
    (hc : count.val ≤ 64 - first.val % 64) : samples.batch x t key label first count ⦃ found short =>
      ∃ ys, List.Forall₂ (IsSample ρ) found.val ys ∧ ys.length + short.val = count.val ∧ ∀ P : R × List ℕ → Prop,
        #{k ∈ range count.val | ∀ y ∈ sample φ ρ (bytes key.val) (bytes label.val) (first.val + k), P y} = short.val + ys.countP (P ·) ⦄ := by
  have := usize_big
  have ep : samples.PART.val = 20 := by unfold samples.PART; rfl
  unfold samples.batch
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (h_spec _ "part" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  step as ⟨i, hi⟩
  rw [ep, Nat.shiftRight_eq_div_pow] at hi
  refine spec_bind (part_spec h1 _ (by simp [l1]; omega)) fun f2 ⟨h2, _⟩ => spec_bind (public_spec C h2 _) fun lb elb => ?_
  have elb : bytes lb.val = φ.H "part" [bytes label.val, le 8 (first.val / 2 ^ 20)] := by
    rw [elb, ← hi, ← u64_to_le]; simp [Head.hash]
  step as ⟨i1, hi1⟩
  have hi1 : i1.val = 2 ^ 20 := by rw [hi1, ep]; simp [U64.size, U64.numBits]
  step as ⟨i2, hi2⟩
  rw [hi1] at hi2
  have c1 : (UScalar.cast .U32 i2).val = i2.val := cast_val _ i2 (show _ < 2 ^ 32 by omega)
  generalize UScalar.cast .U32 i2 = f at c1
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (array_clone _)) fun z ⟨_, hz⟩ => ?_
  step as ⟨st, hst⟩
  have lz : z.slice.length = 3 * count.val := hn ▸ hz
  refine spec_bind (C.f key frame.CHECK st lb z.slice (by omega) (by omega)) fun o ho => ?_
  rw [lz, hst, show frame.CHECK.val = 16 by unfold frame.CHECK; rfl] at ho
  have lo : o.val.length = 3 * count.val := by simpa using congrArg List.length ho
  have eo (k) (hk : k < 3 * count.val) : bytes (o.val[k]!).val = φ.block (bytes key.val) 16 (3 * f.val + k) (bytes lb.val) := by
    have := congrArg (·[k]?) ho
    simp only [List.getElem?_map, List.getElem?_range hk, List.getElem?_eq_getElem (lo ▸ hk : k < o.val.length), Option.map_some,
      Option.some.injEq] at this
    rw [getElem!_pos o.val k (lo ▸ hk), this]
  step
  refine spec_mono (batch_loop_spec C h ht key lb f count (by omega) _ ⟨lo, eo⟩) fun ⟨_, _⟩ ⟨ys, p1, p2, p3⟩ => ⟨ys, p1, p2, fun P => ?_⟩
  refine .trans (congrArg card (filter_congr fun k hk => ?_)) (p3 P)
  have := mem_range.1 hk
  rw [sample_eq, elb, show (first.val + k) / 2 ^ 20 = first.val / 2 ^ 20 by omega, show (first.val + k) % 2 ^ 20 = f.val + k by omega]
end Samples
end Refine.RimeEarned
