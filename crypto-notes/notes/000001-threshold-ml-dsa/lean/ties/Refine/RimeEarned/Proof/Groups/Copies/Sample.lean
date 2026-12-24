import Refine.RimeEarned.Proof.Groups.Class
/-! # Sources and samples -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Signed
theorem grid_val : groups.class.GRID.val = 5 := by unfold groups.class.GRID; rfl
theorem clone_arr {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ y, inst.clone y = ok y) (a : Array T N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun _ _ => hc _)
  exact e
theorem shapes_loop {c} (h : IsClass c ρ) (e : Usize) (he : e.val = m ρ + 1) (v : alloc.vec.Vec gauss.Shape) (hv : v.val = []) :
    groups.copies.Source.new_loop ⟨1#usize, e⟩ c v ⦃ r => r.val.length = m ρ ∧ ∀ z < m ρ, ∃ s, r.val[z]? = some s ∧
      Gauss.IsShape s ((steps ρ (z + 1)).1, 1) ((steps ρ (z + 1)).2, 1) ρ.l ρ.k ⦄ := by
  have big := @usize_big
  obtain ⟨nums, -, -, hm, -⟩ := h.three.nums
  unfold groups.copies.Source.new_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec gauss.Shape) => 1 ≤ k ∧ r.val.length = k - 1 ∧ ∀ z < k - 1, ∃ s, r.val[z]? = some s ∧
    Gauss.IsShape s ((steps ρ (z + 1)).1, 1) ((steps ρ (z + 1)).2, 1) ρ.l ρ.k) _ _ _ _ (by simp; omega) ⟨le_rfl, by simp [hv], by simp⟩ ?_ ?_
  · rintro z it it' r hz en ⟨h0, h1, h2⟩
    simp only [groups.copies.Source.new_loop.body, en, bind_tc_ok]
    refine spec_bind (class_steps h z ⟨h0, by omega⟩) fun a ⟨a1, a2⟩ => ?_
    refine spec_bind (class_shape h a (by rw [a1, a2]; exact h.three.fits.1 _ (by simp; omega))) fun s hs => ?_
    rw [a1, a2] at hs
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by omega, by rw [hr]; simp; omega, fun y hy => ?_⟩
    by_cases q : y < z.val - 1
    · obtain ⟨t, t1, t2⟩ := h2 y q
      exact ⟨t, by rw [hr, List.getElem?_append_left (by omega), t1], t2⟩
    · obtain rfl : y = z.val - 1 := by omega
      exact ⟨s, by rw [hr, ← h1]; simp, by rwa [Nat.sub_add_cancel h0]⟩
  · rintro it it' r en ⟨-, h1, h2⟩
    simp only [groups.copies.Source.new_loop.body, en, bind_tc_ok]
    rw [he, Nat.add_sub_cancel] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem source_new' {c} (h : IsClass c ρ) (sid salt) :
    groups.copies.Source.new c sid salt ⦃ x => IsSource x ρ (bytes sid.val) (bytes salt.val) ⦄ := by
  have big := @usize_big
  obtain ⟨nums, -, -, hm, -⟩ := h.three.nums
  have m9 : m ρ = 7 ∨ m ρ = 9 := by omega
  have m10 : m ρ ≤ 9 := by omega
  clear nums hm
  have g := grid_val
  unfold groups.copies.Source.new
  refine spec_bind (class_m h) fun i hi => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (class_m h) fun i2 h2 => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (shapes_loop h i3 (by omega) _ rfl) fun v ⟨v1, v2⟩ => ?_
  refine spec_bind (class_m h) fun i4 h4 => ?_
  step as ⟨i5, h5⟩
  refine spec_bind (class_m h) fun i6 h6 => ?_
  have e7 : i5.val * i6.val = 8 * m ρ ^ 2 := by rw [h5, h4, h6]; ring
  have b7 : 8 * m ρ ^ 2 ≤ 648 := by rcases m9 with e | e <;> rw [e] <;> norm_num
  step as ⟨i7, h7⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i9, h9⟩
  step as ⟨n, hn⟩
  have en : n.val = 8192 * m ρ ^ 2 := by
    rw [hn, usize_cast_u64, h7, e7, h9, g, Nat.shiftLeft_eq, U64.size, U64.numBits]
    show _ % 2 ^ 64 = _
    omega
  refine spec_bind (class_shape h _ (by show Gauss.Fits (n.val, 1) (n.val, 1) _ _; rw [en]; exact h.three.fits.2)) fun s hs => ?_
  step as ⟨r, hr⟩
  rw [class_clone, bind_tc_ok, spec_ok]
  refine ⟨h, ⟨rfl, rfl⟩, fun z hz => ?_, s, by dsimp only; rw [hr, ← v1]; simp, by rw [← en]; exact hs⟩
  obtain ⟨t, t1, t2⟩ := v2 z hz
  exact ⟨t, by dsimp only; rw [hr, List.getElem?_append_left (by omega), t1], t2⟩
theorem fill_spec {s f i} (h : Mldsa.Gives s f i) (out : Slice U8) : groups.draw.Draw.fill s out
    ⦃ t y => y.val.length = out.val.length ∧ bytes y.val = Mldsa.read f i out.val.length ∧ Mldsa.Gives t f (i + out.val.length) ⦄ := by
  unfold groups.draw.Draw.fill
  exact spec_bind (Mldsa.squeeze_spec s _ h) fun ⟨_, _⟩ h => (spec_ok _).2 h
theorem blocks_loop {d f} (hd : Mldsa.Gives d f 0) (e : Usize) (v : alloc.vec.Vec (Array U8 136#usize)) (he : e.val = v.val.length) :
    groups.copies.sample_loop ⟨0#usize, e⟩ d v ⦃ r => r.val.length = v.val.length ∧
      ∀ b < v.val.length, bytes (r.val[b]!).val = Mldsa.read f (136 * b) 136 ⦄ := by
  unfold groups.copies.sample_loop
  refine index_loop _ (fun k (y : groups.draw.Draw × alloc.vec.Vec (Array U8 136#usize)) => Mldsa.Gives y.1 f (136 * k) ∧
    y.2.val.length = v.val.length ∧ ∀ b < k, bytes (y.2.val[b]!).val = Mldsa.read f (136 * b) 136) _ _ _ _ (by simp)
    ⟨hd, rfl, by simp⟩ ?_ ?_
  · rintro b it it' ⟨s, r⟩ hb en ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    simp only [groups.copies.sample_loop.body, en, bind_tc_ok]
    refine spec_bind (vec_write r b (by omega)) fun ⟨a, back⟩ ⟨_, hback⟩ => ?_
    simp only [lift, Array.to_slice_mut, bind_tc_ok]
    refine spec_bind (fill_spec h0 _) fun ⟨t, y⟩ ⟨y1, y2, y3⟩ => ?_
    have la : a.to_slice.val.length = 136 := by simp
    rw [la] at y1 y2 y3
    refine (spec_ok _).2 ⟨_, rfl, by rw [Nat.mul_succ]; exact y3, by dsimp only; rw [hback]; simpa using h1, fun c hc => ?_⟩
    dsimp only
    rw [hback, get_set _ _ _ _ (by omega)]
    split_ifs with q
    · rw [Array.from_slice_val _ _ y1, y2, q]
    · exact h2 c (by omega)
  · rintro it it' ⟨s, r⟩ en ⟨-, h1, h2⟩
    simp only [groups.copies.sample_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun b hb => h2 b (by omega)⟩
omit [rime_earned.Ext] in
theorem bit_blocks {f : ℕ → Fin 256} {B : List (Array U8 136#usize)} (h : ∀ b < 448, bytes (B[b]!).val = Mldsa.read f (136 * b) 136) :
    Gauss.bit 7 B = fun i p => decide (i < 64 ∧ p < 7616) && (f (952 * i + p / 8)).val.testBit (p % 8) := by
  funext i p
  unfold Gauss.bit
  by_cases c : i < 64 ∧ p < 7616
  · have e := congrArg (·[p / 8 % 136]!) (h (7 * i + p / 1088) (by omega))
    simp only [bytes_get] at e
    rw [getElem!_pos (Mldsa.read _ _ _) _ (by rw [Mldsa.read, List.length_ofFn]; omega)] at e
    simp only [Mldsa.read, List.getElem_ofFn] at e
    rw [show 952 * i + p / 8 = 136 * (7 * i + p / 1088) + p / 8 % 136 by omega, ← e, byte_val]
  · simp [c]
theorem sample_spec' (h3 : Three ρ) {shape v} (hs : Gauss.IsShape shape (v.1, 1) (v.2, 1) ρ.l ρ.k) (l : Usize) (hl : l.val = 7) {d f}
    (hd : Mldsa.Gives d f 0) (out : Slice SignedPoly) (ho : out.length = 15) : groups.copies.sample shape l d out
      ⦃ good r => r.length = 15 ∧ (good = true ↔ (sample ρ v f).isSome) ∧ ∀ y ∈ sample ρ v f, Holds 15 r.val y ⦄ := by
  obtain ⟨-, e7, e8, -⟩ := h3.nums
  have ho : out.val.length = 15 := ho
  unfold sample
  rw [e7, e8] at hs ⊢
  unfold groups.copies.sample
  refine spec_bind (Gauss.blocks_spec hs) fun n hn => ?_
  refine spec_bind (rows_spec _ (fun _ => rfl) _ n) fun v0 l0 => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (blocks_loop hd _ v0 (by simp)) fun B ⟨B1, B2⟩ => ?_
  have l448 : v0.val.length = 448 := by rw [l0, hn]
  rw [l448] at B1 B2
  refine spec_bind (rows_spec _ (fun _ => rfl) _ l) fun v1 l1 => ?_
  step as ⟨i3, h3⟩
  refine spec_bind (rows_spec _ (fun _ => rfl) _ i3) fun v2 l2 => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (Gauss.sample_spec hs _ _ _ (by simpa using B1) (l1.trans hl) (by show v2.val.length = 8; simp at h3; omega)) ?_
  rintro ⟨good, one, two⟩ D
  simp only [deref_val] at D
  have d1 := D.lengths.1; have d2 := D.lengths.2
  step as ⟨s5, back, a1, a2, a3⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp only [Slice.length, deref_val, vec_mk_val] at *; omega)) fun s7 q7 => ?_
  have e1 : (back s7).val = one.val ++ out.val.drop 7 := by
    rw [a3, q7, deref_val, vec_mk_val, setSlice_fit _ _ _ (by omega), d1]; simp
  have n1 : (back s7).val.length = 15 := by rw [e1]; simp; omega
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨l⟩ _ (by simp only [Slice.length]; omega)) ?_
  rintro ⟨s8, back'⟩ ⟨-, b2, b3⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp only [Slice.length, deref_val, vec_mk_val] at *; omega)) fun s10 q10 => ?_
  have e2 : (back' s10).val = one.val ++ two.val := by
    rw [b3, q10, deref_val, vec_mk_val, setSlice_fit _ _ _ (by dsimp only; omega), e1]
    dsimp only
    rw [hl, d2, List.take_left' d1, List.drop_of_length_le (by simp; omega), List.append_nil]
  simp only [ct.open, bind_tc_ok, spec_ok]
  have fl := D.flag; have c1 := D.one_eq; have c2 := D.two_eq
  rw [show (7 + 8) / 2 = 7 from rfl, bit_blocks B2] at fl c1 c2
  dsimp only at fl c1 c2
  refine ⟨by show (back' s10).val.length = 15; rw [e2]; simp; omega, by
    rw [fl]; generalize Gauss.fails _ _ _ _ _ = b; cases b <;> simp, fun y hy => ?_⟩
  split_ifs at hy with c
  · cases hy
  obtain rfl := Option.some.inj hy
  refine ⟨by rw [e2]; simp; omega, fun p hp => ?_⟩
  dsimp only
  rw [e2]
  split_ifs with c
  · rw [← c1 _ (by omega) _ (by omega), Gauss.coeff, getElem!_pos one.val _ (by omega), getElem!_pos (one.val ++ two.val) _
      (by simp; omega), List.getElem_append_left]
  · rw [← c2 _ (by omega) _ (by omega), Gauss.coeff, getElem!_pos two.val _ (by omega), getElem!_pos (one.val ++ two.val) _
      (by simp; omega), List.getElem_append_right (by omega)]
    simp only [d1]
end Refine.RimeEarned.Groups
