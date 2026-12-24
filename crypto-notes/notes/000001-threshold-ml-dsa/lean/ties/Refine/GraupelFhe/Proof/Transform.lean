import Refine.GraupelFhe.Proof.Kernel
/-! # The transforms of one row and of the small ring -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe Rust Result ControlFlow
open Digest.Transform (fwd inv zeta blockEval blockEval_fwd blockEval_inv blockEval_one zeta_pair zero_of_values)
open Fips204.Ntt (lens)

variable {p : ℕ} {K : kernel.portable.Portable} {ψ z u : ZMod p} {odd : List (ℕ × ZMod p)}

/-- A loop that writes each block of c words of a slice in turn. -/
theorem blocks_loop (body : Span × Slice U32 → Result (ControlFlow (Span × Slice U32) (Slice U32))) (c : ℕ) (n : Usize)
    (a : Slice U32) (G : ℕ → ZMod p) (ha : a.val.length = c * n.val)
    (hs : ∀ (i : Usize) it it' (x : Slice U32), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = a.val.length →
      c * i.val + c ≤ a.val.length → (∀ k, c * i.val ≤ k → x.val[k]! = a.val[k]!) → body (it, x) ⦃ r => ∃ x' l, r = cont (it', x') ∧
        x'.val = x.val.setSlice! (c * i.val) l ∧ Res l c fun t => G (c * i.val + t) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, a) ⦃ r => Res r.val (c * n.val) G ⦄ := by
  refine index_loop body (fun k x => x.val.length = a.val.length ∧ (∀ j < c * k, x.val[j]!.val = (G j).val) ∧
    ∀ j, c * k ≤ j → x.val[j]! = a.val[j]!) _ _ _ a (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    have hb : c * i.val + c ≤ a.val.length := by rw [ha, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    refine spec_mono (hs i it it' x hi e h0 hb h2) ?_
    rintro _ ⟨x', l, rfl, e', l0, l1⟩
    refine ⟨_, rfl, by rw [e', List.length_setSlice!, h0], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [Nat.mul_succ] at hj <;> rw [e']
    · by_cases q : j < c * i.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ q]; exact h1 j q
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, l1 _ (by omega)]
        simp only [Nat.add_sub_cancel' (show c * i.val ≤ j by omega)]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
      exact h2 j (by omega)
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0.trans ha, h1⟩

/-! ## Butterflies -/
/-- A loop that writes each place of two slices in turn. -/
theorem pair_loop (body : Span × Slice U32 × Slice U32 → Result (ControlFlow (Span × Slice U32 × Slice U32) (Slice U32 × Slice U32)))
    (low high : Slice U32) (F G : ℕ → ZMod p) (h : high.val.length = low.val.length)
    (hs : ∀ (i : Usize) it it' (x y : Slice U32), i.val < low.val.length → nextOf it = ok (some i, it') →
      x.val.length = low.val.length → y.val.length = low.val.length → x.val[i.val]! = low.val[i.val]! →
      y.val[i.val]! = high.val[i.val]! → body (it, x, y) ⦃ r => ∃ v w : U32, v.val = (F i.val).val ∧ w.val = (G i.val).val ∧
        r = cont (it', x.set i v, y.set i w) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, low.len⟩, low, high) ⦃ r => Res r.1.val low.val.length F ∧ Res r.2.val low.val.length G ⦄ := by
  refine index_loop body (fun k x => x.1.val.length = low.val.length ∧ x.2.val.length = low.val.length ∧
    (∀ j < k, x.1.val[j]!.val = (F j).val ∧ x.2.val[j]!.val = (G j).val) ∧
    ∀ j, k ≤ j → x.1.val[j]! = low.val[j]! ∧ x.2.val[j]! = high.val[j]!)
    _ _ _ _ (by simp) ⟨rfl, h, by simp, fun _ _ => ⟨rfl, rfl⟩⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h0, h0', h1, h2⟩
    dsimp only at h0 h0' h1 h2
    have hi' : i.val < low.val.length := by simpa using hi
    refine spec_mono (hs i it it' x y hi' e h0 h0' (h2 _ le_rfl).1 (h2 _ le_rfl).2) ?_
    rintro _ ⟨v, w, hv, hw, rfl⟩
    refine ⟨_, rfl, by simp [h0], by simp [h0'], fun j hj => ?_, fun j hj => ?_⟩ <;> dsimp only <;>
      rw [Slice.set_val_eq, Slice.set_val_eq, set_get _ _ _ _ (by omega), set_get _ _ _ _ (by omega)]
    · split_ifs with c
      · exact c ▸ ⟨hv, hw⟩
      · exact h1 j (by omega)
    · rw [if_neg (by omega), if_neg (by omega)]
      exact h2 j (by omega)
  · rintro it it' x e ⟨h0, h0', h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, ⟨h0, fun k hk => (h1 k (by simpa using hk)).1⟩,
      h0', fun k hk => (h1 k (by simpa using hk)).2⟩
theorem forward_block_spec (hK : IsModulus K p) (low high : Slice U32) (w : U32 × U32) (x : ZMod p) (n : ℕ) (f g : ℕ → ZMod p)
    (hw : IsFactor w x) (hl : Res low.val n f) (hh : Res high.val n g) : kernel.portable.forward_block low high w K.p ⦃ r =>
      Res r.1.val n (fun k => f k + x * g k) ∧ Res r.2.val n fun k => f k - x * g k ⦄ := by
  unfold kernel.portable.forward_block kernel.portable.forward_block_loop
  obtain ⟨rfl, hl⟩ := hl
  have := hK.neZero
  have : low.len = high.len := UScalar.eq_of_val_eq (by simpa using hh.1.symm)
  step
  refine pair_loop _ low high _ _ hh.1 ?_ ?_
  · intro i it it' a b hi e ha hb ea eb
    simp only [kernel.portable.forward_block_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨x1, e1⟩
    step with read_spec as ⟨x2, e2⟩
    step with shoup_mod hK x2 w x (g i.val) hw (by rw [e2, eb, hh.2 _ hi]; simp) as ⟨t, ht⟩
    have v1 : x1.val = (f i.val).val := by rw [e1, ea]; exact hl _ hi
    obtain ⟨h1, h2⟩ := add_word hK v1 ht
    step with reduce_mod hK _ _ h1 h2 as ⟨v, hv⟩
    step as ⟨s, es⟩
    obtain ⟨h1, h2⟩ := sub_word hK v1 ht
    step with reduce_mod hK _ _ h1 h2 as ⟨v', hv'⟩
    step as ⟨s', es'⟩
    exact ⟨v, v', hv, hv', by rw [es, es']⟩
  · rintro it it' ⟨a, b⟩ e
    simp [kernel.portable.forward_block_loop.body, e]
theorem inverse_block_spec (hK : IsModulus K p) (low high : Slice U32) (w : U32 × U32) (x : ZMod p) (n : ℕ) (f g : ℕ → ZMod p)
    (hw : IsFactor w x) (hl : Res low.val n f) (hh : Res high.val n g) : kernel.portable.inverse_block low high w K.p ⦃ r =>
      Res r.1.val n (fun k => f k + g k) ∧ Res r.2.val n fun k => x * (f k - g k) ⦄ := by
  unfold kernel.portable.inverse_block kernel.portable.inverse_block_loop
  obtain ⟨rfl, hl⟩ := hl
  have : low.len = high.len := UScalar.eq_of_val_eq (by simpa using hh.1.symm)
  step
  refine pair_loop _ low high _ _ hh.1 ?_ ?_
  · intro i it it' a b hi e ha hb ea eb
    simp only [kernel.portable.inverse_block_loop.body, e, bind_tc_ok, lift]
    step with read_spec as ⟨x1, e1⟩
    step with read_spec as ⟨x2, e2⟩
    have v1 : x1.val = (f i.val).val := by rw [e1, ea]; exact hl _ hi
    have v2 : x2.val = (g i.val).val := by rw [e2, eb]; exact hh.2 _ hi
    obtain ⟨h1, h2⟩ := add_word hK v1 v2
    step with reduce_mod hK _ _ h1 h2 as ⟨v, hv⟩
    step as ⟨s, es⟩
    step with shoup_mod hK _ w x _ hw (sub_word hK v1 v2).2 as ⟨v', hv'⟩
    step as ⟨s', es'⟩
    exact ⟨v, v', hv, hv', by rw [es, es']⟩
  · rintro it it' ⟨a, b⟩ e
    simp [kernel.portable.inverse_block_loop.body, e]

/-- One block of a layer: the halves of the block, with their residues, and the block that the new halves make. -/
theorem layer_turn (blk : Slice U32 → Slice U32 → U32 × U32 → U32 → Result (Slice U32 × Slice U32))
    (A B : ZMod p → ZMod p → ZMod p → ZMod p) (tw : alloc.vec.Vec (U32 × U32)) (Z : ℕ → ZMod p) (q : U32)
    (hb : ∀ low high w x n f g, IsFactor w x → Res low.val n f → Res high.val n g → blk low high w q ⦃ r =>
      Res r.1.val n (fun k => A x (f k) (g k)) ∧ Res r.2.val n fun k => B x (f k) (g k) ⦄)
    (ht : tw.val.length = 256 ∧ ∀ i < 256, IsFactor tw.val[i]! (Z i)) (half blocks i : Usize) (it : Span) (x : Slice U32)
    (f : ℕ → ZMod p) (hh : 0 < half.val) (h2 : blocks.val ≤ 128) (hi : i.val < blocks.val) (hx : x.val.length = 256)
    (hl : 2 * half.val * i.val + 2 * half.val ≤ 256) (hf : ∀ k < 256, 2 * half.val * i.val ≤ k → x.val[k]!.val = (f k).val) :
    (do let i0 ← 2#usize * half
        let i1 ← i * i0
        let i2 ← i + 1#usize
        let i3 ← 2#usize * half
        let i4 ← i2 * i3
        let (s, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U32) x ⟨i1, i4⟩
        let ((low, high), back') ← core.slice.Slice.split_at_mut s half
        let i5 ← blocks + i
        let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × U32)) tw i5
        let (low1, high1) ← blk low high w q
        ok (cont (it, back (back' (low1, high1)))) : Result (ControlFlow (Span × Slice U32) (Slice U32))) ⦃ r =>
      ∃ x' l, r = cont (it, x') ∧ x'.val = x.val.setSlice! (2 * half.val * i.val) l ∧ Res l (2 * half.val) fun t =>
        (fun y => if y % (2 * half.val) < half.val then A (Z (blocks.val + y / (2 * half.val))) (f y) (f (y + half.val))
          else B (Z (blocks.val + y / (2 * half.val))) (f (y - half.val)) (f y)) (2 * half.val * i.val + t) ⦄ := by
  have big := @usize_big
  step as ⟨i0, e0⟩
  have m1 : i.val * i0.val = 2 * half.val * i.val := by rw [e0, mul_comm]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have m2 : i2.val * i3.val = 2 * half.val * i.val + 2 * half.val := by rw [e2, e3]; ring
  step as ⟨i4, e4⟩
  rw [m1] at e1
  rw [m2] at e4
  have dm (t : ℕ) (ht : t < 2 * half.val) : (2 * half.val * i.val + t) % (2 * half.val) = t ∧
      (2 * half.val * i.val + t) / (2 * half.val) = i.val :=
    ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht], by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht]; rfl⟩
  generalize 2 * half.val * i.val = o at *
  step as ⟨s, back, s0, s1, s2⟩
  have sl : s.val.length = 2 * half.val := by scalar_tac
  have sv (t : ℕ) (ht : t < 2 * half.val) : s.val[t]!.val = (f (o + t)).val := by
    rw [s0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e1]; exact hf _ (by omega) (by omega)
  step as ⟨low, high, back', t0, t1, t2, t3, t4⟩
  step as ⟨i5, e5⟩
  step as ⟨w, ew⟩
  have hw : IsFactor w (Z (blocks.val + i.val)) := by
    rw [ew, ← getElem!_pos tw.val i5.val, e5]; exact ht.2 _ (by omega)
  have hlo : Res low.val half.val fun t => f (o + t) := ⟨t0, fun t h => by
    rw [← sv t (by omega), t2]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, h]⟩
  have hhi : Res high.val half.val fun t => f (o + (half.val + t)) := ⟨by scalar_tac, fun t h => by
    rw [← sv _ (by omega), t3]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]⟩
  obtain ⟨⟨lo, hi⟩, e, ⟨l0, l1⟩, h0, h1⟩ := spec_imp_exists (hb low high w _ _ _ _ hw hlo hhi)
  dsimp only at l0 l1 h0 h1
  simp only [e, bind_tc_ok, spec_ok]
  refine ⟨_, lo.val ++ hi.val, rfl, by rw [s2, Slice.setSlice!_val, (t4 lo hi l0 (by scalar_tac)).1, e1], by simp; omega,
    fun t ht => ?_⟩
  simp only [(dm t ht).1, (dm t ht).2]
  split_ifs with c
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD, l1 t c]
    congr 3; omega
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, l0,
      h1 _ (by omega)]
    congr 3 <;> omega

theorem lens_facts {len : ℕ} (h : len ∈ lens) : 2 * len * (128 / len) = 256 ∧ 128 / len ≤ 128 ∧ 0 < len := by
  rcases Fips204.Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem forward_layer_spec (hK : IsKernel K ψ odd) (a : Slice U32) (half blocks : Usize) (f : ℕ → ZMod p)
    (h : half.val ∈ lens) (hb : blocks.val = 128 / half.val) (ha : Res a.val 256 f) :
    kernel.portable.Portable.forward_layer K a half blocks ⦃ r => Res r.val 256 (fwd ψ half.val f) ⦄ := by
  unfold kernel.portable.Portable.forward_layer kernel.portable.Portable.forward_layer_loop
  obtain ⟨f0, f1, f2⟩ := lens_facts h
  rw [← hb] at f0 f1
  rw [← f0]
  refine blocks_loop _ _ _ a _ (f0 ▸ ha.1) ?_ ?_
  · intro i it it' x hi e hx hl hv
    simp only [kernel.portable.Portable.forward_layer_loop.body, e, bind_tc_ok]
    rw [ha.1] at hx hl
    refine spec_mono (layer_turn kernel.portable.forward_block (fun x a b => a + x * b) (fun x a b => a - x * b) K.twiddles
      (zeta ψ) K.p (forward_block_spec hK.toIsModulus) hK.twiddles half blocks i it' x f f2 f1 hi hx hl
      fun k hk hk' => by rw [hv k hk', ha.2 k hk]) ?_
    simp only [hb]
    exact fun _ h => h
  · intro it it' x e
    simp [kernel.portable.Portable.forward_layer_loop.body, e]
theorem inverse_layer_spec (hK : IsKernel K ψ odd) (a : Slice U32) (half blocks : Usize) (f : ℕ → ZMod p)
    (h : half.val ∈ lens) (hb : blocks.val = 128 / half.val) (ha : Res a.val 256 f) :
    kernel.portable.Portable.inverse_layer K a half blocks ⦃ r => Res r.val 256 (inv ψ half.val f) ⦄ := by
  unfold kernel.portable.Portable.inverse_layer kernel.portable.Portable.inverse_layer_loop
  obtain ⟨f0, f1, f2⟩ := lens_facts h
  have := Fact.mk hK.prime
  rw [← hb] at f0 f1
  rw [← f0]
  refine blocks_loop _ _ _ a _ (f0 ▸ ha.1) ?_ ?_
  · intro i it it' x hi e hx hl hv
    simp only [kernel.portable.Portable.inverse_layer_loop.body, e, bind_tc_ok]
    rw [ha.1] at hx hl
    refine spec_mono (layer_turn kernel.portable.inverse_block (fun _ a b => a + b) (fun x a b => x * (a - b)) K.inverse_twiddles
      (fun i => (zeta ψ i)⁻¹) K.p (inverse_block_spec hK.toIsModulus) hK.inverses half blocks i it' x f f2 f1 hi hx hl
      fun k hk hk' => by rw [hv k hk', ha.2 k hk]) ?_
    rintro _ ⟨x', l, rfl, e', hl'⟩
    refine ⟨x', l, rfl, e', hl'.congr fun t ht => ?_⟩
    have d : (2 * half.val * i.val + t) / (2 * half.val) = i.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht]; rfl
    simp only [inv, d, hb]
    rw [inv_eq_of_mul_eq_one_right (b := -zeta ψ (256 / half.val - 1 - i.val))
      (by rw [mul_neg, zeta_pair hK.psi h _ (hb ▸ hi), neg_neg])]
  · intro it it' x e
    simp [kernel.portable.Portable.inverse_layer_loop.body, e]
theorem blockEval_row (f : ℕ → ZMod p) {i : ℕ} (hi : i < 256) : blockEval ψ 256 f i = rowValue ψ f i := by
  simp [blockEval, rowValue, Nat.div_eq_of_lt hi]
theorem ROW_val : kernel.ROW.val = 256 := by simp only [global_simps]; rfl

@[step] theorem Portable.forward_row_spec (hK : IsKernel K ψ odd) (a : Slice U32) (f : ℕ → ZMod p) (ha : Res a.val 256 f) :
    kernel.portable.Portable.forward_row K a ⦃ r => Res r.val 256 (rowValue ψ f) ⦄ := by
  unfold kernel.portable.Portable.forward_row
  have : a.len = kernel.ROW := UScalar.eq_of_val_eq (by simpa [ROW_val] using ha.1)
  have : K.twiddles.len = kernel.ROW := UScalar.eq_of_val_eq (by simpa [ROW_val] using hK.twiddles.1)
  step
  step
  step with forward_layer_spec hK a 128#usize 1#usize f (by decide) (by decide) ha as ⟨r1, h1⟩
  step with forward_layer_spec hK r1 64#usize 2#usize _ (by decide) (by decide) h1 as ⟨r2, h2⟩
  step with forward_layer_spec hK r2 32#usize 4#usize _ (by decide) (by decide) h2 as ⟨r3, h3⟩
  step with forward_layer_spec hK r3 16#usize 8#usize _ (by decide) (by decide) h3 as ⟨r4, h4⟩
  step with forward_layer_spec hK r4 8#usize 16#usize _ (by decide) (by decide) h4 as ⟨r5, h5⟩
  step with forward_layer_spec hK r5 4#usize 32#usize _ (by decide) (by decide) h5 as ⟨r6, h6⟩
  step with forward_layer_spec hK r6 2#usize 64#usize _ (by decide) (by decide) h6 as ⟨r7, h7⟩
  refine spec_mono (forward_layer_spec hK r7 1#usize 128#usize _ (by decide) (by decide) h7) fun r h => h.congr fun i hi => ?_
  have b {len : ℕ} (h : len ∈ lens) (w : ℕ → ZMod p) := blockEval_fwd hK.psi h w hi
  exact (blockEval_one _ i).symm.trans <| (b (len := 1) (by decide) _).trans <| (b (len := 2) (by decide) _).trans <|
    (b (len := 4) (by decide) _).trans <| (b (len := 8) (by decide) _).trans <| (b (len := 16) (by decide) _).trans <|
    (b (len := 32) (by decide) _).trans <| (b (len := 64) (by decide) _).trans <| (b (len := 128) (by decide) _).trans <|
    blockEval_row f hi
@[step] theorem Portable.inverse_row_spec (hK : IsKernel K ψ odd) (a : Slice U32) (f : ℕ → ZMod p)
    (ha : Res a.val 256 (rowValue ψ f)) :
    kernel.portable.Portable.impl.inverse_row K a ⦃ r => Res r.val 256 fun k => 256 * f k ⦄ := by
  unfold kernel.portable.Portable.impl.inverse_row
  have : a.len = kernel.ROW := UScalar.eq_of_val_eq (by simpa [ROW_val] using ha.1)
  have : K.inverse_twiddles.len = kernel.ROW := UScalar.eq_of_val_eq (by simpa [ROW_val] using hK.inverses.1)
  step
  step
  step with inverse_layer_spec hK a 1#usize 128#usize _ (by decide) (by decide) ha as ⟨r1, h1⟩
  step with inverse_layer_spec hK r1 2#usize 64#usize _ (by decide) (by decide) h1 as ⟨r2, h2⟩
  step with inverse_layer_spec hK r2 4#usize 32#usize _ (by decide) (by decide) h2 as ⟨r3, h3⟩
  step with inverse_layer_spec hK r3 8#usize 16#usize _ (by decide) (by decide) h3 as ⟨r4, h4⟩
  step with inverse_layer_spec hK r4 16#usize 8#usize _ (by decide) (by decide) h4 as ⟨r5, h5⟩
  step with inverse_layer_spec hK r5 32#usize 4#usize _ (by decide) (by decide) h5 as ⟨r6, h6⟩
  step with inverse_layer_spec hK r6 64#usize 2#usize _ (by decide) (by decide) h6 as ⟨r7, h7⟩
  refine spec_mono (inverse_layer_spec hK r7 128#usize 1#usize _ (by decide) (by decide) h7) fun r h => h.congr ?_
  have key (w : ℕ → ZMod p) (i : ℕ) (hi : i < 256) : blockEval ψ 256 (inv ψ 128 (inv ψ 64 (inv ψ 32 (inv ψ 16 (inv ψ 8
      (inv ψ 4 (inv ψ 2 (inv ψ 1 w)))))))) i = 256 * w i := by
    have b {len : ℕ} (h : len ∈ lens) (w : ℕ → ZMod p) := blockEval_inv hK.psi h w hi
    rw [b (len := 128) (by decide), b (len := 64) (by decide), b (len := 32) (by decide), b (len := 16) (by decide),
      b (len := 8) (by decide), b (len := 4) (by decide), b (len := 2) (by decide), b (len := 1) (by decide), blockEval_one]
    ring
  intro k hk
  refine sub_eq_zero.1 (zero_of_values hK.psi (half := K.inverse_row.val * 128) (by linear_combination hK.row)
    (w := fun k => inv ψ 128 (inv ψ 64 (inv ψ 32 (inv ψ 16 (inv ψ 8 (inv ψ 4 (inv ψ 2 (inv ψ 1 (rowValue ψ f)))))))) k - 256 * f k)
    (fun i hi => ?_) k hk)
  have := key (rowValue ψ f) i hi
  rw [← blockEval_row f hi] at this
  simp only [blockEval, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at this ⊢
  exact sub_eq_zero.2 this

/-! ## The odd part -/
/-- A matrix of d rows along one index of the rows, whose step is stride rows. -/
@[step] theorem Portable.axis_spec (hK : IsModulus K p) (a : Slice U32) (stride d : Usize) (matrix : Slice U32) (blocks : ℕ)
    (f : ℕ → ZMod p) (M : ℕ → ℕ → ZMod p) (hs : 0 < stride.val) (hd : 0 < d.val)
    (ha : Res a.val (256 * (blocks * d.val * stride.val)) f) (hm : IsAxis matrix.val d.val M) :
    kernel.portable.Portable.axis K a stride d matrix ⦃ r => Res r.val (256 * (blocks * d.val * stride.val)) fun s =>
      ∑ k ∈ range d.val, M (s / 256 / stride.val % d.val) k *
        f (256 * (s / 256 - s / 256 / stride.val % d.val * stride.val + k * stride.val) + s % 256) ⦄ := by
  unfold kernel.portable.Portable.axis kernel.portable.Portable.axis_loop0 kernel.portable.Portable.axis_loop1
  have hR := ROW_val
  have := hK.neZero
  have := hK.small
  have big := a.property
  have bm := matrix.property
  obtain ⟨N, hN⟩ : ∃ N, N = blocks * d.val * stride.val := ⟨_, rfl⟩
  rw [← hN] at ha ⊢
  have hl := ha.1
  step as ⟨n, en⟩
  have vn : n.val = N := by rw [en, hR]; simp only [Slice.len_val, Slice.length]; omega
  have copy : loop (fun (x : Span × alloc.vec.Vec Words) => kernel.portable.Portable.axis_loop0.body a x.1 x.2)
      (⟨0#usize, n⟩, alloc.vec.Vec.new Words) ⦃ v => v.val.length = n.val ∧
        ∀ j < n.val, (v.val[j]?.map fun w => w.val.val) = some (a.val.slice (256 * j) (256 * j + 256)) ⦄ := by
    refine index_loop _ (fun k v => v.val.length = k ∧
      ∀ j < k, (v.val[j]?.map fun w => w.val.val) = some (a.val.slice (256 * j) (256 * j + 256))) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' v hi e ⟨v0, v1⟩
      simp only [kernel.portable.Portable.axis_loop0.body, e, bind_tc_ok]
      step as ⟨i0, e0⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨s, s0, s1⟩
      step as ⟨w, ew⟩
      step as ⟨y, ey⟩
      step as ⟨v', ev⟩
      refine ⟨_, rfl, by simp [ev, v0], fun j hj => ?_⟩
      rw [ev]
      by_cases c : j < i.val
      · rw [List.getElem?_append_left (by omega)]; exact v1 j c
      · obtain rfl : j = i.val := by omega
        rw [List.getElem?_append_right (by omega), v0, Nat.sub_self]
        have : w.val = s.val := by rw [ew]; rfl
        simp only [List.getElem?_cons_zero, Option.map_some, ey, this, s0, e0, e2, e1, hR]
        congr 2 <;> omega
    · intro it it' v e h
      simp only [kernel.portable.Portable.axis_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
  obtain ⟨cp, ec, c0, c1⟩ := spec_imp_exists copy
  simp only [ec, bind_tc_ok]
  step as ⟨n', en'⟩
  obtain rfl : n' = n := UScalar.eq_of_val_eq (en'.trans en.symm)
  rw [← vn]
  refine blocks_loop _ 256 _ a _ (by omega) ?_ ?_
  · intro i it it' x hi e hx hb _
    simp only [kernel.portable.Portable.axis_loop1.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    step as ⟨j, ej⟩
    have hj : j.val < d.val := ej ▸ Nat.mod_lt _ hd
    have j1 : j.val * stride.val ≤ i.val :=
      (Nat.mul_le_mul_right _ (ej ▸ Nat.mod_le _ _)).trans (eq ▸ Nat.div_mul_le_self _ _)
    have top (k : ℕ) (hk : k < d.val) : i.val - j.val * stride.val + k * stride.val < N := by
      have a1 := Nat.div_add_mod i.val stride.val
      have a2 := Nat.mod_lt i.val hs
      have a3 := Nat.div_add_mod q.val d.val
      rw [← eq] at a1
      rw [← ej] at a3
      have a4 : q.val < blocks * d.val := by rw [eq, Nat.div_lt_iff_lt_mul hs, ← hN]; omega
      have a5 : q.val / d.val < blocks := (Nat.div_lt_iff_lt_mul hd).2 a4
      have a6 : stride.val * q.val = stride.val * (d.val * (q.val / d.val)) + j.val * stride.val := by
        rw [mul_comm j.val, ← Nat.mul_add, a3]
      have a7 : stride.val * (d.val * (q.val / d.val)) + (k + 1) * stride.val ≤ N := by
        rw [hN, mul_comm (k + 1), ← Nat.mul_add, mul_comm _ stride.val]
        refine Nat.mul_le_mul_left _ ?_
        calc _ ≤ d.val * (q.val / d.val + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ d.val * blocks := Nat.mul_le_mul_left _ a5
          _ = _ := mul_comm _ _
      rw [Nat.succ_mul] at a7
      omega
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s, back, s0, s1, s2⟩
    have sl : s.val.length = 256 := by scalar_tac
    have m1 : (j.val + 1) * d.val ≤ matrix.val.length := hm.1 ▸ Nat.mul_le_mul_right _ hj
    have m2 : (j.val + 1) * d.val = j.val * d.val + d.val := Nat.succ_mul _ _
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    rw [← e7] at m1 m2
    step as ⟨i8, e8⟩
    step as ⟨m, m0, m3⟩
    have ml : m.val.length = d.val := by scalar_tac
    have mv (k : ℕ) (hk : k < d.val) : m.val[k]!.val = (2 ^ 32 * M j.val k).val := by
      rw [m0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e6]; exact hm.2 _ hj _ hk
    have cv : (alloc.vec.Vec.deref cp).val = cp.val := by simp [alloc.vec.Vec.deref]
    generalize alloc.vec.Vec.deref cp = c at cv
    rw [← cv] at c0 c1
    have row (r : ℕ) (hr : r < N) (t : ℕ) (ht : t < 256) : (a.val.slice (256 * r) (256 * r + 256))[t]!.val = (f (256 * r + t)).val := by
      rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; exact ha.2 _ (by omega)
    have pre (k : ℕ) (hk : k < m.val.length) : ∃ h : i2.val + k * stride.val < c.val.length,
        (0#usize).val + s.val.length ≤ c.val[i2.val + k * stride.val].val.val.length ∧
        ∀ x ∈ c.val[i2.val + k * stride.val].val.val, x.val < 2 ^ 30 := by
      have t := top k (by omega)
      rw [← e1, ← e2] at t
      have h : i2.val + k * stride.val < c.val.length := by omega
      have e := c1 _ (by omega : i2.val + k * stride.val < n'.val)
      rw [List.getElem?_eq_getElem h, Option.map_some, Option.some.injEq] at e
      have l : (a.val.slice (256 * (i2.val + k * stride.val)) (256 * (i2.val + k * stride.val) + 256)).length = 256 := by
        rw [List.slice_length]; omega
      refine ⟨h, by rw [e, l, sl]; rfl, fun y hy => ?_⟩
      rw [e] at hy
      obtain ⟨t', ht', rfl⟩ := List.getElem_of_mem hy
      rw [← getElem!_pos _ t' ht', row _ t _ (by omega)]
      exact (ZMod.val_lt _).trans hK.small
    step with Portable.dot_terms_spec hK s c ⟨i2, stride, 0#usize⟩ m
      (fun k hk => by rw [mv k (by omega)]; exact ZMod.val_lt _) pre as ⟨o, ho⟩
    refine ⟨_, o.val, rfl, by rw [s2, Slice.setSlice!_val, e3, hR, mul_comm], ?_⟩
    rw [sl, ml] at ho
    refine ho.congr fun t ht => ?_
    have d1 : (256 * i.val + t) / 256 = i.val := by omega
    have d2 : (256 * i.val + t) % 256 = t := by omega
    simp only [d1, d2, ← eq, ← ej, ← e1, ← e2, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    have t' := top k hk
    rw [← e1, ← e2] at t'
    have e := c1 _ (by omega : i2.val + k * stride.val < n'.val)
    obtain ⟨w, w0, w1⟩ := Option.map_eq_some_iff.1 e
    rw [w0, Option.map_some, Option.getD_some, w1, Nat.zero_add, row _ t' t ht, mv k hk, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination (M j.val k * f (256 * (i2.val + k * stride.val) + t)) * hK.unit
  · intro it it' x e
    simp [kernel.portable.Portable.axis_loop1.body, e]

/-- One turn of a loop on rows: the row that the turn reads, and the row that it writes. -/
theorem row_turn (blk : Slice U32 → Result (Slice U32)) (i : Usize) (it : Span) (x : Slice U32) (f g : ℕ → ZMod p)
    (hx : 256 * i.val + 256 ≤ x.val.length) (hf : ∀ t < 256, x.val[256 * i.val + t]!.val = (f t).val)
    (hb : ∀ s, Res s.val 256 f → blk s ⦃ r => Res r.val 256 g ⦄) :
    (do let i0 ← i * kernel.ROW
        let i1 ← i + 1#usize
        let i2 ← i1 * kernel.ROW
        let (s, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U32) x ⟨i0, i2⟩
        let s1 ← blk s
        ok (cont (it, back s1)) : Result (ControlFlow (Span × Slice U32) (Slice U32))) ⦃ r =>
      ∃ x' l, r = cont (it, x') ∧ x'.val = x.val.setSlice! (256 * i.val) l ∧ Res l 256 g ⦄ := by
  have hR := ROW_val
  have := x.property
  step as ⟨i0, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [hR] at e0 e2
  step as ⟨s, back, s0, s1, s2⟩
  step with hb s ⟨by scalar_tac, fun t ht => by
    rw [s0, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e0, mul_comm]; exact hf t ht⟩ as ⟨o, ho⟩
  exact ⟨_, o.val, rfl, by rw [s2, Slice.setSlice!_val, e0, mul_comm], ho⟩
theorem ntt_rows (hK : IsKernel K ψ odd) (a : Slice U32) (n : Usize) (c : ℕ → ZMod p) (ha : Res a.val (256 * n.val) c) :
    kernel.portable.Portable.ntt_loop ⟨0#usize, n⟩ K a ⦃ r =>
      Res r.val (256 * n.val) fun s => rowValue ψ (fun e => c (256 * (s / 256) + e)) (s % 256) ⦄ := by
  unfold kernel.portable.Portable.ntt_loop
  refine blocks_loop _ 256 _ a _ ha.1 ?_ ?_
  · intro i it it' x hi e hx hb hv
    simp only [kernel.portable.Portable.ntt_loop.body, e, bind_tc_ok]
    refine spec_mono (row_turn (kernel.portable.Portable.forward_row K) i it' x (fun e => c (256 * i.val + e)) _ (by omega)
      (fun t ht => by rw [hv _ (by omega), ha.2 _ (by have := ha.1; omega)]) fun s => Portable.forward_row_spec hK s _) ?_
    rintro _ ⟨x', l, rfl, e', hl⟩
    exact ⟨x', l, rfl, e', hl.congr fun t ht => by
      rw [show (256 * i.val + t) / 256 = i.val by omega, show (256 * i.val + t) % 256 = t by omega]⟩
  · intro it it' x e
    simp [kernel.portable.Portable.ntt_loop.body, e]
theorem intt_rows (hK : IsKernel K ψ odd) (a : Slice U32) (n : Usize) (c : ℕ → ZMod p)
    (ha : Res a.val (256 * n.val) fun s => rowValue ψ (fun e => c (256 * (s / 256) + e)) (s % 256)) :
    kernel.portable.Portable.intt_loop ⟨0#usize, n⟩ K.odd K.p K.inverse K.r K.inverse_row K.twiddles K.inverse_twiddles
      K.matrices K.inverse_matrices a ⦃ r => Res r.val (256 * n.val) fun s => 256 * c s ⦄ := by
  unfold kernel.portable.Portable.intt_loop
  refine blocks_loop _ 256 _ a _ ha.1 ?_ ?_
  · intro i it it' x hi e hx hb hv
    simp only [kernel.portable.Portable.intt_loop.body, e, bind_tc_ok]
    exact row_turn (kernel.portable.Portable.impl.inverse_row K) i it' x (rowValue ψ fun e => c (256 * i.val + e)) _ (by omega)
      (fun t ht => by
        rw [hv _ (by omega), ha.2 _ (by have := ha.1; omega)]
        simp only [show (256 * i.val + t) / 256 = i.val by omega, show (256 * i.val + t) % 256 = t by omega]) fun s => Portable.inverse_row_spec hK s _
  · intro it it' x e
    simp [kernel.portable.Portable.intt_loop.body, e]
/-- The last step of the inverse transform. -/
theorem intt_scale (hK : IsKernel K ψ odd) (a : Slice U32) (k : U64) (n : ℕ) (c : ℕ → ZMod p) (ha : Res a.val n fun s => 256 * c s) :
    (do let i2 ← kernel.portable.Portable.impl.p K
        let i3 ← k % i2
        let i4 ← kernel.portable.Portable.impl.p K
        let i5 ← kernel.mulm i3 K.inverse_row i4
        kernel.portable.Portable.smul K a i5) ⦃ r => Res r.val n fun j => (k.val : ZMod p) * c j ⦄ := by
  have hM := hK.toIsModulus
  have := hK.large
  step as ⟨q, hq⟩
  step as ⟨k1, h1⟩
  step as ⟨q', hq'⟩
  step as ⟨k2, h2⟩
  refine spec_mono (Portable.smul_spec hM a k2 n _ ha) fun r h => h.congr fun j _ => ?_
  rw [h2, hq', ZMod.natCast_mod, Nat.cast_mul, h1, hq, ZMod.natCast_mod]
  linear_combination (k.val * c j : ZMod p) * hK.row
theorem odd_part_nil (h : K.odd.val = []) (a : Slice U32) (m : Slice (alloc.vec.Vec U32)) :
    kernel.portable.Portable.odd_part K a m ⦃ r => r = a ⦄ := by
  unfold kernel.portable.Portable.odd_part kernel.portable.Portable.odd_part_loop
  have hR := ROW_val
  step as ⟨n, en⟩
  refine index_loop _ (fun _ x => x.1 = a) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp [h] at hi) ?_
  rintro it it' ⟨x, s⟩ e rfl
  simp [kernel.portable.Portable.odd_part_loop.body, e]
theorem Portable.ntt_row (hK : IsKernel K ψ []) (a : Slice U32) (f : ℕ → ZMod p) (ha : Res a.val 256 f) :
    kernel.portable.Portable.ntt K a ⦃ r => Res r.val 256 (rowValue ψ f) ⦄ := by
  unfold kernel.portable.Portable.ntt
  have hR := ROW_val
  step as ⟨n, en⟩
  have vn : n.val = 1 := by have := ha.1; rw [en, hR]; simp only [Slice.len_val, Slice.length]; omega
  step with ntt_rows hK a n f (by rw [vn]; exact ha) as ⟨b, hb⟩
  refine spec_mono (odd_part_nil (by simpa using hK.primes) b _) ?_
  rintro _ rfl
  rw [vn] at hb
  exact hb.congr fun s hs => by simp only [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, Nat.mul_zero, Nat.zero_add]
theorem Portable.intt_row (hK : IsKernel K ψ []) (a : Slice U32) (k : U64) (f : ℕ → ZMod p) (ha : Res a.val 256 (rowValue ψ f)) :
    kernel.portable.Portable.intt K a k ⦃ r => Res r.val 256 fun j => (k.val : ZMod p) * f j ⦄ := by
  unfold kernel.portable.Portable.intt
  have hR := ROW_val
  step with odd_part_nil (by simpa using hK.primes) as ⟨b, hb⟩
  subst hb
  step as ⟨n, en⟩
  have vn : n.val = 1 := by have := ha.1; rw [en, hR]; simp only [Slice.len_val, Slice.length]; omega
  step with intt_rows hK b n f (by
    rw [vn]
    exact ha.congr fun s hs => by simp only [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, Nat.mul_zero, Nat.zero_add]) as ⟨d, hd⟩
  rw [vn] at hd
  exact intt_scale hK d k _ f hd

/-- The two matrices of the odd part, on the row 10 a + b: first along a, and then along b. -/
def oddPart (M M' : ℕ → ℕ → ZMod p) (f : ℕ → ZMod p) (s : ℕ) : ZMod p :=
  ∑ b ∈ range 10, M' (s / 256 % 10) b * ∑ a ∈ range 6, M (s / 2560) a * f (256 * (10 * a + b) + s % 256)
theorem odd_part_two (hK : IsModulus K p) (h : K.odd.val.map (·.val) = [7, 11]) (a : Slice U32) (m : Slice (alloc.vec.Vec U32))
    (f : ℕ → ZMod p) (M M' : ℕ → ℕ → ZMod p) (ha : Res a.val 15360 f) (hm : m.val.length = 2) (h0 : IsAxis m.val[0]!.val 6 M)
    (h1 : IsAxis m.val[1]!.val 10 M') : kernel.portable.Portable.odd_part K a m ⦃ r => Res r.val 15360 (oddPart M M' f) ⦄ := by
  unfold kernel.portable.Portable.odd_part kernel.portable.Portable.odd_part_loop
  have hR := ROW_val
  have hl : K.odd.val.length = 2 := by simpa using congrArg List.length h
  have o (i : ℕ) (hi : i < K.odd.val.length) : K.odd.val[i].val = [7, 11].getD i 0 := by
    rw [← h, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have o0 : (K.odd.val[0]'(by omega)).val = 7 := o 0 _
  have o1 : (K.odd.val[1]'(by omega)).val = 11 := o 1 _
  step as ⟨n, en⟩
  have vn : n.val = 60 := by have := ha.1; rw [en, hR]; simp only [Slice.len_val, Slice.length]; omega
  let g (s : ℕ) : ZMod p := ∑ a ∈ range 6, M (s / 2560) a * f (256 * (10 * a + s / 256 % 10) + s % 256)
  refine index_loop _ (fun k x => (k = 0 ∧ Res x.1.val 15360 f ∧ x.2.val = 60) ∨ (k = 1 ∧ Res x.1.val 15360 g ∧ x.2.val = 10) ∨
    k = 2 ∧ Res x.1.val 15360 (oddPart M M' f)) _ _ _ _ (by simp) (.inl ⟨rfl, ha, vn⟩) ?_ ?_
  · rintro i it it' ⟨x, st⟩ hi e hI
    have hi' : i.val < 2 := by simpa [hl] using hi
    simp only [kernel.portable.Portable.odd_part_loop.body, e, bind_tc_ok]
    step as ⟨r, er⟩
    rcases hI with ⟨q, hx, hs⟩ | ⟨q, hx, hs⟩ | ⟨q, -⟩
    · simp only [q] at er
      have vr : r.val = 7 := er ▸ o0
      step as ⟨d, ed⟩
      step as ⟨s1, es⟩
      step with read_spec as ⟨v, ev⟩
      have vd : d.val = 6 := by omega
      have vs : s1.val = 10 := by rw [es, vd]; dsimp only at hs; omega
      step with Portable.axis_spec hK x s1 d (alloc.vec.Vec.deref v) 1 f M (by omega) (by omega) (by rw [vd, vs]; exact hx)
        (by rw [vd, ev, q]; simpa [alloc.vec.Vec.deref] using h0) as ⟨y, hy⟩
      rw [vd, vs] at hy
      refine ⟨_, rfl, .inr (.inl ⟨by omega, hy.congr fun s hs => sum_congr rfl fun k hk => ?_, vs⟩)⟩
      congr 2 <;> omega
    · simp only [q] at er
      have vr : r.val = 11 := er ▸ o1
      step as ⟨d, ed⟩
      step as ⟨s1, es⟩
      step with read_spec as ⟨v, ev⟩
      have vd : d.val = 10 := by omega
      have vs : s1.val = 1 := by rw [es, vd]; dsimp only at hs; omega
      step with Portable.axis_spec hK x s1 d (alloc.vec.Vec.deref v) 6 g M' (by omega) (by omega) (by rw [vd, vs]; exact hx)
        (by rw [vd, ev, q]; simpa [alloc.vec.Vec.deref] using h1) as ⟨y, hy⟩
      rw [vd, vs] at hy
      refine ⟨_, rfl, .inr (.inr ⟨by omega, hy.congr fun s hs => sum_congr rfl fun k hk => ?_⟩)⟩
      have hk := mem_range.1 hk
      refine congrArg₂ _ (by congr 1; omega) (sum_congr rfl fun a _ => ?_)
      congr 2 <;> omega
    · omega
  · rintro it it' ⟨x, st⟩ e hI
    simp only [kernel.portable.Portable.odd_part_loop.body, e, bind_tc_ok, spec_ok]
    have : (alloc.vec.Vec.len K.odd).val = 2 := by simpa using hl
    rcases hI with ⟨q, -⟩ | ⟨q, -⟩ | ⟨-, hx⟩
    · omega
    · omega
    · exact ⟨_, rfl, hx⟩

theorem sum_range_blocks {S : Type} [AddCommMonoid S] (m n : ℕ) (F : ℕ → S) :
    ∑ k ∈ range (m * n), F k = ∑ i ∈ range m, ∑ j ∈ range n, F (n * i + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm]
/-- The transform of the small ring is the odd part of the transforms of the rows. -/
theorem wholeValue_eq (c : ℕ → ZMod p) (s : ℕ) : wholeValue ψ z u c s = oddPart (forwardAxis 7 z) (forwardAxis 11 u)
    (fun s => rowValue ψ (fun e => c (256 * (s / 256) + e)) (s % 256)) s := by
  rw [wholeValue, valueAt, sum_range_blocks 60 256, sum_range_blocks 6 10, sum_comm, oddPart]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hb := mem_range.1 hb
  have ha := mem_range.1 ha
  rw [rowValue, mul_sum, mul_sum, show (256 * (10 * a + b) + s % 256) / 256 = 10 * a + b by omega,
    show (256 * (10 * a + b) + s % 256) % 256 = s % 256 by omega]
  refine sum_congr rfl fun e he => ?_
  have he := mem_range.1 he
  rw [show (256 * (10 * a + b) + e) % 256 = e by omega, show (256 * (10 * a + b) + e) / 2560 = a by omega,
    show (256 * (10 * a + b) + e) / 256 % 10 = b by omega]
  simp only [forwardAxis, generator, if_true, show ¬ (11 = 7) by omega, if_false, pow_add, pow_mul]
  ring
theorem Portable.ntt_whole (hK : IsKernel K ψ [(7, z), (11, u)]) (a : Slice U32) (c : ℕ → ZMod p) (ha : Res a.val 15360 c) :
    kernel.portable.Portable.ntt K a ⦃ r => Res r.val 15360 (wholeValue ψ z u c) ⦄ := by
  unfold kernel.portable.Portable.ntt
  have hR := ROW_val
  step as ⟨n, en⟩
  have vn : n.val = 60 := by have := ha.1; rw [en, hR]; simp only [Slice.len_val, Slice.length]; omega
  step with ntt_rows hK a n c (by rw [vn]; exact ha) as ⟨b, hb⟩
  rw [vn] at hb
  have d : (alloc.vec.Vec.deref K.matrices).val = K.matrices.val := by simp [alloc.vec.Vec.deref]
  exact spec_mono (odd_part_two hK.toIsModulus hK.primes b _ _ _ _ hb (d ▸ hK.forward.1) (d ▸ hK.forward.2 0 (by simp))
    (d ▸ hK.forward.2 1 (by simp))) fun r h => h.congr fun s _ => (wholeValue_eq c s).symm

/-- The powers of a primitive root other than 1 add up to -1. -/
theorem sum_powers [Fact p.Prime] {r : ℕ} {ω : ZMod p} (h : IsPrimitiveRoot ω r) (hr : 1 < r) (e : ℕ → ℕ)
    (he : (range (r - 1)).val.map (fun a => e a % r) = (Ico 1 r).val) : ∑ a ∈ range (r - 1), ω ^ e a = -1 := by
  have h0 := h.geom_sum_eq_zero hr
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), pow_zero, zero_add] at h0
  have : ∑ a ∈ range (r - 1), ω ^ e a = ∑ i ∈ Ico 1 r, ω ^ i := by
    rw [sum_eq_multiset_sum (Ico 1 r), ← he, Multiset.map_map, ← sum_eq_multiset_sum]
    exact sum_congr rfl fun a _ => pow_eq_pow_mod _ h.pow_eq_one
  linear_combination this + h0
/-- The inverse matrix undoes the forward matrix. -/
theorem inverse_forward [Fact p.Prime] {r : ℕ} {ω : ZMod p} (h : IsPrimitiveRoot ω r) (hr : r = 7 ∨ r = 11) (hp : 11 < p)
    (j : ℕ) (hj : j < r - 1) (F : ℕ → ZMod p) :
    ∑ a ∈ range (r - 1), inverseAxis r ω j a * ∑ k ∈ range (r - 1), forwardAxis r ω a k * F k = F j := by
  have r1 : 1 < r := by omega
  have r0 : (r : ZMod p) ≠ 0 := fun q => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).1 q)
    omega
  have facts : ∀ r ∈ [7, 11], ∀ j < r - 1, ∀ k < r - 1,
      (range (r - 1)).val.map (fun a => generator r ^ (a + k) % r) = (Ico 1 r).val ∧
      (j ≠ k → (range (r - 1)).val.map (fun a => (r - generator r ^ (j + a) % r + generator r ^ (a + k)) % r) = (Ico 1 r).val) ∧
      (j = k → ∀ a < r - 1, (r - generator r ^ (j + a) % r + generator r ^ (a + k)) % r = 0) := by decide +kernel
  have one (k : ℕ) (hk : k < r - 1) :
      ∑ a ∈ range (r - 1), inverseAxis r ω j a * forwardAxis r ω a k = if j = k then 1 else 0 := by
    obtain ⟨f1, f2, f3⟩ := facts r (by simpa using hr) j hj k hk
    have s : ∑ a ∈ range (r - 1), inverseAxis r ω j a * forwardAxis r ω a k =
        (∑ a ∈ range (r - 1), ω ^ (r - generator r ^ (j + a) % r + generator r ^ (a + k)) -
          ∑ a ∈ range (r - 1), ω ^ generator r ^ (a + k)) * (r : ZMod p)⁻¹ := by
      rw [← sum_sub_distrib, sum_mul]
      exact sum_congr rfl fun a _ => by rw [inverseAxis, forwardAxis, pow_add ω]; ring
    rw [s, sum_powers h r1 _ f1]
    split_ifs with c
    · rw [sum_congr rfl fun a ha => (pow_eq_pow_mod _ h.pow_eq_one).trans (by rw [f3 c a (mem_range.1 ha), pow_zero]),
        sum_const, card_range, nsmul_one, Nat.cast_sub r1.le, Nat.cast_one, sub_neg_eq_add, sub_add_cancel, mul_inv_cancel₀ r0]
    · rw [sum_powers h r1 _ (f2 c), sub_self, zero_mul]
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]
  rw [sum_congr rfl fun k hk => by rw [one k (mem_range.1 hk)]]
  simp [hj]
theorem Portable.intt_whole (hK : IsKernel K ψ [(7, z), (11, u)]) (a : Slice U32) (k : U64) (c : ℕ → ZMod p)
    (ha : Res a.val 15360 (wholeValue ψ z u c)) :
    kernel.portable.Portable.intt K a k ⦃ r => Res r.val 15360 fun j => (k.val : ZMod p) * c j ⦄ := by
  unfold kernel.portable.Portable.intt
  have hR := ROW_val
  have := Fact.mk hK.prime
  have d : (alloc.vec.Vec.deref K.inverse_matrices).val = K.inverse_matrices.val := by simp [alloc.vec.Vec.deref]
  step with odd_part_two hK.toIsModulus hK.primes a (alloc.vec.Vec.deref K.inverse_matrices) _ _ _ ha (d ▸ hK.backward.1)
    (d ▸ hK.backward.2 0 (by simp)) (d ▸ hK.backward.2 1 (by simp)) as ⟨b, hb⟩
  step as ⟨n, en⟩
  have vn : n.val = 60 := by have := hb.1; rw [en, hR]; simp only [Slice.len_val, Slice.length]; omega
  have hb' : Res b.val (256 * n.val) fun s => rowValue ψ (fun e => c (256 * (s / 256) + e)) (s % 256) := by
    rw [vn]
    refine hb.congr fun s hs => ?_
    generalize hR : (fun s => rowValue ψ (fun e => c (256 * (s / 256) + e)) (s % 256)) = R
    have e (a b : ℕ) (hb : b < 10) : wholeValue ψ z u c (256 * (10 * a + b) + s % 256) = ∑ a' ∈ range 6, forwardAxis 7 z a a' *
        ∑ b' ∈ range 10, forwardAxis 11 u b b' * R (256 * (10 * a' + b') + s % 256) := by
      rw [wholeValue_eq, hR, oddPart, show (256 * (10 * a + b) + s % 256) % 256 = s % 256 by omega,
        show (256 * (10 * a + b) + s % 256) / 2560 = a by omega, show (256 * (10 * a + b) + s % 256) / 256 % 10 = b by omega]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have e7 := inverse_forward (hK.roots (7, z) (by simp)) (.inl rfl) hK.large (s / 2560) (by omega)
    have e11 := inverse_forward (hK.roots (11, u) (by simp)) (.inr rfl) hK.large (s / 256 % 10) (by omega)
      fun b' => R (256 * (10 * (s / 2560) + b') + s % 256)
    rw [show 256 * (10 * (s / 2560) + s / 256 % 10) + s % 256 = s by omega] at e11
    refine Eq.trans (sum_congr rfl fun b hb => ?_) (e11.trans (congrFun hR s).symm)
    refine congrArg _ (Eq.trans (sum_congr rfl fun a _ => ?_)
      (e7 fun a' => ∑ b' ∈ range 10, forwardAxis 11 u b b' * R (256 * (10 * a' + b') + s % 256)))
    rw [e a b (mem_range.1 hb)]
    rfl
  step with intt_rows hK b n c hb' as ⟨w, hw⟩
  rw [vn] at hw
  exact intt_scale hK w k _ c hw

end Refine.GraupelFhe
