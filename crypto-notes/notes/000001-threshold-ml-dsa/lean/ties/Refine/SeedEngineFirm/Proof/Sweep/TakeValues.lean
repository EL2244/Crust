import Refine.SeedEngineFirm.Proof.Sweep.Cells
import Refine.SeedEngineFirm.Proof.Sweep.Packs
/-! # take for residues -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {ι : Type} {m len planes : ℕ} {e : small.Small} {I : Finset ι} {w w' : ι → Weights} {x : ι → ℕ → ℕ} {u : Units} {y : Weights}

theorem scale_q (hu : IsUnits m u y) (kind : Usize) (hk : kind ≠ 2#usize) (out : alloc.vec.Vec U32) {s : ℕ → Fq} (h : ∀ j < out.val.length, IsQ out.val[j]! (s j)) :
    Drawn.take_loop0 ⟨0#usize, out.len⟩ u kind out ⦃ r => r.val.length = out.val.length ∧ ∀ j < out.val.length, IsQ r.val[j]! (s j * y.q) ⦄ := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  unfold Drawn.take_loop0
  refine spec_mono (put_loop (fun s : Units × alloc.vec.Vec U32 => s.2.val) (·.val) (·.1 = (u1, u2, u3, u4, u5)) _ (fun j v => IsQ v (s j * y.q)) 0 _ _
    (by simp) rfl ?_ ?_) fun r h => ⟨h.1, fun j hj => by simpa using h.2.1 j (by simpa using hj)⟩
  · rintro i it it' ⟨_, v⟩ hi nx l rfl g
    simp only [zero_add, vec_len_val] at hi l g ⊢
    simp only [Drawn.take_loop0.body, nx, bind_tc_ok, if_neg hk, uncurry_apply_pair, bind_assoc]
    refine spec_bind (cell_spec v i (by omega)) fun a ha => spec_bind (mulQ_spec _ _ (ha ▸ g ▸ h _ hi) hu.2.1) fun b hb => ?_
    try simp only [uncurry_apply_pair]
    step as ⟨_, back, _, hback⟩
    exact ⟨_, _, rfl, rfl, by rw [hback, alloc.vec.Vec.set_val_eq], hb⟩
  · rintro it it' ⟨_, v⟩ nx
    simp only [Drawn.take_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem scale_s (hu : IsUnits m u y) (out : alloc.vec.Vec U32) {s : ℕ → Fs} (h : ∀ j < out.val.length, IsS out.val[j]! (s j)) :
    Drawn.take_loop0 ⟨0#usize, out.len⟩ u 2#usize out ⦃ r => r.val.length = out.val.length ∧ ∀ j < out.val.length, IsS r.val[j]! (s j * y.s) ⦄ := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  unfold Drawn.take_loop0
  refine spec_mono (put_loop (fun s : Units × alloc.vec.Vec U32 => s.2.val) (·.val) (·.1 = (u1, u2, u3, u4, u5)) _ (fun j v => IsS v (s j * y.s)) 0 _ _
    (by simp) rfl ?_ ?_) fun r h => ⟨h.1, fun j hj => by simpa using h.2.1 j (by simpa using hj)⟩
  · rintro i it it' ⟨_, v⟩ hi nx l rfl g
    simp only [zero_add, vec_len_val] at hi l g ⊢
    simp only [Drawn.take_loop0.body, nx, bind_tc_ok, if_true, uncurry_apply_pair, bind_assoc]
    refine spec_bind (cell_spec v i (by omega)) fun a ha => spec_bind (fp.mul_spec _ _ (ha ▸ g ▸ h _ hi) hu.2.2.1) fun b hb => ?_
    try simp only [uncurry_apply_pair]
    step as ⟨_, back, _, hback⟩
    exact ⟨_, _, rfl, rfl, by rw [hback, alloc.vec.Vec.set_val_eq], hb⟩
  · rintro it it' ⟨_, v⟩ nx
    simp only [Drawn.take_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem scale_g (hu : IsUnits m u y) (n : Usize) (out : alloc.vec.Vec U64) (hn : out.val.length = n.val) {s : ℕ → Large.Fp}
    (h : ∀ j < n.val, Large.IsP out.val[j]! (s j)) : Drawn.take_broad_loop0 ⟨0#usize, n⟩ (some u) out
      ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, Large.IsP r.val[j]! (s j * y.g) ⦄ := by
  unfold Drawn.take_broad_loop0
  refine spec_mono (put_loop (·.val) (·.val) (fun _ => True) _ (fun j v => Large.IsP v (s j * y.g)) 0 _ _
    (by omega) trivial ?_ ?_) fun r h => ⟨h.1.trans hn, fun j hj => by simpa using h.2.1 j hj⟩
  · rintro i it it' v hi nx l - g
    simp only [zero_add] at g ⊢
    simp only [Drawn.take_broad_loop0.body, nx, bind_tc_ok, lift, core.option.Option.unwrap_or]
    refine spec_bind (cell_spec v i (by omega)) fun a ha => ?_
    refine spec_bind (Pₘ := (· = u)) ((spec_ok _).2 rfl) ?_
    rintro u rfl
    obtain ⟨u1, u2, u3, u4, u5⟩ := u
    refine spec_bind (Large.mulP _ _ (ha ▸ g ▸ h _ hi) hu.2.2.2.2) fun b hb => ?_
    try simp only [uncurry_apply_pair]
    step as ⟨_, back, _, hback⟩
    exact ⟨_, _, rfl, by rw [hback, alloc.vec.Vec.set_val_eq], hb⟩
  · rintro it it' v nx
    simp only [Drawn.take_broad_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩

/-- v[a..a + n].to_vec() -/
theorem cut_out {T β : Type} [Inhabited T] (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) (a n : Usize)
    (h : a.val + n.val ≤ v.val.length) {f : alloc.vec.Vec T → Result β} {post : β → Prop}
    (hf : ∀ s : alloc.vec.Vec T, s.val.length = n.val → (∀ j < n.val, s.val[j]! = v.val[a.val + j]!) → f s ⦃ post ⦄) :
    (do let b ← a + n
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v { start := a, «end» := b }
        let out ← alloc.slice.Slice.to_vec inst s
        f out) ⦃ post ⦄ := by
  have := v.property
  step as ⟨b, hb⟩
  refine spec_bind (range_vec v a b (by omega) (by omega)) fun s ⟨h1, h2⟩ => spec_bind (toVec_spec inst hc s) fun out ho =>
    hf out (by rw [ho]; omega) fun j hj => by rw [ho, h1, get_part _ _ (by omega)]
theorem scaled_sum {R : Type} [CommRing R] {a a' : ι → R} {c : R} (h : ∀ r, a' r = c * a r) (z : ι → R) : (∑ r ∈ I, a r * z r) * c = ∑ r ∈ I, a' r * z r := by
  rw [sum_mul]; exact sum_congr rfl fun r _ => by rw [h]; ring
theorem cast_get {R : Type} [CommRing R] {ty} (l : List (UScalar ty)) (a : ℕ) {n c : ℕ} (h : c < n) :
    ((((nats l).drop a).take n)[c]! : R) = (l[a + c]!).val := by rw [get_part _ _ h, Gr.nats_at]

theorem typed_q {ring : Ring} (hc : unitClass ring = 1) (out : alloc.vec.Vec U32) {count : ℕ} (wide : Bool) (hl : out.val.length = rowUnits m ring count false)
    (h : ∀ j < out.val.length, IsQ out.val[j]! (∑ r ∈ I, (w r).q * x r j)) : firm.sweep.typed ring out
      ⦃ d => IsVec m planes ring count d (combine ring count I w fun r => rowOf m ring count wide (x r)) ⦄ := by
  cases ring <;> simp only [unitClass, reduceCtorEq, OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat] at hc <;> simp only [rowUnits] at hl
  · rw [typed_same out (.inl rfl), comb_q]
    exact (spec_ok _).2 ((isVec_q _ _).2 ⟨hl, hl ▸ h⟩)
  · refine spec_mono (typed_f (m := m) out (all_of_get fun j hj => (h j hj).1) hl) fun d hd => IsVec.other (m := m) (planes := 1) ?_ (by simp) m planes
    rw [comb_f, map_range_congr fun l hl' => ?_]
    · exact hd
    have := by_coeffs (I := I) (AdjoinRoot.of _ : Fq →+* F) genF 11 (w · |>.q) fun r c => x r (11 * l + c)
    simp only [pieceF, Residue.fOf_eq, List.length_map, List.length_range, List.length_take, List.length_drop, nats_length]
    rw [min_eq_left (by omega)]
    refine (sum_congr rfl fun r _ => ?_).trans (this.symm.trans (sum_congr rfl fun c hc => ?_))
    · exact congrArg _ (sum_congr rfl fun c hc => by simp [mem_range.1 hc])
    · rw [cast_get _ _ (mem_range.1 hc), ← (h _ (by have := mem_range.1 hc; omega)).2]
      exact congrArg (· * _) (Residue.inF_res _)
theorem typed_s {ring : Ring} (hc : unitClass ring = 2) (out : alloc.vec.Vec U32) {count : ℕ} (wide : Bool) (hl : out.val.length = rowUnits m ring count false)
    (h : ∀ j < out.val.length, IsS out.val[j]! (∑ r ∈ I, (w r).s * x r j)) : firm.sweep.typed ring out
      ⦃ d => IsVec m planes ring count d (combine ring count I w fun r => rowOf m ring count wide (x r)) ⦄ := by
  cases ring <;> simp only [unitClass, reduceCtorEq, OfNat.ofNat_eq_ofNat, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff] at hc <;>
    simp only [rowUnits, Bool.false_eq_true, if_false] at hl
  · rw [typed_same out (.inr rfl), comb_s]
    exact (spec_ok _).2 ((isVec_s _ _).2 ⟨hl, hl ▸ h⟩)
  · refine spec_mono (typed_p (m := m) out (all_of_get fun j hj => (h j hj).1) hl) fun d hd => IsVec.other (m := m) (planes := 1) ?_ (by simp) m planes
    rw [comb_p, map_range_congr fun l hl' => ?_]
    · exact hd
    have := by_coeffs (I := I) (AdjoinRoot.of _ : Fs →+* P26) genP 26 (w · |>.s) fun r c => x r (26 * l + c)
    simp only [pOf_eq, List.length_map, List.length_range, List.length_take, List.length_drop, nats_length]
    rw [min_eq_left (by omega)]
    refine (sum_congr rfl fun r _ => ?_).trans (this.symm.trans (sum_congr rfl fun c hc => ?_))
    · exact congrArg _ (sum_congr rfl fun c hc => by simp [mem_range.1 hc])
    · rw [cast_get _ _ (mem_range.1 hc), ← (h _ (by have := mem_range.1 hc; omega)).2]
      exact congrArg (· * _) (map_natCast _ _)
theorem typed_g {ring : Ring} (hc : unitClass ring = 4) (out : alloc.vec.Vec U64) {count : ℕ} (wide : Bool) (hl : out.val.length = rowUnits m ring count wide)
    (h : ∀ j < out.val.length, Large.IsP out.val[j]! (∑ r ∈ I, (w r).g * x r j)) : firm.sweep.typed_large ring out
      ⦃ d => IsVec m planes ring count d (combine ring count I w fun r => rowOf m ring count wide (x r)) ⦄ := by
  cases ring <;> simp only [unitClass, reduceCtorEq, OfNat.ofNat_eq_ofNat, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff] at hc <;>
    simp only [rowUnits] at hl
  · simp only [firm.sweep.typed_large, ringEq_eq, decide_true, bind_tc_ok, if_true]
    rw [comb_g]
    exact (spec_ok _).2 ((isVec_g _ _).2 ⟨hl, hl ▸ h⟩)
  · refine spec_mono (typed_six (m := m) out (all_of_get fun j hj => (h j hj).1) hl) fun d hd => IsVec.other (m := m) (planes := 1) ?_ (by simp) m planes
    rw [comb_six, map_range_congr fun l hl' => ?_]
    · exact hd
    have := by_coeffs (I := I) (AdjoinRoot.of _ : Large.Fp →+* Large.Six) Large.genS 6 (w · |>.g) fun r c => x r (6 * l + c)
    simp only [Large.sixFrom]
    refine (sum_congr rfl fun r _ => ?_).trans (this.symm.trans (sum_congr rfl fun c hc => ?_))
    · exact congrArg _ (sum_congr rfl fun c hc => by simp [mem_range.1 hc])
    · rw [get_drop, Gr.nats_at, ← (h _ (by have := mem_range.1 hc; omega)).2]
      exact congrArg (· * _) (map_natCast _ _)

end Refine.SeedEngineFirm.Proof.Pass
