import Refine.Gauss.Main
/-! # Two runs on the code

The shape at the variance 1/4 in both parts is made, and it draws on 320 blocks of one byte. On zeros all lanes tie with
the threshold of cell 0, so the draw fails. On the byte 255 no lane ties, so the draw is good. The premises of the claims
can thus be met, and the flag takes both values. Planes draws five polynomials at the variance 4,096. The last theorem runs
the models of num-bigint on the cases that the tests of ext.rs run on the crate itself. -/
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Rime.Lemmas.Sampler

/-- n copies of a value. -/
def copies {T : Type} (n : Usize) (x : T) : Slice T := (Array.repeat n x).to_slice
theorem copies_length {T : Type} (n : Usize) (x : T) : (copies n x).val.length = n.val := by simp [copies]
def run (x : U8) : Result Bool := do
  let s ← Shape.new (64#u64, 256#u64) (64#u64, 256#u64) 5#usize 6#usize
  let r ← Shape.sample s (copies 320#usize (Array.repeat 136#usize x)) (copies 5#usize (Array.repeat 256#usize 0#i32))
    (copies 6#usize (Array.repeat 256#usize 0#i32))
  ok r.1
theorem run_spec (x : U8) : run x ⦃ good =>
    good = !fails 5 6 (bit 5 (List.replicate 320 (Array.repeat 136#usize x))) (blk 64 256) (blk 64 256) ⦄ := by
  unfold run
  refine spec_bind (new_spec _ _ _ _ (by decide +kernel)) fun s hs => ?_
  refine spec_bind (sample_spec hs _ _ _ (copies_length ..) (copies_length ..) (copies_length ..)) fun r hr => ?_
  rw [spec_ok, hr.flag]
  simp only [copies, Array.val_to_slice, Array.repeat_val]
  rfl
theorem ends : ((blk 64 256).thr.getD 0 0).fdiv (2 ^ 60) = 0 ∧ ((blk 64 256).thr.getD 255 0).fdiv (2 ^ 60) = 0 := by
  decide +kernel
theorem bit_copies (x : U8) (b : Bool) (h : ∀ c < 8, x.val.testBit c = b) {i p : ℕ} (hi : i < 64) (hp : p < 5440) :
    bit 5 (List.replicate 320 (Array.repeat 136#usize x)) i p = b := by
  have e : ∀ (n j : ℕ) (y : Block), j < n → (List.replicate n y)[j]! = y := fun n j y h => by simp [h]
  rw [bit, decide_eq_true ⟨hi, by omega⟩, Bool.true_and, e _ _ _ (by omega), repeat_at _ _ (p / 8 % 136) (Nat.mod_lt _ (by decide)),
    h _ (Nat.mod_lt _ (by decide))]
theorem reads (x : U8) (b : Bool) (h : ∀ c < 8, x.val.testBit c = b) {i g : ℕ} (hi : i < 64) (hg : g < 44) :
    index 44 (bit 5 (List.replicate 320 (Array.repeat 136#usize x)) i) g = num (fun _ => b) 8 ∧
    high 44 (bit 5 (List.replicate 320 (Array.repeat 136#usize x)) i) g = num (fun _ => b) 36 := by
  rw [index, high, bitsNat_eq, bitsNat_eq]
  exact ⟨num_congr fun t ht => bit_copies x b h hi (by omega), num_congr fun t ht => bit_copies x b h hi (by omega)⟩
theorem witness : run 0#u8 ⦃ good => good = false ⦄ ∧ run 255#u8 ⦃ good => good = true ⦄ := by
  refine ⟨spec_mono (run_spec _) fun _ h => ?_, spec_mono (run_spec _) fun _ h => ?_⟩ <;> rw [h, Bool.not_eq_eq_eq_not]
  · refine List.any_eq_true.2 ⟨0, by decide, decide_eq_true ?_⟩
    rw [List.filter_eq_self.2 fun g hg => ?_]
    · decide
    · have := reads 0#u8 false (by decide) (i := 0) (by decide) (List.mem_range.1 hg)
      rw [ite_self, tied, show 4 * (5 + 6) = 44 from rfl, this.1, this.2, show num (fun _ => false) 8 = 0 by decide, ends.1]
      decide
  · refine List.any_eq_false.2 fun i hi => ?_
    rw [List.filter_eq_nil_iff.2 fun g hg => ?_]
    · decide
    · have := reads 255#u8 true (by decide) (List.mem_range.1 hi) (List.mem_range.1 hg)
      rw [ite_self, tied, show 4 * (5 + 6) = 44 from rfl, this.1, this.2, show num (fun _ => true) 8 = 255 by decide, ends.2]
      decide
theorem witness_planes : (do
    let s ← Planes.new (4096#u64, 1#u64) 5#usize
    Planes.sample s (copies 7616#usize 0#u64) (copies 5#usize (Array.repeat 256#usize 0#i32))) ⦃ r => r.2.val.length = 5 ⦄ :=
  spec_bind (planes_new_spec _ _ (by decide +kernel)) fun _ hs =>
    spec_mono (planes_sample_spec hs _ _ (by rw [copies_length]; exact hs.fits.2.2.2) (copies_length ..)) fun _ h => h.1
theorem integers :
    (∀ x ∈ [(7, 2, 3, 1), (-7, 2, -3, -1), (7, -2, -3, 1), (-7, -2, 3, -1), ((-6, 2, -3, 0) : ℤ × ℤ × ℤ × ℤ)],
      ext.quotient x.1 x.2.1 = ok x.2.2.1 ∧ ext.remainder x.1 x.2.1 = ok x.2.2.2) ∧
    (∀ x ∈ [(5, 1#usize, 2), (-5, 1#usize, -3), (-4, 2#usize, -1), ((-1, 250#usize, -1) : ℤ × Usize × ℤ)],
      ext.shr x.1 x.2.1 = ok x.2.2) ∧
    (do let a ← ext.shl (-3) 200#usize; ext.shr a 199#usize) = ok (-6) ∧
    (do let a ← ext.mul (-3) 5; let b ← ext.big 2#u64; let c ← ext.copy (-9); let d ← ext.add b c; ext.sub a d) = ok (-8) ∧
    (ext.sign (-3) = ok (-1)#i8 ∧ ext.sign 0 = ok 0#i8 ∧ ext.sign 3 = ok 1#i8) ∧
    ext.word (2 ^ 128 - 1) = ok core.num.U128.MAX ∧ ext.quotient 1 0 = fail .panic ∧ ext.remainder 1 0 = fail .panic ∧
    ext.word (-1) = fail .panic ∧ ext.word (2 ^ 128) = fail .panic := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ext.shl, ext.mul, ext.big,
    ext.copy, ext.add, bind_tc_ok]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
end Refine.Gauss
