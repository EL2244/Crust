import NistP.Small.Aeneas.Numbers
import NistP.Small.Aeneas.Api
/-! # The small exported functions, and other.rs against the models of arch -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result
variable {L : Usize}

/-! ## other.rs -/

theorem wide (x : U64) : (UScalar.cast .U128 x).val = x.val := by simp
theorem pair_eq {a b : U64} {m n : ℕ} (h1 : a.val = m % 2 ^ 64) (h2 : b.val = n % 2 ^ 64) : (a, b) = (⟨.ofNat 64 m⟩, ⟨.ofNat 64 n⟩) :=
  Prod.ext (UScalar.eq_of_val_eq (h1.trans (BitVec.toNat_ofNat ..).symm)) (UScalar.eq_of_val_eq (h2.trans (BitVec.toNat_ofNat ..).symm))

/-- STATUS: for a carry of 0 or 1, adc of other.rs is the model of the intrinsic. -/
theorem other_adc (x y c : U64) (h : c.val ≤ 1) : other.adc x y c = arch.adc x y c := by
  have : other.adc x y c ⦃ r => r.1.val = (x.val + y.val + c.val) % 2 ^ 64 ∧ r.2.val = (x.val + y.val + c.val) / 2 ^ 64 % 2 ^ 64 ⦄ := by
    unfold other.adc; step*
    simp only [*, wide, UScalar.cast_val_eq (tgt_ty := .U64), Nat.shiftRight_eq_div_pow, UScalarTy.numBits, and_self]
  obtain ⟨⟨a, b⟩, e, h1, h2⟩ := spec_imp_exists this
  rw [e, arch.adc, if_pos h, pair_eq h1 h2]

/-- STATUS: for a borrow of 0 or 1, sbb of other.rs is the model of the intrinsic. -/
theorem other_sbb (x y c : U64) (h : c.val ≤ 1) : other.sbb x y c = arch.sbb x y c := by
  have : other.sbb x y c ⦃ r => r.1.val = (x.val + 2 ^ 64 - y.val - c.val) % 2 ^ 64 ∧ r.2.val = (if x.val < y.val + c.val then 1 else 0) % 2 ^ 64 ⦄ := by
    have := x.hBounds; have := y.hBounds
    unfold other.sbb; step*
    simp only [*, UScalar.val_and, core.num.U128.wrapping_sub_val_eq, wide, UScalar.cast_val_eq (tgt_ty := .U64), Nat.shiftRight_eq_div_pow, UScalarTy.numBits, UScalar.size, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod] at *
    split <;> omega
  obtain ⟨⟨a, b⟩, e, h1, h2⟩ := spec_imp_exists this
  rw [e, arch.sbb, if_pos h, pair_eq h1 h2]

/-- STATUS: the rest does what the models do, for one value of the unknowns: no assembly, no bit reported. -/
theorem other_rest (x : U64) : other.opaque x = arch.opaque x ∧ other.prefetch_line x = arch.prefetch_line x ∧ other.clear_registers x = arch.clear_registers x ∧
    other.leave x = arch.leave x ∧ other.drain = arch.drain ∧ other.clear_x18 = arch.clear_x18 ∧ other.enter x = ok 1#u64 ∧ other.detect = ok 0#u32 ∧ other.ASSEMBLY = 0#u32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by unfold other.ASSEMBLY; rfl⟩

/-! ## Points and signatures -/

def Splits (b : Slice U8) : Res (Std.Array (Std.Array U8 L) 2#usize) → Prop
  | .Ok x => b.length = 2 * L.val ∧ half x 0 = (bl b.val).take L.val ∧ half x 1 = (bl b.val).drop L.val
  | .Err _ => b.length ≠ 2 * L.val

/-- STATUS: Point::try_from splits a slice as `Splits` says. -/
theorem point_try_from (h : 2 * L.val ≤ Usize.max) (b) : curve.Point.Insts.CoreConvertTryFromShared0SliceU8Error.try_from L b ⦃ Splits b ⦄ := by
  unfold curve.Point.Insts.CoreConvertTryFromShared0SliceU8Error.try_from curve.check
  step as ⟨i, hi⟩
  by_cases c : b.len = i
  · have e : b.length = 2 * L.val := by scalar_tac
    simp only [c, decide_true, if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨s, s1, s2⟩; step as ⟨r, hr⟩
    cases r; swap; · exact absurd s2 hr
    simp only [core.result.Result.unwrap, bind_tc_ok]
    step as ⟨t, t1, t2⟩; step as ⟨r, hq⟩
    cases r; swap; · exact absurd (by scalar_tac) hq
    simp [core.result.Result.unwrap, Splits, half, hr.1, hq.1, s1, t1, e, bl, List.slice]
  · simp only [c, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    simp [Splits]; scalar_tac
/-- STATUS: the same for Signature::try_from. -/
theorem signature_try_from (h : 2 * L.val ≤ Usize.max) (b) : curve.Signature.Insts.CoreConvertTryFromShared0SliceU8Error.try_from L b ⦃ Splits b ⦄ := point_try_from h b

/-- STATUS: as_ref of a point gives the bytes of its two halves in turn. -/
theorem point_as_ref (h : 2 * L.val ≤ Usize.max) (x : curve.Point L) : curve.Point.Insts.CoreConvertAsRefSliceU8.as_ref x ⦃ s => bl s.val = half x 0 ++ half x 1 ⦄ := by
  obtain ⟨a, b, e⟩ : ∃ a b, x.val = [a, b] := List.length_eq_two.1 x.property
  simp [curve.Point.Insts.CoreConvertAsRefSliceU8.as_ref, core.slice.SliceArray.as_flattened, lift, e, half, bl, show L.val + L.val ≤ Usize.max by omega]
/-- STATUS: the same for a signature. -/
theorem signature_as_ref (h : 2 * L.val ≤ Usize.max) (x : curve.Signature L) : curve.Signature.Insts.CoreConvertAsRefSliceU8.as_ref x ⦃ s => bl s.val = half x 0 ++ half x 1 ⦄ :=
  point_as_ref h x

theorem allM_zip {T : Type} [DecidableEq T] (f : T × T → Result Bool) (h : ∀ a b, f (a, b) = ok (decide (a = b))) :
    ∀ l r : List T, l.length = r.length → List.allM f (l.zip r) = ok (decide (l = r))
  | [], [], _ => rfl
  | a :: l, b :: r, e => by
    by_cases c : a = b <;> simp [List.allM, h, c, allM_zip f h l r (by simpa using e), pure]

theorem array_eq {T : Type} [DecidableEq T] {N} (inst : core.cmp.PartialEq T T) (h : ∀ a b, inst.ne a b = ok (decide (a ≠ b))) (x y : Std.Array T N) :
    core.array.equality.PartialEqArray.eq inst x y = ok (decide (x = y)) := by
  rw [core.array.equality.PartialEqArray.eq, if_pos (by simp), allM_zip _ (fun a b => by simp [h]) _ _ (by simp)]
  simp [Std.Array.eq_iff]

/-- STATUS: points compare equal exactly if they are equal. -/
theorem point_eq (x y : curve.Point L) : curve.Point.Insts.CoreCmpPartialEqPoint.eq x y = ok (decide (x = y)) :=
  array_eq _ (fun a b => by
    simp [core.array.equality.PartialEqArray.ne, array_eq core.cmp.PartialEqU8 (fun a b => by simp [core.cmp.PartialEqU8])]) x y
/-- STATUS: the same for signatures. -/
theorem signature_eq (x y : curve.Signature L) : curve.Signature.Insts.CoreCmpPartialEqSignature.eq x y = ok (decide (x = y)) := point_eq x y

/-- STATUS: copies of points, signatures, errors and processors, and comparisons of errors and processors. -/
theorem plain (x : curve.Point L) (c d : system.Cpu) : curve.Point.Insts.CoreCloneClone.clone x = ok x ∧ curve.Signature.Insts.CoreCloneClone.clone x = ok x ∧
    curve.Error.Insts.CoreCloneClone.clone () = ok () ∧ curve.Error.Insts.CoreCmpPartialEqError.eq () () = ok true ∧
    system.Cpu.Insts.CoreCloneClone.clone c = ok c ∧ system.Cpu.Insts.CoreCmpPartialEqCpu.eq c d = ok (decide (c = d)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Processors -/

/-- STATUS: Cpu::only keeps the bits of the mask, and DIT, SB, AVX512 and SPACED. -/
theorem cpu_only (c mask : U32) : system.Cpu.only c mask ⦃ r => r.val = c.val &&& (mask.val ||| 8 ||| 16 ||| 4096 ||| 512) ⦄ := by
  unfold system.Cpu.only system.Cpu.DIT system.Cpu.SB system.Cpu.AVX512 system.Cpu.SPACED; step*
/-- STATUS: Cpu::prefer adds, of the bits given, PAIRS, and without A64 also AVX2, PACED, WIDE, SPACED, SHORT, MIXED and NARROW. -/
theorem cpu_prefer (c bits : U32) : system.Cpu.prefer c bits ⦃ r => r.val = c.val ||| bits.val &&& ((if c.val &&& 4 = 0 then 32 ||| 64 ||| 128 ||| 512 ||| 1024 ||| 8192 ||| 16384 else 0) ||| 256) ⦄ := by
  unfold system.Cpu.prefer system.Cpu.AVX2 system.Cpu.PACED system.Cpu.WIDE system.Cpu.SPACED system.Cpu.SHORT system.Cpu.MIXED system.Cpu.NARROW system.Cpu.PAIRS system.Cpu.A64
  by_cases h : c.val &&& 4 = 0
  · have : c &&& 4#u32 = 0#u32 := UScalar.eq_of_val_eq (by simpa using h)
    simp only [lift, bind_tc_ok, this, if_true, h, spec_ok]; simp
  · have : ¬ c &&& 4#u32 = 0#u32 := fun e => h (by simpa using congrArg (·.val) e)
    simp only [lift, bind_tc_ok, this, if_false, h, spec_ok]; simp
/-- STATUS: the values of the exported sizes and feature bits. -/
theorem constants : (curve.CURVE_WORDS ⦃ n => n.val = 40887 ⦄) ∧ (curve.KEY_WORDS ⦃ n => n.val = 28199 ⦄) ∧ (curve.PEER_WORDS ⦃ n => n.val = 10379 ⦄) ∧
    [system.Cpu.IFMA, system.Cpu.MULX, system.Cpu.A64, system.Cpu.DIT, system.Cpu.SB, system.Cpu.AVX2, system.Cpu.PACED, system.Cpu.WIDE, system.Cpu.PAIRS, system.Cpu.SPACED, system.Cpu.SHORT, system.Cpu.SVE2, system.Cpu.AVX512, system.Cpu.MIXED, system.Cpu.NARROW, system.Cpu.TUNED, system.Cpu.LANES].map (·.val) = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 65536, 262144] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [global_simps] <;> first | rfl | step*
/-- STATUS: witness.  A slice lends its words. -/
theorem lends_slice (s : Slice U64) : Lends (T := Slice U64) ⟨fun s => .ok (s, id)⟩ ⟨.ok⟩ s s := ⟨id, rfl, fun _ _ => rfl⟩
/-- STATUS: so does an array. -/
theorem lends_array {N} (a : Std.Array U64 N) : Lends (Array.Insts.CoreConvertAsMutSlice U64 N) (Array.Insts.CoreConvertAsRefSlice U64 N) a (.from a.val (by scalar_tac)) :=
  ⟨_, rfl, fun s' h => by
    have e : s'.length = N.val := by simpa [Slice.length] using h
    simp [Array.Insts.CoreConvertAsRefSlice.as_ref, e]⟩
/-- STATUS: from_bits and bits are the identity on the word. -/
theorem cpu_bits (c : U32) : system.Cpu.from_bits c = ok c ∧ system.Cpu.bits c = ok c := ⟨rfl, rfl⟩
/-- STATUS: Cpu::detect returns the unknown word that stands for what the processor reports. -/
theorem cpu_detect : system.Cpu.detect = ok arch.reported := by simp [system.Cpu.detect, arch.detect]

/-! ## Secrets and work areas -/

/-- STATUS: Secret::zero is all zeros. -/
theorem secret_zero : system.Secret.zero L ⦃ s => s.val = .replicate L.val 0#u8 ⦄ := by simp [system.Secret.zero]
/-- STATUS: as a value, a dropped secret is zero; that the compiler keeps the stores is not seen here. -/
theorem secret_drop (x : system.Secret L) : system.Secret.Insts.CoreOpsDropDrop.drop x ⦃ s => s.val = .replicate L.val 0#u8 ⦄ := by
  unfold system.Secret.Insts.CoreOpsDropDrop.drop system.wipe arch.escape
  step*
  have l : s.length = L.val := by simp [Slice.length, s_post]
  rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [s1_post1, l]), s1_post1, l]; rfl

/-- STATUS: as a value, the words of a peer become zero. -/
theorem peer_drop {T} mu re (x : curve.Peer T L) s (h : Lends mu re x.words s) :
    curve.Peer.Insts.CoreOpsDropDrop.drop mu x ⦃ y => ∃ z, re.as_ref y.words = .ok z ∧ z.val = .replicate s.length 0#u64 ⦄ := by
  obtain ⟨back, e, r⟩ := h
  unfold curve.Peer.Insts.CoreOpsDropDrop.drop system.wipe arch.escape
  simp only [e, bind_tc_ok]
  step*
  exact ⟨_, r _ (by simp [*]), s1_post1⟩

def Blank (w : curve.Work) : Prop := w.p.m.val = .replicate 7704 0#u64 ∧ w.p.op.val = .replicate 512 0#u64 ∧ w.once.val = .replicate 704 0#u64

/-- STATUS: Work::new is blank. -/
theorem work_new : curve.Work.new ⦃ Blank ⦄ := by
  unfold curve.Work.new curve.Work.ZERO
  exact (spec_ok _).2 ⟨Array.repeat_val .., Array.repeat_val .., Array.repeat_val ..⟩
/-- STATUS: so is Work::default. -/
theorem work_default : curve.Work.Insts.CoreDefaultDefault.default ⦃ Blank ⦄ := work_new

end NistP.Small.Aeneas
