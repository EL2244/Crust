import Refine.MoulinMajorityFull.Proof.HeldLaws
import Replay.Streams
import Rust.MoulinMajorityFull.Models.Ring
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFullRing.Funs
/-! Faster forms of the models of ring/integer.rs. A held integer runs as a tagged word. Products and least residues are
formed by the translation of the crate's own code, which is proved to give the least residue. -/
open Aeneas Aeneas.Std Result moulin_majority_full moulin_majority_full.ring moulin_majority_full.ring.integer
noncomputable section
namespace Replay

/-! ## Trusted: each held integer of a run is made by hmk, and a class at the address of ext is ext -/
@[extern c inline "(lean_object*)((#1 << 1) | 1)"] def hmk (x : UInt64) (_ : |x.toInt64.toInt| < 2 ^ 62) : Held := ⟨x.toInt64.toInt⟩
@[extern c inline "(uint64_t)((int64_t)(size_t)#1 >> 1)"] def hword (h : @& Held) : UInt64 := (Int64.ofInt h.v).toUInt64
@[extern c inline "1"] def hfits (h : @& Held) : Bool := |h.v| < 2 ^ 62
@[inline] unsafe def extIsImpl (X : MoulinMajority.Rust.Ext) : {b : Bool // b = true → X = ext} := ⟨ptrEq X ext, lcProof⟩
@[implemented_by extIsImpl] def extIs (X : MoulinMajority.Rust.Ext) : {b : Bool // b = true → X = ext} := ⟨false, nofun⟩

def sealedMore : List String := ["moulin_majority_full.ring.integer.Held"]

/-- Whether the word, read with its sign, has a size below 2^k. -/
@[always_inline, inline] def small (k : UInt64) (x : UInt64) : Bool := x + (((1 : UInt64) <<< k) - 1) < ((2 : UInt64) <<< k) - 1
theorem small51 (x : UInt64) : small 51 x = true ↔ |x.toInt64.toInt| < 2 ^ 51 := by
  have a : ((1 : UInt64) <<< 51) - 1 = 2251799813685247 := by decide
  have b : ((2 : UInt64) <<< 51) - 1 = 4503599627370495 := by decide
  have := x.toNat_lt
  rw [small, a, b, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, toInt64_toInt, abs_lt]
  simp only [UInt64.toNat_ofNat]
  split <;> omega
theorem small53 (x : UInt64) : small 53 x = true ↔ |x.toInt64.toInt| < 2 ^ 53 := by
  have a : ((1 : UInt64) <<< 53) - 1 = 9007199254740991 := by decide
  have b : ((2 : UInt64) <<< 53) - 1 = 18014398509481983 := by decide
  have := x.toNat_lt
  rw [small, a, b, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, toInt64_toInt, abs_lt]
  simp only [UInt64.toNat_ofNat]
  split <;> omega
@[always_inline, inline] def i64 (x : UInt64) : I64 := ⟨cut 64 (by decide) x⟩
@[always_inline, inline] def hzero : Result Held := ok (hmk 0 (by decide))
@[always_inline, inline] def hof (x : I64) : Result Held :=
  if h : small 51 (lo x.bv.toNat) then ok (hmk (lo x.bv.toNat) (lt_trans ((small51 _).1 h) (by decide))) else fail .panic
@[always_inline, inline] def hinteger (h : Held) : Result I64 :=
  if hfits h && small 51 (hword h) then ok (i64 (hword h)) else fail .panic
@[always_inline, inline] def hadd (a b : Held) : Result Held :=
  if hfits a && hfits b then
    (if h : small 53 (hword a + hword b) then ok (hmk (hword a + hword b) (lt_trans ((small53 _).1 h) (by decide))) else fail .panic)
  else never fun _ => Held.Insts.CoreOpsArithAddHeldHeld.add a b
@[always_inline, inline] def hsub (a b : Held) : Result Held :=
  if hfits a && hfits b then
    (if h : small 53 (hword a - hword b) then ok (hmk (hword a - hword b) (lt_trans ((small53 _).1 h) (by decide))) else fail .panic)
  else never fun _ => Held.Insts.CoreOpsArithSubHeldHeld.sub a b
/-- Whether the product has a size below 2^51 P. -/
@[always_inline, inline] def inRange (a b : UInt64) : Bool :=
  have w : Width 128 := .inr rfl
  have v : Width 64 := .inl (by decide)
  bult w (badd w (bmul w (bsext v w (cut 64 (by decide) a)) (bsext v w (cut 64 (by decide) b))) (.ofNatLT 37101937831193798861838614527 (by decide)))
    (.ofNatLT 74203875662387597723677229055 (by decide))
@[inline] def htimes [X : MoulinMajority.Rust.Ext] (a b : Held) : Result Held :=
  if hfits a && hfits b && (extIs X).1 then
    (if inRange (hword a) (hword b) then
      Std.bind (moulin_majority_full_ring.ring.integer.Held.times (i64 (hword a)) (i64 (hword b))) fun r =>
        if h : small 53 (lo r.bv.toNat) then ok (hmk (lo r.bv.toNat) (lt_trans ((small53 _).1 h) (by decide))) else never fun _ => Held.times a b
    else fail .panic)
  else never fun _ => Held.times a b
@[inline] def hleast [X : MoulinMajority.Rust.Ext] (a : Held) : Result Held :=
  if hfits a && (extIs X).1 then
    (if small 53 (hword a) then
      Std.bind (moulin_majority_full_ring.ring.integer.Held.least (i64 (hword a))) fun r =>
        if h : small 53 (lo r.bv.toNat) then ok (hmk (lo r.bv.toNat) (lt_trans ((small53 _).1 h) (by decide))) else never fun _ => Held.least a
    else fail .panic)
  else never fun _ => Held.least a
theorem hfits_iff (h : Held) : hfits h = true ↔ |h.v| < 2 ^ 62 := by rw [hfits, decide_eq_true_eq]
theorem hword_int (h : Held) (f : |h.v| < 2 ^ 62) : (hword h).toInt64.toInt = h.v := by
  have := abs_lt.1 f
  rw [hword, Int64.toInt64_toUInt64, Int64.toInt_ofInt_of_le (by omega) (by omega)]
theorem add_int (a b : UInt64) (ha : |a.toInt64.toInt| < 2 ^ 62) (hb : |b.toInt64.toInt| < 2 ^ 62) :
    (a + b).toInt64.toInt = a.toInt64.toInt + b.toInt64.toInt := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [abs_lt] at ha hb
  simp only [toInt64_toInt, UInt64.toNat_add] at *
  split_ifs at * <;> omega
theorem sub_int (a b : UInt64) (ha : |a.toInt64.toInt| < 2 ^ 62) (hb : |b.toInt64.toInt| < 2 ^ 62) :
    (a - b).toInt64.toInt = a.toInt64.toInt - b.toInt64.toInt := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [abs_lt] at ha hb
  simp only [toInt64_toInt, UInt64.toNat_sub] at *
  split_ifs at * <;> omega
theorem cut_int (x : UInt64) : (cut 64 (by decide) x).toInt = x.toInt64.toInt := by
  rw [cut_eq, BitVec.setWidth_eq, ← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64]
theorem i64_val (x : UInt64) : (i64 x).val = x.toInt64.toInt := cut_int x
theorem lo_int (x : I64) : (lo x.bv.toNat).toInt64.toInt = x.val := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, lo_bv, BitVec.setWidth_eq]; rfl
theorem inRange_iff (a b : UInt64) (ha : |a.toInt64.toInt| < 2 ^ 62) (hb : |b.toInt64.toInt| < 2 ^ 62) :
    inRange a b = true ↔ |a.toInt64.toInt * b.toInt64.toInt| < 2 ^ 51 * P := by
  have f : Five 128 := by simp [Five]
  have hp : |a.toInt64.toInt * b.toInt64.toInt| < 2 ^ 124 := by
    rw [abs_mul, show (2 : Int) ^ 124 = 2 ^ 62 * 2 ^ 62 by norm_num]
    exact mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)
  unfold inRange
  dsimp only
  rw [bult_iff f, badd_eq f, bmul_eq f, bsext_eq, bsext_eq]
  have e : (BitVec.signExtend 128 (cut 64 (by decide) a) * BitVec.signExtend 128 (cut 64 (by decide) b)).toInt =
      a.toInt64.toInt * b.toInt64.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide), cut_int, cut_int]
    have := abs_lt.1 hp
    exact Int.bmod_eq_of_le (by omega) (by omega)
  generalize BitVec.signExtend 128 (cut 64 (by decide) a) * BitVec.signExtend 128 (cut 64 (by decide) b) = p at e
  generalize a.toInt64.toInt * b.toInt64.toInt = z at e hp
  have := p.isLt
  rw [BitVec.toInt_eq_toNat_cond] at e
  rw [BitVec.toNat_add, BitVec.toNat_ofNatLT, BitVec.toNat_ofNatLT, abs_lt, P]
  rw [abs_lt] at hp
  split at e <;> omega
theorem center_lt (z : Int) : |center z| < 2 ^ 53 := by
  have := center_small z; unfold P at this; omega
@[csimp] theorem hzero_eq : @Held.ZERO = @hzero := rfl
@[csimp] theorem hof_eq : @Held.of = @hof := by
  funext x
  unfold Held.of hof
  simp only [small51, hmk, lo_int, dite_eq_ite]
@[csimp] theorem hinteger_eq : @Held.integer = @hinteger := by
  funext h
  unfold Held.integer hinteger
  split
  · next b =>
    have f : |h.v| < 2 ^ 62 := lt_trans b (by decide)
    rw [if_pos (by rw [Bool.and_eq_true, hfits_iff, small51, hword_int h f]; exact ⟨f, b⟩)]
    refine congrArg ok (IScalar.eq_of_val_eq ?_)
    rw [i64_val, hword_int h f]; exact IScalar.ofInt_val_eq _
  · next b =>
    rw [if_neg]
    rw [Bool.and_eq_true, hfits_iff, small51]
    rintro ⟨f, g⟩
    exact b (hword_int h f ▸ g)
@[csimp] theorem hadd_eq : @Held.Insts.CoreOpsArithAddHeldHeld.add = @hadd := by
  funext a b
  unfold hadd
  split
  · next f =>
    rw [Bool.and_eq_true, hfits_iff, hfits_iff] at f
    have e : (hword a + hword b).toInt64.toInt = a.v + b.v := by
      rw [add_int _ _ (by rw [hword_int a f.1]; exact f.1) (by rw [hword_int b f.2]; exact f.2), hword_int a f.1, hword_int b f.2]
    unfold Held.Insts.CoreOpsArithAddHeldHeld.add
    simp only [small53, hmk, e, dite_eq_ite]
  · rfl
@[csimp] theorem hsub_eq : @Held.Insts.CoreOpsArithSubHeldHeld.sub = @hsub := by
  funext a b
  unfold hsub
  split
  · next f =>
    rw [Bool.and_eq_true, hfits_iff, hfits_iff] at f
    have e : (hword a - hword b).toInt64.toInt = a.v - b.v := by
      rw [sub_int _ _ (by rw [hword_int a f.1]; exact f.1) (by rw [hword_int b f.2]; exact f.2), hword_int a f.1, hword_int b f.2]
    unfold Held.Insts.CoreOpsArithSubHeldHeld.sub
    simp only [small53, hmk, e, dite_eq_ite]
  · rfl
@[csimp] theorem htimes_eq : @Held.times = @htimes := by
  funext X a b
  unfold htimes
  split
  · next f =>
    rw [Bool.and_eq_true, Bool.and_eq_true, hfits_iff, hfits_iff] at f
    obtain ⟨⟨fa, fb⟩, fx⟩ := f
    obtain rfl := (extIs X).2 fx
    have ea := hword_int a fa
    have eb := hword_int b fb
    have r := inRange_iff (hword a) (hword b) (by rw [ea]; exact fa) (by rw [eb]; exact fb)
    rw [ea, eb] at r
    by_cases c : |a.v * b.v| < 2 ^ 51 * P
    · obtain ⟨y, hy, hv⟩ := WP.spec_imp_exists (moulin_majority_full_ring.ring.integer.times_spec (i64 (hword a)) (i64 (hword b))
        (by rw [i64_val, i64_val, ea, eb]; unfold P at c; omega))
      rw [i64_val, i64_val, ea, eb] at hv
      rw [if_pos (r.2 c), hy, bind_ok, dif_pos (by rw [small53, lo_int, hv]; exact center_lt _)]
      simp only [hmk, lo_int, hv]
      exact if_pos c
    · rw [if_neg (mt r.1 c)]; exact if_neg c
  · rfl
@[csimp] theorem hleast_eq : @Held.least = @hleast := by
  funext X a
  unfold hleast
  split
  · next f =>
    rw [Bool.and_eq_true, hfits_iff] at f
    obtain ⟨fa, fx⟩ := f
    obtain rfl := (extIs X).2 fx
    have ea := hword_int a fa
    by_cases c : |a.v| < 2 ^ 53
    · obtain ⟨y, hy, hv⟩ := WP.spec_imp_exists (moulin_majority_full_ring.ring.integer.least_spec (i64 (hword a)))
      rw [i64_val, ea] at hv
      rw [if_pos (by rw [small53, ea]; exact c), hy, bind_ok, dif_pos (by rw [small53, lo_int, hv]; exact center_lt _)]
      simp only [hmk, lo_int, hv]
      exact if_pos c
    · rw [if_neg (by rw [small53, ea]; exact c)]; exact if_neg c
  · rfl
end Replay
