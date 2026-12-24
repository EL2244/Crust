import Refine.RimeWider.Proof.Piece
import Refine.RimeWider.Proof.Test.Wide
import Refine.RimeWider.Proof.Test.Numbers
import Refine.RimeWider.Proof.Test.Entry
import Refine.RimeWider.Proof.Test.Matched.Key
/-! # The key check on a matched table -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Refine.Mldsa (read_spec)
open Refine.RimeWider.Check (wideVal magnitude_spec times_spec product_spec reaches_spec signed128 unsigned128 mul_in sub_in umul_in)
open Refine.RimeWider.Matched (sumCorr sumCorr_le sumCorr_eq in_range_iff corrs_then spread_spec beyond_spec squares_eq from64)

/-- A mask is nonzero exactly where its condition holds. -/
theorem mask_ne {m : U64} {c : Prop} [Decidable c] (h : Mask m c) : (m != 0#u64) = true ↔ c := by
  have hv := h.val
  rw [bne_iff_ne, ne_eq, UScalar.eq_equiv_bv_eq]
  constructor
  · intro q; by_contra nc; rw [if_neg nc] at hv; exact q (BitVec.eq_of_toNat_eq (by rw [show m.bv.toNat = m.val from rfl, hv]; rfl))
  · intro hc q
    rw [if_pos hc] at hv
    have := congrArg BitVec.toNat q
    rw [show m.bv.toNat = m.val from rfl, hv] at this
    simp at this
set_option exponentiation.threshold 512 in
theorem spread_room : 128 * 2 ^ 160 * (4 * 1250 * (10000 * 10000 * (10000 * 10000))) < 2 ^ 384 := by norm_num
/-- Bounds of a product of two nonnegative integers. -/
theorem prod_in {x y X Y : ℤ} (hx : 0 ≤ x ∧ x ≤ X) (hy : 0 ≤ y ∧ y ≤ Y) (h : X * Y ≤ 2 ^ 126) :
    -2 ^ 126 ≤ x * y ∧ x * y ≤ 2 ^ 126 :=
  ⟨by have := mul_nonneg hx.1 hy.1; linarith, (mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)).trans h⟩
theorem prod_le {x y X Y : ℤ} (hx : 0 ≤ x ∧ x ≤ X) (hy : 0 ≤ y ∧ y ≤ Y) : 0 ≤ x * y ∧ x * y ≤ X * Y :=
  ⟨mul_nonneg hx.1 hy.1, mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)⟩
theorem key_matched_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) {b d m : ℕ} {tab : List ℕ} (e : ρ.test = .matched b d m tab)
    (bound den : U64) (hb : bound.val = b) (hd : den.val = d) (r : alloc.vec.Vec Long) {y : Pair} (hr : IsVec r.val y)
    (hy : Small (2 ^ 60) y) : keycheck.matched x bound den r ⦃ o => o = true ↔ KeyCheck ρ y ⦄ := by
  obtain ⟨b1, b2, d1, d2, -, -, D1, D2, V1, V2⟩ := matched_row h.listed e
  have hx : ∀ l < 11, ∀ j < 256, |((r.val[l]!).val[j]!).val| ≤ 2 ^ 62 := fun l hl j hj => by
    have q := hr.2 (256 * l + j) (by omega)
    rw [co, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega] at q
    rw [q]; exact (hy _).trans (by norm_num)
  unfold keycheck.matched
  refine corrs_then r hr.1 hx _ _ fun a2 ha2 => ?_
  refine spec_bind (scale_spec h) fun sc hsc => ?_
  simp only [Std.lift, bind_tc_ok]
  have esc : (core.convert.num.FromI128I64.from sc).val = ρ.D := by rw [from64, hsc]
  have eb : (UScalar.hcast .I128 bound).val = b := by rw [signed128, hb]
  have ed : (UScalar.hcast .I128 den).val = d := by rw [signed128, hd]
  generalize core.convert.num.FromI128I64.from sc = S at esc ⊢
  generalize UScalar.hcast .I128 bound = B at eb ⊢
  generalize UScalar.hcast .I128 den = Dn at ed ⊢
  have dq : (0 : ℤ) ≤ d ∧ (d : ℤ) ≤ 10000 := ⟨by positivity, by exact_mod_cast d2⟩
  have bq : (0 : ℤ) ≤ b ∧ (b : ℤ) ≤ 2 ^ 9 := ⟨by positivity, by exact_mod_cast b2.le⟩
  have Dq : (0 : ℤ) ≤ ρ.D ∧ (ρ.D : ℤ) ≤ 2 ^ 22 := ⟨by positivity, by exact_mod_cast D2.le⟩
  have Vq : (0 : ℤ) ≤ (ρ.V : ℤ) - 2798978 ∧ (ρ.V : ℤ) - 2798978 ≤ 2 ^ 26 := by
    have : (2798978 : ℤ) < ρ.V := by exact_mod_cast V1
    have : (ρ.V : ℤ) < 2 ^ 26 := by exact_mod_cast V2
    constructor <;> linarith
  have e32 : (32#i128 : I128).val = 32 := rfl
  refine spec_bind (mul_in (x := Dn) (y := Dn) (by rw [ed]; exact prod_in dq dq (by norm_num))) fun unit hu => ?_
  rw [ed] at hu
  have pu : (0 : ℤ) ≤ unit.val ∧ unit.val ≤ 10000 * 10000 := by rw [hu]; exact prod_le dq dq
  have q32 : (0 : ℤ) ≤ 32 ∧ (32 : ℤ) ≤ 32 := by norm_num
  refine spec_bind (mul_in (x := 32#i128) (y := B) (by rw [eb, e32]; exact prod_in q32 bq (by norm_num))) fun i3 h3 => ?_
  rw [eb, e32] at h3
  have p3 : (0 : ℤ) ≤ i3.val ∧ i3.val ≤ 32 * 2 ^ 9 := by rw [h3]; exact prod_le q32 bq
  refine spec_bind (mul_in (x := i3) (y := B) (by rw [eb]; exact prod_in p3 bq (by norm_num))) fun i4 h4 => ?_
  rw [eb, h3] at h4
  have p4 : (0 : ℤ) ≤ i4.val ∧ i4.val ≤ 32 * 2 ^ 9 * 2 ^ 9 := by rw [h4, ← h3]; exact prod_le p3 bq
  have eR : params.RESERVE = 2798978#u64 := by unfold params.RESERVE; rfl
  rw [eR]
  have hV : x.variance.val = ρ.V := h.session.1
  step as ⟨i5, h5⟩
  have e6 : (UScalar.hcast .I128 i5).val = (ρ.V : ℤ) - 2798978 := by
    rw [signed128, h5, hV]; push_cast [show (2798978 : ℕ) ≤ ρ.V by omega]; rfl
  generalize UScalar.hcast .I128 i5 = i6 at e6 ⊢
  refine spec_bind (mul_in (x := i4) (y := i6) (by rw [e6]; exact prod_in p4 Vq (by norm_num))) fun i7 h7 => ?_
  have p7 : (0 : ℤ) ≤ i7.val ∧ i7.val ≤ 32 * 2 ^ 9 * 2 ^ 9 * 2 ^ 26 := by rw [h7, e6]; exact prod_le p4 Vq
  refine spec_bind (mul_in (x := i7) (y := S) (by rw [esc]; exact prod_in p7 Dq (by norm_num))) fun i8 h8 => ?_
  have p8 : (0 : ℤ) ≤ i8.val ∧ i8.val ≤ 32 * 2 ^ 9 * 2 ^ 9 * 2 ^ 26 * 2 ^ 22 := by rw [h8, esc]; exact prod_le p7 Dq
  refine spec_bind (mul_in (x := i8) (y := S) (by rw [esc]; exact prod_in p8 Dq (by norm_num))) fun most hm => ?_
  have pm : (0 : ℤ) ≤ most.val ∧ most.val ≤ 32 * 2 ^ 9 * 2 ^ 9 * 2 ^ 26 * 2 ^ 22 * 2 ^ 22 := by rw [hm, esc]; exact prod_le p8 Dq
  have eT : params.TAU = 49#i128 := by unfold params.TAU; rfl
  rw [eT]
  have q49 : (0 : ℤ) ≤ 49 ∧ (49 : ℤ) ≤ 49 := by norm_num
  refine spec_bind (mul_in (x := unit) (y := 49#i128) (by rw [show (49#i128 : I128).val = 49 from rfl]; exact prod_in pu q49 (by norm_num)))
    fun i9 h9 => ?_
  rw [show (49#i128 : I128).val = 49 from rfl] at h9
  have p9 : (0 : ℤ) ≤ i9.val ∧ i9.val ≤ 10000 * 10000 * 49 := by rw [h9]; exact prod_le pu q49
  refine spec_bind (read_spec a2 0#usize (by simp)) fun i10 h10 => ?_
  have e10 : i10.val = sumCorr r.val 5 6 0 := by rw [h10]; exact ha2 0 (by norm_num)
  have p10 : |i10.val| ≤ 197 * 2 ^ 68 := by rw [e10]; exact (sumCorr_le _ _ _ _).trans (by norm_num)
  have p11' : |i9.val * i10.val| ≤ 10000 * 10000 * 49 * (197 * 2 ^ 68) := by
    rw [abs_mul, abs_of_nonneg p9.1]; exact mul_le_mul p9.2 p10 (abs_nonneg _) (by norm_num)
  rw [abs_le] at p11'
  refine spec_bind (mul_in (x := i9) (y := i10) (by constructor <;> linarith)) fun i11 h11 => ?_
  rw [← h11] at p11'
  refine spec_bind (sub_in (x := most) (y := i11) (by constructor <;> linarith)) fun room hroom => ?_
  have ha80 : ∀ j < 128, |(a2.val[j]!).val| ≤ 2 ^ 80 := fun j hj => by
    rw [ha2 j hj]; exact (sumCorr_le _ _ _ _).trans (by norm_num)
  refine spec_bind (spread_spec a2 ha80) fun sp hsp => ?_
  have eF : params.FILTER = 1250#i128 := by unfold params.FILTER; rfl
  rw [eF]
  have e12 : (IScalar.hcast .U128 (1250#i128 : I128)).val = 1250 := by rw [IScalar.hcast_val_eq]; rfl
  generalize IScalar.hcast .U128 (1250#i128 : I128) = i12 at e12 ⊢
  refine spec_bind (umul_in (x := 4#u128) (y := i12) (by rw [e12]; norm_num)) fun i13 h13 => ?_
  rw [e12, show (4#u128 : U128).val = 4 from rfl] at h13
  refine spec_bind (mul_in (x := unit) (y := unit) (prod_in pu pu (by norm_num))) fun i14 h14 => ?_
  have p14 := prod_le pu pu
  rw [← h14] at p14
  have e15 : ((IScalar.hcast .U128 i14).val : ℤ) = i14.val := unsigned128 i14 p14.1
  generalize IScalar.hcast .U128 i14 = i15 at e15 ⊢
  have p15 : i15.val ≤ 10000 * 10000 * (10000 * 10000) := by have := p14.2; omega
  have p16 : i13.val * i15.val ≤ 4 * 1250 * (10000 * 10000 * (10000 * 10000)) := by
    rw [h13]; exact Nat.mul_le_mul_left _ p15
  refine spec_bind (umul_in (x := i13) (y := i15) (p16.trans_lt (by norm_num))) fun i16 h16 => ?_
  have sp_le : wideVal sp ≤ 128 * 2 ^ 160 := by
    rw [hsp]
    calc ∑ j ∈ Finset.Ico 1 128, (a2.val[j]!).val.natAbs ^ 2 ≤ ∑ _j ∈ Finset.Ico 1 128, 2 ^ 160 := Finset.sum_le_sum fun j hj => by
          have := ha80 j (Finset.mem_Ico.1 hj).2
          rw [← Int.natCast_natAbs] at this
          have q : (a2.val[j]!).val.natAbs ≤ 2 ^ 80 := by exact_mod_cast this
          calc (a2.val[j]!).val.natAbs ^ 2 ≤ (2 ^ 80) ^ 2 := Nat.pow_le_pow_left q 2
            _ = 2 ^ 160 := by norm_num
      _ ≤ 128 * 2 ^ 160 := by simp
  have pt : wideVal sp * i16.val ≤ 128 * 2 ^ 160 * (4 * 1250 * (10000 * 10000 * (10000 * 10000))) := by
    rw [h16]; exact Nat.mul_le_mul sp_le p16
  have big := spread_room
  refine spec_bind (times_spec sp i16 (pt.trans_lt big)) fun sp1 hsp1 => ?_
  refine spec_bind (magnitude_spec room) ?_
  rintro ⟨sz, neg⟩ ⟨hsize, hneg⟩
  refine spec_bind (product_spec sz sz) fun w hw => ?_
  refine spec_bind (reaches_spec w sp1) fun fits hfits => ?_
  refine spec_bind (beyond_spec r (fun l hl j hj => hx l (by rw [hr.1] at hl; exact hl) j hj)) fun out hout => ?_
  refine spec_bind (core.hint.black_box_spec _) fun i22 h22 => ?_
  refine spec_mono (ct.open_spec _ _) fun o ho => ?_
  rw [ho, h22, mask_ne ((hfits.and hneg.not).and hout.not), hsp1, hw, hsize, h16, hr.1]
  simp only [not_not, not_lt]
  unfold KeyCheck
  rw [e]
  dsimp only
  by_cases hin : ∀ l < 11, ∀ j < 256, |((r.val[l]!).val[j]!).val| ≤ 2 ^ 30
  · have hs := (in_range_iff r.val y hr).1 hin
    have ea : ∀ j (hj : j < 128), (a2.val[j]!).val = ∑ l : Fin 5, Rime.times (Common.part y.1 l) (Rime.conj (Common.part y.1 l)) ⟨j, by omega⟩ +
        32 * ∑ l : Fin 6, Rime.times (Common.part y.2 l) (Rime.conj (Common.part y.2 l)) ⟨j, by omega⟩ := fun j hj => by
      rw [ha2 j hj, sumCorr_eq r.val y hr hin]
    have er : room.val = 32 * b ^ 2 * ((ρ.V : ℤ) - (AllLive.V₀ : ℕ)) * ρ.D ^ 2 - 49 * d ^ 2 *
        (∑ l : Fin 5, Rime.times (Common.part y.1 l) (Rime.conj (Common.part y.1 l)) 0 +
          32 * ∑ l : Fin 6, Rime.times (Common.part y.2 l) (Rime.conj (Common.part y.2 l)) 0) := by
      rw [hroom, hm, h8, h7, h4, e6, esc, h11, h9, hu, e10, sumCorr_eq r.val y hr hin]
      simp only [AllLive.V₀]
      push_cast; ring
    set A : Fin 256 → ℤ := fun j => ∑ l : Fin 5, Rime.times (Common.part y.1 l) (Rime.conj (Common.part y.1 l)) j +
        32 * ∑ l : Fin 6, Rime.times (Common.part y.2 l) (Rime.conj (Common.part y.2 l)) j with hA
    set R : ℤ := 32 * b ^ 2 * ((ρ.V : ℤ) - (AllLive.V₀ : ℕ)) * ρ.D ^ 2 - 49 * d ^ 2 * A 0 with hR
    have eS : ((wideVal sp * (i13.val * i15.val) : ℕ) : ℤ) = 4 * 1250 * d ^ 4 * ∑ j : Fin 256 with 1 ≤ j.val ∧ j.val ≤ 127, A j ^ 2 := by
      rw [squares_eq, hsp, h13]
      push_cast
      rw [e15, h14, hu, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_Ico.1 hj).2
      rw [sq_abs, ea j hj', hA]
      have : (⟨j, by omega⟩ : Fin 256) = Fin.ofNat 256 j := Fin.ext (by simp; omega)
      rw [this]; ring
    have eW : (((room.val.natAbs * room.val.natAbs : ℕ)) : ℤ) = R ^ 2 := by
      push_cast; rw [abs_mul_abs_self, er, sq]
    rw [← Nat.cast_le (α := ℤ), eS, eW, er]
    exact ⟨fun ⟨⟨q1, q2⟩, _⟩ => ⟨hs.1, hs.2, q2, q1⟩, fun ⟨_, _, q2, q1⟩ => ⟨⟨q1, q2⟩, hin⟩⟩
  · have hs : ¬ (size y.1 ≤ 2 ^ 30 ∧ size y.2 ≤ 2 ^ 30) := fun q => hin ((in_range_iff r.val y hr).2 q)
    constructor
    · rintro ⟨-, q⟩; exact absurd q hin
    · rintro ⟨q1, q2, -⟩; exact absurd ⟨q1, q2⟩ hs
end Refine.RimeWider
