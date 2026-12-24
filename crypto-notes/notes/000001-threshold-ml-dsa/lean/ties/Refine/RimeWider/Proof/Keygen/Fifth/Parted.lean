import Refine.RimeWider.Proof.Keygen.Fifth.Tools
/-! # The fraction and the quotient of a sum of pieces, and the masks of the fraction -/
noncomputable section
namespace Refine.RimeWider.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (word_set word_at get_set slice_index vec_index allRed_of word_lt unpackAt_lt)

/-- The words of f and l below place k hold the fraction and the quotient of σ. -/
def PartedTo (grid : ℕ) (σ : Pair) (k : ℕ) (s : alloc.vec.Vec Poly × alloc.vec.Vec Poly) : Prop :=
  s.1.val.length = 11 ∧ s.2.val.length = 11 ∧ ∀ p < k, (word s.1.val p : ℤ) = coef σ p % 2 ^ grid ∧ word s.2.val p < q ∧
    (word s.2.val p : Fq) = (2 ^ grid : Fq)⁻¹ * coef σ p
theorem parted_inner (grid : U32) (hg : grid.val ≤ 10) (dealt : alloc.vec.Vec Long) {σ : Pair} (hd : IsVec dealt.val σ)
    (hs : Small (2 ^ 49) σ) (inv : U32) (h1 : inv.val < q) (h2 : (inv.val : Fq) = (2 ^ grid.val : Fq)⁻¹) (l : Usize) (hl : l.val < 11)
    (f g : alloc.vec.Vec Poly) (h0 : PartedTo grid.val σ (256 * l.val) (f, g)) :
    keygen.parted_loop0_loop0 ⟨0#usize, 256#usize⟩ grid dealt inv f g l ⦃ r => PartedTo grid.val σ (256 * (l.val + 1)) r ⦄ := by
  unfold keygen.parted_loop0_loop0
  refine index_loop _ (fun k s => PartedTo grid.val σ (256 * l.val + k) s) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro j it it' ⟨f, g⟩ hj e ⟨l1, l2, val⟩
    have hj : j.val < 256 := by simpa using hj
    dsimp only at l1 l2 val
    unfold keygen.parted_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.lift]
    refine spec_bind (vec_index dealt l (by rw [hd.1]; exact hl)) fun a ea => ?_
    refine spec_bind (Refine.Mldsa.read_spec a j hj) fun x ex => ?_
    have ex : x.val = coef σ (256 * l.val + j.val) := by
      rw [← hd.2 _ (by omega), ex, ea, co, show (256 * l.val + j.val) / 256 = l.val by omega,
        show (256 * l.val + j.val) % 256 = j.val by omega]
    have b : 2 ^ grid.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hg
    step as ⟨i1, e1, _⟩
    have e1 : i1.val = 2 ^ grid.val := by
      rw [e1, Int.shiftLeft_eq]; simp only [I64.size, I64.numBits, IScalarTy.numBits]
      zify at b
      have : (0 : ℤ) < 2 ^ grid.val := by positivity
      simp only [one_mul]
      exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
    have : (0 : ℤ) < 2 ^ grid.val := by positivity
    step as ⟨i2, e2⟩
    step as ⟨row, back, er, eb⟩
    step as ⟨new, en⟩
    refine spec_bind (vec_index dealt l (by rw [hd.1]; exact hl)) fun a' ea' => ?_
    refine spec_bind (Refine.Mldsa.read_spec a' j hj) fun x' ex' => ?_
    have ex' : x'.val = coef σ (256 * l.val + j.val) := by
      rw [← hd.2 _ (by omega), ex', ea', co, show (256 * l.val + j.val) / 256 = l.val by omega,
        show (256 * l.val + j.val) % 256 = j.val by omega]
    have sm := hs (256 * l.val + j.val)
    refine spec_bind (Refine.Mldsa.reduce_signed_spec x' (by rw [ex']; rw [Int.abs_eq_natAbs] at sm; omega)) fun y ey => ?_
    have yq : y.val < q := by have := Int.emod_lt_of_pos x'.val (show (0 : ℤ) < q by decide); omega
    refine spec_bind (Refine.Mldsa.mul_spec y inv yq h1) fun z ⟨zq, ez⟩ => ?_
    step as ⟨row', back', er', eb'⟩
    step as ⟨new', en'⟩
    refine ⟨_, rfl, by rw [eb]; simp [l1], by rw [eb']; simp [l2], fun p hp => ?_⟩
    dsimp only
    rw [eb, en, er, eb', en', er', alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, ← getElem!_pos f.val l.val (by omega),
      ← getElem!_pos g.val l.val (by omega), word_set _ _ _ _ (by omega) hj, word_set _ _ _ _ (by omega) hj]
    split_ifs with c
    · refine ⟨by rw [low_bits x i2 hg (by rw [e2, e1]), ex, c], zq, ?_⟩
      have : (y.val : Fq) = coef σ p := by rw [← Int.cast_natCast, ey, ex', c]; exact ZMod.intCast_mod _ _
      rw [ez, this, h2, mul_comm]
    · exact val p (by omega)
  · rintro it it' ⟨f, g⟩ e h
    simp only [keygen.parted_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem parted_spec (grid : U32) (hg : grid.val ≤ 10) (dealt : alloc.vec.Vec Long) {σ : Pair} (hd : IsVec dealt.val σ)
    (hs : Small (2 ^ 49) σ) : keygen.parted grid dealt ⦃ r => PartedTo grid.val σ 2816 r ⦄ := by
  unfold keygen.parted
  refine inverse_spec grid hg fun inv h1 h2 => ?_
  refine spec_bind eleven fun n hn => spec_bind (zeros_spec n) fun f hf => spec_bind (wiped_new_spec _ _) fun f' ef => ?_
  refine spec_bind eleven fun n' hn' => spec_bind (zeros_spec n') fun g hg' => spec_bind (wiped_new_spec _ _) fun g' eg => ?_
  refine spec_bind eleven fun m hm => ?_
  unfold keygen.parted_loop0
  refine index_loop _ (fun k s => PartedTo grid.val σ (256 * k) s) _ _ _ _ (by simp)
    ⟨by rw [ef, hf.1, hn], by rw [eg, hg'.1, hn'], by simp⟩ ?_ ?_
  · rintro l it it' ⟨f, g⟩ hl e h
    simp only [keygen.parted_loop0.body, e, bind_tc_ok]
    refine spec_bind (parted_inner grid hg dealt hd hs inv h1 h2 l (by omega) f g h) ?_
    rintro ⟨f1, g1⟩ h1
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  · rintro it it' ⟨f, g⟩ e h
    simp only [keygen.parted_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [hm] at h⟩

theorem num_two (b : List U8) (a : ℕ) (h : a + 1 < b.length) : num (bytes b) a 2 = (b[a]!).val + 256 * (b[a + 1]!).val := by
  have e : part (bytes b) a 2 = [byte b[a]!, byte b[a + 1]!] := by
    rw [part, ← bytes_drop, ← bytes_take, getElem!_pos b a (by omega), getElem!_pos b (a + 1) h,
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]; rfl
  rw [num, e, number_cons, number_cons]; simp [number]
theorem mask_fraction_spec (masks : Slice U8) (up : Bool) (grid : U32) (f : Slice Poly) (hg : grid.val ≤ 10)
    (hm : 5632 ≤ masks.val.length) (hf : f.val.length = 11) : keygen.mask_fraction masks up grid f ⦃ y => y.val.length = 11 ∧
      ∀ p < 2816, (word y.val p : ℤ) = (word f.val p + (if up then 1 else -1) * num (bytes masks.val) (2 * p) 2) % 2 ^ grid.val ⦄ := by
  have big := usize_big
  unfold keygen.mask_fraction keygen.mask_fraction_loop
  refine spec_bind SIZE_spec fun n hn => ?_
  refine index_loop _ (fun k (s : Slice Poly) => s.val.length = 11 ∧ ∀ p < 2816, (word s.val p : ℤ) = if p < k then
    ((word f.val p : ℤ) + (if up then 1 else -1) * num (bytes masks.val) (2 * p) 2) % 2 ^ grid.val else (word f.val p : ℤ)) _ _ _ _ (by simp)
    ⟨hf, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, val⟩
    unfold keygen.mask_fraction_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    refine spec_bind (slice_index masks a (by omega)) fun lo elo => ?_
    step as ⟨a', ha'⟩
    step as ⟨c, hc⟩
    refine spec_bind (slice_index masks c (by omega)) fun hi8 ehi => ?_
    step as ⟨s8, e8, _⟩
    have u0 : lo.val < 2 ^ 8 := by scalar_tac
    have u1 : hi8.val < 2 ^ 8 := by scalar_tac
    have e8 : s8.val = hi8.val * 2 ^ 8 := by
      rw [e8, Nat.shiftLeft_eq]; simp only [U32.size, U32.numBits, UScalarTy.numBits]; simp; omega
    have em : (core.convert.num.FromU32U8.from lo ||| s8).val = num (bytes masks.val) (2 * i.val) 2 := by
      rw [or_high (k := 8) (by simpa using u0) e8, num_two _ _ (by omega), ← ha, show a.val + 1 = c.val by omega, ← elo, ← ehi]
      simp; omega
    generalize core.convert.num.FromU32U8.from lo ||| s8 = m at em
    step as ⟨d, hd⟩
    step as ⟨t, ht⟩
    refine spec_bind (slice_index s d (by omega)) fun row er => spec_bind (Refine.Mldsa.read_spec row t (by show _ < 256; omega)) fun x ex => ?_
    have ex : x.val = word s.val i.val := by rw [ex, er, hd, ht]; rfl
    have next : (if up = true then ok (core.num.U32.wrapping_add x m) else ok (core.num.U32.wrapping_sub x m)) ⦃ y =>
        (y.val : ℤ) % 2 ^ 32 = (x.val + (if up then 1 else -1) * m.val) % 2 ^ 32 ⦄ := by
      have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      have := m.hBounds
      split
      · simp only [spec_ok, core.num.U32.wrapping_add_val_eq, UScalar.size_UScalarTyU32, sz]; omega
      · simp only [spec_ok, core.num.U32.wrapping_sub_val_eq, UScalar.size_UScalarTyU32, sz]
        simp only [UScalarTy.numBits] at this; omega
    refine spec_bind next fun y ey => spec_bind (shift_grid grid hg) fun top et => ?_
    have p0 : 0 < 2 ^ grid.val := by positivity
    step as ⟨low, el⟩
    step as ⟨d', hd'⟩
    step as ⟨t', ht'⟩
    step as ⟨row', back, er', eb⟩
    step as ⟨new, en⟩
    have ws (p : ℕ) : word (back new).val p = if p = i.val then (y &&& low).val else word s.val p := by
      rw [eb, en, er', Slice.set_val_eq, ← getElem!_pos s.val d'.val (by omega), word_set _ _ _ _ (by omega) (by omega),
        show 256 * d'.val + t'.val = i.val by omega]
    refine ⟨_, rfl, by rw [eb]; simp [l], fun p hp => ?_⟩
    rw [ws]
    by_cases k : p = i.val
    · have dv : (2 : ℤ) ^ grid.val ∣ 2 ^ 32 := pow_dvd_pow _ (by omega)
      rw [if_pos k, and_low (k := grid.val) (by rw [el, et]), if_pos (by omega)]
      push_cast
      rw [← Int.emod_emod_of_dvd _ dv, ey, Int.emod_emod_of_dvd _ dv, ex, val _ (by omega), if_neg (lt_irrefl _), em, k]
    · rw [if_neg k, val p hp]; simp only [show p < i.val + 1 ↔ p < i.val by omega]
  · rintro it it' s e ⟨l, val⟩
    simp only [keygen.mask_fraction_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, fun p hp => by rw [val p hp, if_pos (by omega)]⟩
end Refine.RimeWider.Late
