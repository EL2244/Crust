import Refine.RimeWider.Proof.Test.Matched.Add
import Refine.RimeWider.Proof.Test.Wide
import Refine.RimeWider.Proof.Rows
/-! # keycheck.rs: the correlations of a rest, their spread, and the range -/
noncomputable section
namespace Refine.RimeWider.Matched
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open AllLive (coef)
open Finset (range sum_range_succ sum_congr Ico)
open Refine.Mldsa (read_spec set_get)

open Refine.RimeWider.Check (wideVal magnitude_spec product_spec wide_add_spec wideVal_zero)
open AllLive.Tie (vec_index or_nonneg)

/-- The clamped correlations that the code sums: the first k₁ rows with weight 1 and the k₂ rows from row 5 on with weight 32. -/
def sumCorr (r : List Long) (k₁ k₂ : ℕ) (d : Fin 256) : ℤ :=
  ∑ l ∈ range k₁, AllLive.Tie.corr (clipf (poly r[l]!)) d + 32 * ∑ l ∈ range k₂, AllLive.Tie.corr (clipf (poly r[5 + l]!)) d
theorem sumCorr_le (r : List Long) (k₁ k₂ : ℕ) (d : Fin 256) : |sumCorr r k₁ k₂ d| ≤ (k₁ + 32 * k₂) * 2 ^ 68 := by
  unfold sumCorr
  have s1 : |∑ l ∈ range k₁, AllLive.Tie.corr (clipf (poly r[l]!)) d| ≤ k₁ * 2 ^ 68 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => corr_clip_le _ d).trans (by simp))
  have s2 : |∑ l ∈ range k₂, AllLive.Tie.corr (clipf (poly r[5 + l]!)) d| ≤ k₂ * 2 ^ 68 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => corr_clip_le _ d).trans (by simp))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 32)]
  push_cast; linarith

/-- The two loops over the rows of the rest. -/
theorem corrs_spec (r : alloc.vec.Vec Long) (hr : r.val.length = 11)
    (hx : ∀ l < 11, ∀ j < 256, |((r.val[l]!).val[j]!).val| ≤ 2 ^ 62) :
    (do let a1 ← keycheck.matched_loop0 ⟨0#usize, params.L⟩ r (Array.repeat 128#usize 0#i128)
        keycheck.matched_loop1 ⟨0#usize, params.K⟩ r a1)
      ⦃ a => ∀ d (hd : d < 128), (a.val[d]!).val = sumCorr r.val 5 6 ⟨d, by omega⟩ ⦄ := by
  rw [L_val, K_val]
  have z : ∀ d < 128, ((Array.repeat 128#usize 0#i128).val[d]!).val = 0 := fun d hd => by
    rw [Array.repeat_val, getElem!_pos _ d (by simpa using hd), List.getElem_replicate]; rfl
  unfold keycheck.matched_loop0
  refine spec_bind (index_loop _ (fun k (a : Array I128 128#usize) => ∀ d (hd : d < 128),
      (a.val[d]!).val = sumCorr r.val k 0 ⟨d, by omega⟩)
      (fun a : Array I128 128#usize => ∀ d (hd : d < 128), (a.val[d]!).val = sumCorr r.val 5 0 ⟨d, by omega⟩) _ _ _
      (by simp) (fun d hd => by rw [z d hd]; simp [sumCorr]) ?_ ?_) ?_
  · rintro l it it' a hl en h
    have hl' : l.val < 5 := by simpa using hl
    unfold keycheck.matched_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (vec_index r l (by omega)) fun x hx' => ?_
    have ha : ∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 100 := fun d hd => by
      have : (l.val : ℤ) ≤ 5 := by omega
      rw [h d hd]; exact (sumCorr_le _ _ _ _).trans (by push_cast; nlinarith)
    refine spec_bind (add_correlation_spec 1#i128 (by decide) x (fun j hj => by rw [hx']; exact hx _ (by omega) j hj) a ha) fun a' h' =>
      (spec_ok _).2 ⟨_, rfl, fun d hd => ?_⟩
    rw [h' d hd, h d hd, hx', show (1#i128 : I128).val = 1 from rfl]
    simp only [sumCorr, sum_range_succ]
    ring
  · rintro it it' a en h
    unfold keycheck.matched_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  intro a0 h0
  unfold keycheck.matched_loop1
  refine index_loop _ (fun k (a : Array I128 128#usize) => ∀ d (hd : d < 128),
      (a.val[d]!).val = sumCorr r.val 5 k ⟨d, by omega⟩) _ _ _ _ (by simp) (fun d hd => by rw [h0 d hd]; rfl) ?_ ?_
  · rintro l it it' a hl en h
    have hl' : l.val < 6 := by simpa using hl
    unfold keycheck.matched_loop1.body
    simp only [en, bind_tc_ok]
    rw [L_val]
    step as ⟨i, hi⟩
    refine spec_bind (vec_index r i (by omega)) fun x hx' => ?_
    have ha : ∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 100 := fun d hd => by
      have : (l.val : ℤ) ≤ 6 := by omega
      rw [h d hd]; exact (sumCorr_le _ _ _ _).trans (by push_cast; nlinarith)
    refine spec_bind (add_correlation_spec 32#i128 (by decide) x (fun j hj => by rw [hx']; exact hx _ (by omega) j hj) a ha) fun a' h' =>
      (spec_ok _).2 ⟨_, rfl, fun d hd => ?_⟩
    rw [h' d hd, h d hd, hx', hi, show (32#i128 : I128).val = 32 from rfl]
    simp only [sumCorr, sum_range_succ]
    ring
  · rintro it it' a en h
    unfold keycheck.matched_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The sum of the squares of the correlations 1 to 127, in six words. -/
theorem spread_spec (a : Array I128 128#usize) (ha : ∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 80) :
    keycheck.matched_loop2 ⟨1#usize, 128#usize⟩ a (Array.repeat 6#usize 0#u64)
      ⦃ s => wideVal s = ∑ j ∈ Ico 1 128, (a.val[j]!).val.natAbs ^ 2 ⦄ := by
  unfold keycheck.matched_loop2
  refine index_loop _ (fun k (s : wide.Wide) => 1 ≤ k ∧ wideVal s = ∑ j ∈ Ico 1 k, (a.val[j]!).val.natAbs ^ 2 ∧
    wideVal s ≤ k * 2 ^ 160) _ _ _ _ (by simp) ⟨by simp, by rw [wideVal_zero]; simp, by rw [wideVal_zero]; simp⟩ ?_ ?_
  · rintro j it it' s hj en ⟨h0, h1, h2⟩
    have hj' : j.val < 128 := by simpa using hj
    unfold keycheck.matched_loop2.body
    simp only [en, bind_tc_ok]
    refine spec_bind (read_spec a j (by simpa using hj')) fun x hx => ?_
    have bx : x.val.natAbs ≤ 2 ^ 80 := by
      have h3 := ha j.val hj'
      rw [← hx, ← Int.natCast_natAbs] at h3
      exact_mod_cast h3
    refine spec_bind (magnitude_spec x) ?_
    rintro ⟨m, sg⟩ ⟨hm, -⟩
    refine spec_bind (product_spec m m) fun w hw => ?_
    have bw : wideVal w ≤ 2 ^ 160 := by rw [hw, hm]; nlinarith
    have jb : j.val ≤ 128 := by omega
    have sb : wideVal s ≤ 128 * 2 ^ 160 := h2.trans (Nat.mul_le_mul_right _ jb)
    refine spec_bind (wide_add_spec s w (by omega)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [hs', h1, Finset.sum_Ico_succ_top h0, hw, hm, hx, sq]
    · rw [hs']; rw [Nat.add_mul, one_mul]; omega
  · rintro it it' s en ⟨-, h1, -⟩
    unfold keycheck.matched_loop2.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩


/-- The range test: the sign of the or of 2^30 - v and 2^30 + v over all values v of the rest. -/
theorem beyond_spec (r : alloc.vec.Vec Long) (hr : ∀ l < r.val.length, ∀ j < 256, |((r.val[l]!).val[j]!).val| ≤ 2 ^ 62) :
    keycheck.beyond r ⦃ m => Mask m (¬ ∀ l < r.val.length, ∀ j < 256, |((r.val[l]!).val[j]!).val| ≤ 2 ^ 30) ⦄ := by
  unfold keycheck.beyond keycheck.beyond_loop0
  have mn : I64.min = -2 ^ 63 := by simp [I64.min, I64.numBits]
  have mx : I64.max = 2 ^ 63 - 1 := by simp [I64.max, I64.numBits]
  refine spec_bind (index_loop _ (fun k (o : I64) => 0 ≤ o.val ↔ ∀ l < k, ∀ j < 256, |((r.val[l]!).val[j]!).val| ≤ 2 ^ 30)
    (fun o : I64 => 0 ≤ o.val ↔ ∀ l < r.val.length, ∀ j < 256, |((r.val[l]!).val[j]!).val| ≤ 2 ^ 30) _ _ _
    (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · rintro l it it' o hl en h
    have hl' : l.val < r.val.length := by simpa using hl
    unfold keycheck.beyond_loop0.body
    simp only [en, bind_tc_ok]
    unfold keycheck.beyond_loop0_loop0
    refine spec_bind (index_loop _ (fun k (o' : I64) => 0 ≤ o'.val ↔ (∀ l' < l.val, ∀ j < 256, |((r.val[l']!).val[j]!).val| ≤ 2 ^ 30) ∧
      ∀ j < k, |((r.val[l.val]!).val[j]!).val| ≤ 2 ^ 30)
      (fun s' : I64 => 0 ≤ s'.val ↔ ∀ l' < l.val + 1, ∀ j < 256, |((r.val[l']!).val[j]!).val| ≤ 2 ^ 30) 0#usize 256#usize o
      (by simp) (by rw [h]; simp) ?_ ?_) fun s' hs' => (spec_ok _).2 ⟨_, rfl, hs'⟩
    · rintro j it2 it2' o' hj en2 h'
      have hj' : j.val < 256 := by simpa using hj
      unfold keycheck.beyond_loop0_loop0.body
      simp only [en2, bind_tc_ok, Std.lift]
      refine spec_bind (vec_index r l hl') fun row hrow => spec_bind (read_spec row j (by simpa using hj')) fun v hv => ?_
      have bv : |v.val| ≤ 2 ^ 62 := by rw [hv, hrow]; exact hr _ hl' _ hj'
      rw [abs_le] at bv
      refine spec_bind range_spec fun t ht => ?_
      refine spec_bind (I64.sub_spec (x := t) (y := v) (by rw [ht, mn]; omega) (by rw [ht, mx]; omega)) fun i2 h2 => ?_
      refine spec_bind (vec_index r l hl') fun row' hrow' => spec_bind (read_spec row' j (by simpa using hj')) fun v' hv' => ?_
      have ev : v'.val = v.val := by rw [hv', hrow', hv, hrow]
      refine spec_bind range_spec fun t' ht' => ?_
      refine spec_bind (I64.add_spec (x := t') (y := v') (by rw [ht', ev, mn]; omega) (by rw [ht', ev, mx]; omega)) fun i5 h5 => ?_
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [or_nonneg, or_nonneg, h', h2, h5, ht, ht', ev]
      constructor
      · rintro ⟨⟨a1, a2⟩, a3, a4⟩
        refine ⟨a1, fun j' hj2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj2 with c | c
        · exact a2 j' c
        · rw [c, ← hrow, ← hv, abs_le]; omega
      · rintro ⟨a1, a2⟩
        have := a2 j.val (by omega)
        rw [← hrow, ← hv, abs_le] at this
        exact ⟨⟨a1, fun j' hj2 => a2 j' (by omega)⟩, by omega, by omega⟩
    · rintro it2 it2' o' en2 h'
      unfold keycheck.beyond_loop0_loop0.body
      simp only [en2, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h']
      simp only [show ((256#usize : Usize).val) = 256 from rfl]
      constructor
      · rintro ⟨a1, a2⟩ l' hl2 j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl2 with c | c
        · exact a1 l' c j hj
        · rw [c]; exact a2 j hj
      · intro a; exact ⟨fun l' hl2 => a l' (by omega), a l.val (by omega)⟩
  · rintro it it' o en h
    unfold keycheck.beyond_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  refine spec_bind (IScalar.ShiftRight_IScalar_spec o 63#i32 (by simp) (by simp)) fun i1 ⟨h1, _⟩ => ?_
  have h1 : i1.val = if o.val < 0 then -1 else 0 := h1.trans (Scalar.shr_sign o (k := 63) rfl)
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (core.hint.black_box_spec _) fun m hm => ?_
  rw [hm]
  exact (Scalar.mask_of_sign h1 _).congr (by rw [← ho]; omega)

theorem corrs_then (r : alloc.vec.Vec Long) (hr : r.val.length = 11)
    (hx : ∀ l < 11, ∀ j < 256, |((r.val[l]!).val[j]!).val| ≤ 2 ^ 62) {β : Type} (k : Array I128 128#usize → Result β) (P : β → Prop)
    (hk : ∀ a : Array I128 128#usize, (∀ d (hd : d < 128), (a.val[d]!).val = sumCorr r.val 5 6 ⟨d, by omega⟩) → k a ⦃ P ⦄) :
    (do let a1 ← keycheck.matched_loop0 ⟨0#usize, params.L⟩ r (Array.repeat 128#usize 0#i128)
        let a2 ← keycheck.matched_loop1 ⟨0#usize, params.K⟩ r a1
        k a2) ⦃ P ⦄ := by
  have := spec_bind (corrs_spec r hr hx) hk
  simpa only [bind_assoc_eq] using this

/-! ## The rest's values -/
theorem in_range_iff (r : List Long) (y : Pair) (hr : IsVec r y) :
    (∀ l < 11, ∀ j < 256, |((r[l]!).val[j]!).val| ≤ 2 ^ 30) ↔ size y.1 ≤ 2 ^ 30 ∧ size y.2 ≤ 2 ^ 30 := by
  rw [size_le_iff_abs, size_le_iff_abs]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h (i.val / 256) (by omega) (i.val % 256) (by omega)
      rw [← co, hr.2 _ (by omega)] at this
      have e : coef y i.val = y.1 i := by unfold coef; rw [dif_pos i.isLt]
      rw [← e]; exact_mod_cast this
    · have := h ((1280 + i.val) / 256) (by omega) ((1280 + i.val) % 256) (by omega)
      rw [← co, hr.2 _ (by omega)] at this
      have e : coef y (1280 + i.val) = y.2 i := by
        unfold coef
        rw [dif_neg (show ¬ 1280 + i.val < 5 * 256 by omega), dif_pos (show 1280 + i.val - 1280 < 6 * 256 by omega)]
        exact congrArg y.2 (Fin.ext (by simp))
      rw [← e]; exact_mod_cast this
  · rintro ⟨h1, h2⟩ l hl j hj
    have q : ((r[l]!).val[j]!).val = coef y (256 * l + j) := by
      rw [← hr.2 _ (by omega), co, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]
    rw [q]; unfold coef
    split_ifs with c1 c2
    · exact_mod_cast h1 _
    · exact_mod_cast h2 _
    · norm_num
end Refine.RimeWider.Matched



