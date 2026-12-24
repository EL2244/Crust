import Refine.RimeEarned.Proof.Spectrum.Sparse
/-! # The spectrum of a challenge -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Refine.Mldsa (read_spec set_get)
open Whiteout (cosine)

def sqSum (re im : ℤ) : ℕ := ((re.natAbs + 49) ^ 2 + (im.natAbs + 49) ^ 2) >>> 40 + 1
theorem Spec_eq (z : R) {t} (ht : t < 128) :
    Spec z t = sqSum (∑ a ∈ range 256, co z a * cosAt a t) (∑ a ∈ range 256, co z a * sinAt a t) := by
  have e (i : Fin 256) : co z i = z.get i := co_eq z i.isLt
  rw [← Fin.sum_univ_eq_sum_range fun a => co z a * cosAt a t, ← Fin.sum_univ_eq_sum_range fun a => co z a * sinAt a t]
  simp only [Spec, Whiteout.spectrum, sqSum, e, cosAt, sinAt, Fin.val_ofNat, Nat.mod_eq_of_lt ht]
theorem square_spec (re im : I32) (h : |re.val| ≤ 118 * 2 ^ 24 ∧ |im.val| ≤ 118 * 2 ^ 24) :
    spectrum.square re im ⦃ r => r.val = sqSum re.val im.val ⦄ := by
  unfold spectrum.square
  refine spec_bind (Word.abs32 re) fun i ei => spec_bind (Word.of_u32 i) fun i1 e1 => ?_
  have : i1.val ≤ 118 * 2 ^ 24 := by have := abs_le.1 h.1; omega
  step as ⟨a, ea⟩
  refine spec_bind (Word.abs32 im) fun i2 e2 => spec_bind (Word.of_u32 i2) fun i3 e3 => ?_
  have : i3.val ≤ 118 * 2 ^ 24 := by have := abs_le.1 h.2; omega
  step as ⟨b, eb⟩
  have ha : a.val * a.val ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  have hb : b.val * b.val ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have v4 : i4.val = a.val * a.val := by
    rw [e4, core.num.U64.wrapping_mul_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  have v5 : i5.val = b.val * b.val := by
    rw [e5, core.num.U64.wrapping_mul_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  have v6 : i6.val = a.val * a.val + b.val * b.val := by
    rw [e6, core.num.U64.wrapping_add_val_eq, Scalar.size_eq, v4, v5]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  step as ⟨i7, e7⟩
  have : i7.val < 2 ^ 24 := by rw [e7, Nat.shiftRight_eq_div_pow]; omega
  step as ⟨i8, e8⟩
  have v8 : i8.val = i7.val := by scalar_tac
  step as ⟨r, er⟩
  rw [er, v8, e7, v6, ea, eb, e1, e3, ei, e2, sqSum, pow_two, pow_two]
theorem add_signed_spec (sum y : Array I32 128#usize) (mask : I32) (sg : ℤ) (hm : sg = 1 ∧ mask.val = 0 ∨ sg = -1 ∧ mask.val = -1)
    (hs : ∀ t < 128, |(sum.val[t]!).val| ≤ 59 * 2 ^ 24 ∧ |(y.val[t]!).val| ≤ 2 ^ 24) :
    spectrum.add_signed sum y mask ⦃ r => ∀ t < 128, (r.val[t]!).val = (sum.val[t]!).val + sg * (y.val[t]!).val ⦄ := by
  unfold spectrum.add_signed spectrum.add_signed_loop
  rw [roots_eq]
  refine spec_mono (fill_loop _ (fun t (v : I32) => v.val = (sum.val[t]!).val + sg * (y.val[t]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr j hj => hr.1 j (by simp) hj
  · intro j it it' o _ hj e _ rest
    have hj : j.val < 128 := hj
    simp only [spectrum.add_signed_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec o j hj) fun i ei => spec_bind (read_spec y j hj) fun i1 e1 => ?_
    rw [rest j.val (.inr le_rfl)] at ei
    obtain ⟨b1, b2⟩ := hs j hj
    rw [← ei, abs_le] at b1; rw [← e1, abs_le] at b2
    have x := Scalar.sign_xor (s := mask) (c := sg = -1) (by rcases hm with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]) i1
    have r : (i1 ^^^ mask).val - mask.val = sg * i1.val := by rw [x]; rcases hm with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have s : |sg * i1.val| ≤ 2 ^ 24 := by rcases hm with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a, abs_le] <;> omega
    refine spec_bind (Pₘ := (· = i1 ^^^ mask)) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    refine spec_bind (Word.sub32 _ mask (by rw [r]; omega)) fun i3 e3 => ?_
    rw [r] at e3
    refine spec_bind (Word.add32 i i3 (by rw [e3, abs_lt]; rw [abs_le] at s; omega)) fun i4 e4 => ?_
    step as ⟨a, ea⟩
    exact ⟨i4, by rw [e4, e3, ei, e1], by rw [ea]⟩
  · intro it it' o e
    simp only [spectrum.add_signed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

/-- Entry t of the row a of the table, if a has the parity b. -/
def tab (b a t : ℕ) : ℤ := if a % 2 = b then (if t < 64 then cosAt a t else sinAt a (t - 64)) else 0
theorem tab_small (b a t : ℕ) : |tab b a t| ≤ 2 ^ 24 := by
  unfold tab; split_ifs
  exacts [cosine_small (Nat.mod_lt _ (by norm_num)), cosine_small (Nat.mod_lt _ (by norm_num)), by norm_num]
def halfSum (z : R) (b t : ℕ) : ℤ := ∑ a ∈ range 256, co z a * tab b a t
theorem halves_spec {s z t} (h : IsSparse s z) (ht : spectrum.Tables.new = ok t) :
    spectrum.Sparse.spectrum_loop0 { start := 0#usize, «end» := s.len } s.len s.at s.back t
      (Array.repeat 2#usize (Array.repeat 128#usize 0#i32)) ⦃ v => ∀ b < 2, ∀ j < 128, ((v.val[b]!).val[j]!).val = halfSum z b j ⦄ := by
  unfold spectrum.Sparse.spectrum_loop0
  obtain ⟨tl, tv⟩ := power_table ht
  let I (k : ℕ) (v : Array (Array I32 128#usize) 2#usize) : Prop := ∀ b < 2, ∀ j < 128, |((v.val[b]!).val[j]!).val| ≤ (k : ℤ) * 2 ^ 24 ∧
    ((v.val[b]!).val[j]!).val = ∑ n ∈ range k, co z (support z 256)[n]! * tab b (support z 256)[n]! j
  refine spec_mono (index_loop _ I (I s.len.val) _ _ _ (by simp) (fun b hb j hj => by
    rw [Word.repeat_at 2#usize _ hb, Word.repeat_at 128#usize _ hj]; simp) ?_ ?_) fun v hv b hb j hj => ?_
  · intro n it it' v hn e hv
    have hn : n.val < s.len.val := hn
    have := h.len_le
    obtain ⟨p1, p2, p3⟩ := h.place hn
    simp only [spectrum.Sparse.spectrum_loop0.body, e, bind_tc_ok]
    refine spec_bind (read_spec _ n (show _ < 64 by omega)) fun i1 e1 => spec_bind (Word.of_u8 i1) fun a ea => ?_
    rw [e1, p1] at ea
    step as ⟨i2, e2⟩
    have l2 : i2.val < 2 := by omega
    step as ⟨a3, back, e3, eb⟩
    step as ⟨a4, e4⟩
    rw [← getElem!_pos] at e3 e4
    refine spec_bind (sign_at_spec h n hn) fun sg es => spec_bind (Word.of_i16 sg) fun i4 v4 => ?_
    step as ⟨i5, e5⟩
    have r4 (j : ℕ) (hj : j < 128) : (a4.val[j]!).val = tab i2.val (support z 256)[n.val]! j := by
      rw [tab, if_pos (by omega), e4, ea]
      split
      · exact (tv _ p2 j ‹_›).1
      · have := (tv _ p2 (j - 64) (by omega)).2; rwa [show 64 + (j - 64) = j by omega] at this
    have sgn : co z (support z 256)[n.val]! = 1 ∧ i5.val = 0 ∨ co z (support z 256)[n.val]! = -1 ∧ i5.val = -1 := by
      rw [e5, v4, es]
      rcases h.ball.1 _ p2 with d | d | d
      · rw [d]; exact .inr ⟨rfl, by decide⟩
      · exact absurd d p3
      · rw [d]; exact .inl ⟨rfl, by decide⟩
    refine spec_bind (add_signed_spec a3 a4 i5 _ sgn fun j hj => ⟨by rw [e3]; exact (hv _ l2 j hj).1.trans (by omega),
      by rw [r4 j hj]; exact tab_small ..⟩) fun r hr => (spec_ok _).2 ⟨_, rfl, fun b hb j hj => ?_⟩
    have m : |co z (support z 256)[n.val]! * tab b (support z 256)[n.val]! j| ≤ 2 ^ 24 := by
      rw [abs_mul]
      nlinarith [h.ball.le p2, tab_small b (support z 256)[n.val]! j, abs_nonneg (co z (support z 256)[n.val]!),
        abs_nonneg (tab b (support z 256)[n.val]! j)]
    have key : (((back r).val[b]!).val[j]!).val = ((v.val[b]!).val[j]!).val +
        co z (support z 256)[n.val]! * tab b (support z 256)[n.val]! j := by
      rw [eb, set_get _ _ _ _ l2]
      split
      · rename_i d; rw [hr j hj, e3, r4 j hj, d]
      · rw [tab, if_neg (by omega)]; simp
    rw [key, sum_range_succ, ← (hv b hb j hj).2]
    refine ⟨(abs_add_le _ _).trans ?_, rfl⟩
    have := (hv b hb j hj).1
    push_cast; linarith
  · intro it it' v e hv
    simp only [spectrum.Sparse.spectrum_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  · rw [(hv b hb j hj).2, ← h.support_all, sum_places _ fun a => co z a * tab b a j, support_sum]; rfl

/-- The root 127 - t has the parts of the root t, up to signs that follow the parity of the power. -/
theorem mirror (a : ℕ) {t} (ht : t < 64) : cosAt a (127 - t) = (if a % 2 = 0 then 1 else -1) * cosAt a t ∧
    sinAt a (127 - t) = -((if a % 2 = 0 then 1 else -1) * sinAt a t) := by
  have e : a * (2 * (127 - t) + 1) + a * (2 * t + 1) = 256 * a := by rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
  unfold cosAt sinAt
  generalize a * (2 * (127 - t) + 1) = y at e ⊢
  generalize a * (2 * t + 1) = x at e ⊢
  have n1 := cosine_neg (Nat.mod_lt x (show 0 < 512 by norm_num))
  have n2 := cosine_neg (Nat.mod_lt (x + 384) (show 0 < 512 by norm_num))
  have h1 := cosine_half (Nat.mod_lt (512 - x % 512) (show 0 < 512 by norm_num))
  have h2 := cosine_half (Nat.mod_lt (512 - (x + 384) % 512) (show 0 < 512 by norm_num))
  split
  · rw [show y % 512 = (512 - x % 512) % 512 by omega, show (y + 384) % 512 = ((512 - (x + 384) % 512) % 512 + 256) % 512 by omega,
      n1, h2, n2]; simp
  · rw [show y % 512 = ((512 - x % 512) % 512 + 256) % 512 by omega, show (y + 384) % 512 = (512 - (x + 384) % 512) % 512 by omega,
      h1, n1, n2]; simp
theorem Spec_halves (z : R) {t} (ht : t < 64) :
    Spec z t = sqSum (halfSum z 0 t + halfSum z 1 t) (halfSum z 0 (64 + t) + halfSum z 1 (64 + t)) ∧
    Spec z (127 - t) = sqSum (halfSum z 0 t - halfSum z 1 t) (halfSum z 0 (64 + t) - halfSum z 1 (64 + t)) := by
  have n : ¬ 64 + t < 64 := by omega
  rw [Spec_eq z (by omega), Spec_eq z (by omega)]
  simp only [halfSum, ← sum_add_distrib, ← sum_sub_distrib, tab, if_pos ht, if_neg n, Nat.add_sub_cancel_left]
  refine ⟨congrArg₂ sqSum (sum_congr rfl fun a _ => ?_) (sum_congr rfl fun a _ => ?_), ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one a with d | d <;> simp [d]
  · rcases Nat.mod_two_eq_zero_or_one a with d | d <;> simp [d]
  · have neg (u v : ℤ) : sqSum u (-v) = sqSum u v := by simp [sqSum]
    rw [← neg, ← sum_neg_distrib]
    refine congrArg₂ sqSum (sum_congr rfl fun a _ => ?_) (sum_congr rfl fun a _ => ?_)
    · rw [(mirror a ht).1]; rcases Nat.mod_two_eq_zero_or_one a with d | d <;> simp [d]
    · rw [(mirror a ht).2]; rcases Nat.mod_two_eq_zero_or_one a with d | d <;> simp [d]

theorem sparse_spectrum_spec {s z t} (h : IsSparse s z) (ht : spectrum.Tables.new = ok t) :
    spectrum.Sparse.spectrum s t ⦃ a => NatsAre 128 a.val (Spec z) ⦄ := by
  unfold spectrum.Sparse.spectrum
  refine spec_bind (halves_spec h ht) fun v hv => ?_
  unfold spectrum.Sparse.spectrum_loop1
  have small (b j : ℕ) : -(59 * 2 ^ 24) ≤ halfSum z b j ∧ halfSum z b j ≤ 59 * 2 ^ 24 :=
    abs_le.1 (h.ball.sum_le _ (fun a _ => tab_small b a j) _ subset_rfl)
  let I (k : ℕ) (o : Array U32 128#usize) : Prop := ∀ j < k, (o.val[j]!).val = Spec z j ∧ (o.val[127 - j]!).val = Spec z (127 - j)
  refine spec_mono (index_loop _ I (I 64) _ _ _ (by simp) (fun j hj => by simp at hj) ?_ ?_) fun o ho =>
    natsAre_iff.2 ⟨o.property, fun j hj => ?_⟩
  · intro j it it' o hj e ho
    have hj : j.val < 64 := hj
    simp only [spectrum.Sparse.spectrum_loop1.body, e, bind_tc_ok]
    refine spec_bind (read_spec v 0#usize (by decide)) fun ev e0 => spec_bind (read_spec v 1#usize (by decide)) fun od e1 => ?_
    have rd0 (i : Usize) (hi : i.val < 128) : ev.index_usize i ⦃ r => r.val = halfSum z 0 i.val ⦄ :=
      spec_mono (read_spec ev i hi) fun r er => by rw [er, e0]; exact hv 0 (by norm_num) _ hi
    have rd1 (i : Usize) (hi : i.val < 128) : od.index_usize i ⦃ r => r.val = halfSum z 1 i.val ⦄ :=
      spec_mono (read_spec od i hi) fun r er => by rw [er, e1]; exact hv 1 (by norm_num) _ hi
    have a0 := small 0 j.val; have a1 := small 1 j.val; have b0 := small 0 (64 + j.val); have b1 := small 1 (64 + j.val)
    refine spec_bind (rd0 j (by omega)) fun i ei => spec_bind (rd1 j (by omega)) fun i1 e1 => ?_
    refine spec_bind (Word.add32 i i1 (by rw [abs_lt]; omega)) fun i2 e2 => ?_
    step as ⟨i3, e3⟩
    refine spec_bind (rd0 i3 (by omega)) fun i4 e4 => ?_
    step as ⟨i5, e5⟩
    refine spec_bind (rd1 i5 (by omega)) fun i6 e6 => ?_
    rw [e3] at e4; rw [e5] at e6
    refine spec_bind (Word.add32 i4 i6 (by rw [abs_lt]; omega)) fun i7 e7 => ?_
    refine spec_bind (square_spec i2 i7 (by rw [abs_le, abs_le]; omega)) fun i8 e8 => ?_
    step as ⟨o1, eo1⟩
    refine spec_bind (rd0 j (by omega)) fun i9 e9 => spec_bind (rd1 j (by omega)) fun i10 e10 => ?_
    refine spec_bind (Word.sub32 i9 i10 (by rw [abs_lt]; omega)) fun i11 e11 => ?_
    step as ⟨i12, e12⟩
    refine spec_bind (rd0 i12 (by omega)) fun i13 e13 => ?_
    step as ⟨i14, e14⟩
    refine spec_bind (rd1 i14 (by omega)) fun i15 e15 => ?_
    rw [e12] at e13; rw [e14] at e15
    refine spec_bind (Word.sub32 i13 i15 (by rw [abs_lt]; omega)) fun i16 e16 => ?_
    refine spec_bind (square_spec i11 i16 (by rw [abs_le, abs_le]; omega)) fun i17 e17 => ?_
    step as ⟨i18, e18⟩
    step as ⟨a, ea⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [ea, set_get _ _ _ _ (show i18.val < 128 by omega), set_get _ _ _ _ (show i18.val < 128 by omega), eo1,
      set_get _ _ _ _ (show j.val < 128 by omega), set_get _ _ _ _ (show j.val < 128 by omega), if_neg (by omega),
      if_neg (show ¬ 127 - k = j.val by omega)]
    by_cases d : k = j.val
    · rw [if_pos d, if_pos (by omega), d, (Spec_halves z hj).1, (Spec_halves z hj).2, e8, e2, e7, ei, e1, e4, e6, e17, e11, e16, e9,
        e10, e13, e15]
      exact ⟨rfl, rfl⟩
    · rw [if_neg d, if_neg (by omega)]; exact ho k (by omega)
  · intro it it' o e ho
    simp only [spectrum.Sparse.spectrum_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · by_cases c : j < 64
    · exact (ho j c).1
    · have := (ho (127 - j) (by omega)).2; rwa [show 127 - (127 - j) = j by omega] at this
end Refine.RimeEarned
