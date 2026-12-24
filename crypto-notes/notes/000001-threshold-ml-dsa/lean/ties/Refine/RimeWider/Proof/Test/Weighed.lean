import Refine.RimeWider.Proof.Test.Shift
import Refine.AllLive.Proof.Accept
/-! # The weighed products and the pad -/
noncomputable section
namespace Refine.RimeWider.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range sum_range_succ sum_congr)
open AllLive.Tie (vec_index slice_index sum_flat)
open Refine.Mldsa (read_spec)

/-- A loop that adds F i to a word at turn i. -/
theorem add_loop (body : Span × I128 → Result (ControlFlow (Span × I128) I128)) (n : Usize) (s : I128) (F : ℕ → ℤ) (B : ℤ)
    (hF : ∀ j < n.val, |F j| ≤ B)
    (hs : ∀ (i : Usize) it it' (x : I128), i.val < n.val → nextOf it = ok (some i, it') → |x.val| ≤ |s.val| + i.val * B →
      body (it, x) ⦃ r => ∃ y, r = cont (it', y) ∧ y.val = x.val + F i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val = s.val + ∑ j ∈ range n.val, F j ⦄ := by
  refine index_loop body (fun i x => x.val = s.val + ∑ j ∈ range i, F j ∧ |x.val| ≤ |s.val| + i * B) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e h2) ?_
    rintro _ ⟨y, rfl, hy⟩
    refine ⟨y, rfl, by rw [hy, h1, sum_range_succ, add_assoc], ?_⟩
    have := hF _ hi
    rw [hy]; push_cast; linarith [abs_add_le x.val (F i.val)]
  · rintro it it' x e ⟨h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h1⟩
/-- The weight of polynomial l. -/
def weight (l : ℕ) : ℤ := if l < 5 then 1 else 32
theorem wt_eq (a b : Pair) :
    wt a b = ∑ l ∈ range 11, ∑ j ∈ range 256, weight l * coef a (256 * l + j) * coef b (256 * l + j) := by
  have one : ∑ p, a.1 p * b.1 p = ∑ l ∈ range 5, ∑ j ∈ range 256, coef a (256 * l + j) * coef b (256 * l + j) := by
    rw [← sum_flat 5 fun l j => coef a (256 * l + j) * coef b (256 * l + j)]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.div_add_mod, coef, coef, dif_pos p.isLt, dif_pos p.isLt]
  have two : ∑ p, a.2 p * b.2 p = ∑ l ∈ range 6, ∑ j ∈ range 256, coef a (256 * (5 + l) + j) * coef b (256 * (5 + l) + j) := by
    rw [← sum_flat 6 fun l j => coef a (256 * (5 + l) + j) * coef b (256 * (5 + l) + j)]
    refine sum_congr rfl fun p _ => ?_
    have := p.isLt
    have e : 256 * (5 + p.val / 256) + p.val % 256 - 1280 = p.val := by omega
    rw [coef, coef, dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
    simp only [e]
  rw [wt, one, two, show 11 = 5 + 6 from rfl, Finset.sum_range_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun l hl => sum_congr rfl fun j _ => by rw [weight, if_pos (Finset.mem_range.1 hl), one_mul]
  · refine sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [weight, if_neg (by omega), mul_assoc]
theorem term_le {w a b : ℤ} (hw : |w| ≤ 32) (ha : |a| ≤ 2 ^ 36) (hb : |b| ≤ 2 ^ 36) : |w * a| ≤ 2 ^ 41 ∧ |w * a * b| ≤ 2 ^ 77 := by
  have h : |w * a| ≤ 2 ^ 41 := by rw [abs_mul]; exact (mul_le_mul hw ha (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨h, by rw [abs_mul]; exact (mul_le_mul h hb (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩
theorem weight_le (l : ℕ) : |weight l| ≤ 32 := by unfold weight; split_ifs <;> norm_num
theorem row_le {a b : Pair} (ha : Small (2 ^ 36) a) (hb : Small (2 ^ 36) b) (l : ℕ) :
    |∑ j ∈ range 256, weight l * coef a (256 * l + j) * coef b (256 * l + j)| ≤ 2 ^ 85 :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun _ _ => (term_le (weight_le l) (ha _) (hb _)).2).trans
    (by norm_num))
theorem weight_spec (l : Usize) : (if l < params.L then ok 1#i128 else ok 32#i128 : Result I128) ⦃ w => w.val = weight l.val ⦄ := by
  rw [L_val, weight]
  split_ifs with c c' c'
  · exact (spec_ok _).2 rfl
  · exact absurd c c'
  · exact absurd c' c
  · exact (spec_ok _).2 rfl
theorem wide32 (x : I32) : (core.convert.num.FromI128I32.from x).val = x.val := by simp
theorem wide64 (x : I64) : (core.convert.num.FromI128I64.from x).val = x.val := by simp

theorem weighed_spec (y : alloc.vec.Vec SignedPoly) (v : alloc.vec.Vec Long) {a b : Pair} (hy : IsVec y.val a) (hv : IsVec v.val b)
    (ha : Small (2 ^ 36) a) (hb : Small (2 ^ 36) b) : accept.weighed y v ⦃ s => s.val = wt a b ⦄ := by
  unfold accept.weighed accept.weighed_loop0
  rw [L_val, K_val]
  step as ⟨n, hn⟩
  have hn : n.val = 11 := by scalar_tac
  refine spec_mono (add_loop _ n _ _ (2 ^ 85) (fun l _ => row_le ha hb l) ?_ ?_) fun s hs => by rw [hs, hn, wt_eq]; simp
  · intro l it it' s hl e h
    simp only [accept.weighed_loop0.body, e, bind_tc_ok]
    refine spec_bind (weight_spec l) fun w hw => ?_
    unfold accept.weighed_loop0_loop0
    refine spec_bind (add_loop _ _ _ (fun j => weight l.val * coef a (256 * l.val + j) * coef b (256 * l.val + j)) (2 ^ 77)
      (fun j _ => (term_le (weight_le _) (ha _) (hb _)).2) ?_ ?_) fun t ht => (spec_ok _).2 ⟨t, rfl, ht⟩
    · intro j it it' t hj e h'
      have hj : j.val < 256 := hj
      simp only [accept.weighed_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (vec_index y l (by rw [hy.1]; omega)) fun u hu => spec_bind (read_spec u j hj) fun c hc => ?_
      have ec : (core.convert.num.FromI128I32.from c).val = coef a (256 * l.val + j.val) := by
        rw [wide32, hc, hu, ← co_at _ _ hj, hy.2 _ (by omega)]
      obtain ⟨b1, b2⟩ := term_le (weight_le l.val) (ha (256 * l.val + j.val)) (hb (256 * l.val + j.val))
      rw [abs_le, ← hw, ← ec] at b1 b2
      refine spec_bind (I128.mul_spec (by scalar_tac) (by scalar_tac)) fun f hf => ?_
      refine spec_bind (vec_index v l (by rw [hv.1]; omega)) fun u' hu' => spec_bind (read_spec u' j hj) fun d hd => ?_
      have ed : (core.convert.num.FromI128I64.from d).val = coef b (256 * l.val + j.val) := by
        rw [wide64, hd, hu', ← co_at _ _ hj, hv.2 _ (by omega)]
      rw [← ed, ← hf] at b2
      refine spec_bind (I128.mul_spec (by scalar_tac) (by scalar_tac)) fun g hg => ?_
      have : |t.val| ≤ 2 ^ 90 := by simp only [show (0#i128 : I128).val = 0 from rfl, abs_zero] at h; omega
      rw [abs_le] at this
      exact spec_bind (I128.add_spec (by scalar_tac) (by scalar_tac)) fun k hk => (spec_ok _).2 ⟨k, rfl, by rw [hk, hg, hf, hw, ec, ed]⟩
    · intro it it' t e; simp [accept.weighed_loop0_loop0.body, e]
  · intro it it' s e; simp [accept.weighed_loop0.body, e]
theorem weighed_self_spec (v : alloc.vec.Vec Long) {b : Pair} (hv : IsVec v.val b) (hb : Small (2 ^ 36) b) :
    accept.weighed_self v ⦃ s => s.val = wt b b ⦄ := by
  unfold accept.weighed_self accept.weighed_self_loop0
  rw [L_val, K_val]
  step as ⟨n, hn⟩
  have hn : n.val = 11 := by scalar_tac
  refine spec_mono (add_loop _ n _ _ (2 ^ 85) (fun l _ => row_le hb hb l) ?_ ?_) fun s hs => by rw [hs, hn, wt_eq]; simp
  · intro l it it' s hl e h
    simp only [accept.weighed_self_loop0.body, e, bind_tc_ok]
    refine spec_bind (weight_spec l) fun w hw => ?_
    unfold accept.weighed_self_loop0_loop0
    refine spec_bind (add_loop _ _ _ (fun j => weight l.val * coef b (256 * l.val + j) * coef b (256 * l.val + j)) (2 ^ 77)
      (fun j _ => (term_le (weight_le _) (hb _) (hb _)).2) ?_ ?_) fun t ht => (spec_ok _).2 ⟨t, rfl, ht⟩
    · intro j it it' t hj e h'
      have hj : j.val < 256 := hj
      simp only [accept.weighed_self_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (vec_index v l (by rw [hv.1]; omega)) fun u hu => spec_bind (read_spec u j hj) fun c hc => ?_
      have ec : (core.convert.num.FromI128I64.from c).val = coef b (256 * l.val + j.val) := by
        rw [wide64, hc, hu, ← co_at _ _ hj, hv.2 _ (by omega)]
      obtain ⟨b1, b2⟩ := term_le (weight_le l.val) (hb (256 * l.val + j.val)) (hb (256 * l.val + j.val))
      rw [abs_le, ← hw, ← ec] at b1 b2
      refine spec_bind (I128.mul_spec (by scalar_tac) (by scalar_tac)) fun f hf => ?_
      refine spec_bind (vec_index v l (by rw [hv.1]; omega)) fun u' hu' => spec_bind (read_spec u' j hj) fun d hd => ?_
      obtain rfl : d = c := by rw [hd, hc, hu, hu']
      rw [← hf] at b2
      refine spec_bind (I128.mul_spec (by scalar_tac) (by scalar_tac)) fun g hg => ?_
      have : |t.val| ≤ 2 ^ 90 := by simp only [show (0#i128 : I128).val = 0 from rfl, abs_zero] at h; omega
      rw [abs_le] at this
      exact spec_bind (I128.add_spec (by scalar_tac) (by scalar_tac)) fun k hk => (spec_ok _).2 ⟨k, rfl, by rw [hk, hg, hf, hw, ec]⟩
    · intro it it' t e; simp [accept.weighed_self_loop0_loop0.body, e]
  · intro it it' s e; simp [accept.weighed_self_loop0.body, e]

theorem pad_sum (g : Slice I32) (hl : g.val.length = 4) (h : ∀ d < 4, |(g.val[d]!).val| < 2 ^ 20) :
    accept.pad g ⦃ v => v.val = ∑ d ∈ range 4, 2 ^ (14 * d) * (g.val[d]!).val ⦄ := by
  unfold accept.pad accept.pad_loop accept.PAD_DRAWS
  refine index_loop _ (fun i (x : I64) => x.val = ∑ d ∈ range i, 2 ^ (14 * d) * (g.val[d]!).val ∧ |x.val| ≤ 2 ^ (14 * i + 7))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < 4 := hi
    simp only [accept.pad_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_index g i (by omega)) fun a ha => ?_
    step as ⟨k, hk⟩
    refine spec_bind (IScalar.ShiftLeft_spec _ k (by simp; omega)) fun s ⟨hs, _⟩ => ?_
    have b := abs_lt.1 (h _ hi)
    rw [← ha] at b
    rw [abs_le] at h2
    have ea : (core.convert.num.FromI64I32.from a).val = a.val := by simp
    have es : s.val = 2 ^ (14 * i.val) * a.val := by
      rw [hs, ea, Int.shiftLeft_eq, hk, mul_comm]
      refine AllLive.Tie.bmod64 ?_
      interval_cases i.val <;> omega
    have ew : (core.num.I64.wrapping_add x s).val = x.val + s.val :=
      AllLive.Tie.wrap_add64 x s (by rw [es, abs_lt]; interval_cases i.val <;> omega)
    refine (spec_ok _).2 ⟨_, rfl, by rw [ew, es, h1, sum_range_succ, ha], ?_⟩
    rw [ew, es, abs_le]; interval_cases i.val <;> omega
  · rintro it it' x e ⟨h1, -⟩
    simp only [accept.pad_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
end Refine.RimeWider.Check
