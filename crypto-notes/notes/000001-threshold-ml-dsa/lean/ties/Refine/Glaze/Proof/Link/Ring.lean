import Refine.Glaze.Proof.Base
import Refine.Mldsa.Proof.RingShift
/-! # The product with a challenge, and the pad of the score -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Mldsa (shifted set_get read_spec)

theorem ip_get (a : Ints) (j : ℕ) (hj : j < 256) : (ip a)[j] = (a.val[j]!).val := by rw [ip, Vector.getElem_ofFn]
theorem ip_get! (a : Ints) (j : ℕ) (hj : j < 256) : (ip a)[j]! = (a.val[j]!).val := by rw [getElem!_pos (ip a) j hj, ip_get]
theorem ip_ext {a : Ints} {w : R} (h : ∀ j (hj : j < 256), (a.val[j]!).val = w[j]) : ip a = w :=
  Vector.ext fun j hj => by rw [ip_get a j hj]; exact h j hj
theorem small_iff {e : ℕ} {x : R} : Small e x ↔ ∀ j (hj : j < 256), |x[j]| < 2 ^ e :=
  ⟨fun h j hj => h _ (Vector.getElem_mem hj), fun h v hv => by
    obtain ⟨j, hj, rfl⟩ := Vector.mem_iff_getElem.1 hv; exact h j hj⟩
theorem Small.get {e : ℕ} {a : Ints} (h : Small e (ip a)) (j : ℕ) (hj : j < 256) : |(a.val[j]!).val| < 2 ^ e :=
  ip_get a j hj ▸ small_iff.1 h j hj
theorem Small.mono {e e' : ℕ} {x : R} (h : Small e x) (he : e ≤ e') : Small e' x :=
  fun v hv => (h v hv).trans_le (pow_le_pow_right₀ (by norm_num) he)
theorem ip_toList (a : Ints) : (ip a).toList = ints a.val := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < 256 := by simpa using h1
  rw [Vector.getElem_toList, ip_get a i hi, getElem!_pos a.val i (by simpa using hi)]; simp [ints]
theorem repeat_get {T : Type} [Inhabited T] (N : Usize) (x : T) (j : ℕ) (h : j < N.val) : (Array.repeat N x).val[j]! = x := by
  rw [getElem!_pos _ j (by simpa using h)]; simp only [Array.repeat_val, List.getElem_replicate]
theorem N_val : ring.N.val = 256 := by simp [ring.N]

/-- The product as a sum of shifted copies of x. -/
theorem intProduct_get (x w : R) (k : ℕ) (hk : k < 256) :
    (intProduct x w)[k] = ∑ e ∈ Finset.range 256, w[e]! * shifted x e k := by
  rw [intProduct, Vector.getElem_ofFn, ← Fin.sum_univ_eq_sum_range (fun e => w[e]! * shifted x e k)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he := e.isLt
  unfold shifted
  rw [mul_comm, getElem!_pos w e.val he]
  by_cases h : e.val ≤ k
  · have hd : (⟨k, hk⟩ - e : Fin 256) = ⟨k - e.val, by omega⟩ := Fin.ext (by rw [Fin.val_sub]; simp only; omega)
    rw [if_pos h, if_pos (show e ≤ ⟨k, hk⟩ from h), getElem!_pos x _ (by omega)]
    simp only [hd, Fin.getElem_fin]
  · have hd : (⟨k, hk⟩ - e : Fin 256) = ⟨k + 256 - e.val, by omega⟩ := Fin.ext (by rw [Fin.val_sub]; simp only; omega)
    rw [if_neg h, if_neg (show ¬ e ≤ ⟨k, hk⟩ from h), getElem!_pos x _ (by omega)]
    simp only [hd, Fin.getElem_fin]
theorem shifted_ip (x : Ints) (i k : ℕ) (hi : i < 256) (hk : k < 256) :
    shifted (ip x) i k = if i ≤ k then (x.val[k - i]!).val else -(x.val[k + 256 - i]!).val := by
  unfold shifted
  split_ifs
  · rw [ip_get! _ _ (by omega)]
  · rw [ip_get! _ _ (by omega)]

/-- A loop on a..b whose turn j writes F at place i + j - d, and reads that place first. -/
theorem moved_loop (body : Span × Ints → Result (ControlFlow (Span × Ints) Ints)) (F : ℕ → ℤ) (i d : ℕ)
    (a b : Usize) (s : Ints) (hab : a.val ≤ b.val) (ha : d ≤ i + a.val) (hb : i + b.val ≤ 256 + d)
    (hs : ∀ (j : Usize) it it' (x : Ints), a.val ≤ j.val → j.val < b.val → nextOf it = ok (some j, it') →
      (x.val[i + j.val - d]!).val = (s.val[i + j.val - d]!).val →
      body (it, x) ⦃ r => ∃ (p : Usize) (v : I64), p.val = i + j.val - d ∧ v.val = F p.val ∧ r = .cont (it', x.set p v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => ∀ k < 256, (r.val[k]!).val =
      if i + a.val ≤ k + d ∧ k + d < i + b.val then F k else (s.val[k]!).val ⦄ := by
  refine index_loop body (fun j x => a.val ≤ j ∧ ∀ k < 256, (x.val[k]!).val =
    if i + a.val ≤ k + d ∧ k + d < i + j then F k else (s.val[k]!).val) _ a b s hab
    ⟨le_rfl, fun k _ => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rintro j it it' x hj e ⟨h0, hx⟩
    refine spec_mono (hs j it it' x h0 hj e (by rw [hx _ (by omega), if_neg (by omega)])) ?_
    rintro _ ⟨p, v, hp, hv, rfl⟩
    refine ⟨_, rfl, by omega, fun k hk => ?_⟩
    rw [set_get x p v k (by simp; omega)]
    by_cases c : k = p.val
    · rw [if_pos c, if_pos (by omega), hv, c]
    · rw [if_neg c, hx k hk]
      split_ifs <;> first | rfl | omega
  · rintro it it' x e ⟨-, hx⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, hx⟩

theorem times_small {c x : ℤ} {e : ℕ} (hc : |c| < 2 ^ 1) (hx : |x| < 2 ^ e) : |c * x| < 2 ^ e := by
  rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x]

theorem low_spec (x out : Ints) (j n : Usize) (c : I64) (hj : j.val < 256) (hn : n.val = 256 - j.val) (hc : |c.val| < 2 ^ 1)
    (hx : Small 40 (ip x)) (ho : ∀ k < 256, |(out.val[k]!).val| < 2 ^ 50) :
    ring.mul_sparse_loop0_loop0 ⟨0#usize, n⟩ x out j c ⦃ r => ∀ k < 256, (r.val[k]!).val =
      (out.val[k]!).val + if j.val ≤ k then c.val * (x.val[k - j.val]!).val else 0 ⦄ := by
  unfold ring.mul_sparse_loop0_loop0
  refine spec_mono (moved_loop _ (fun k => (out.val[k]!).val + c.val * (x.val[k - j.val]!).val) j.val 0 _ _ out (by simp) (by simp)
    (by omega) ?_ ?_) ?_
  · intro i it it' y _ hi e hy
    simp only [ring.mul_sparse_loop0_loop0.body, e, bind_tc_ok]
    have h1 := abs_lt.1 (times_small hc (hx.get i.val (by omega)))
    have h2 := abs_lt.1 (ho (j.val + i.val) (by omega))
    step with read_spec x i (by simp; omega) as ⟨u, eu⟩
    subst eu
    step as ⟨v, ev⟩
    step as ⟨p, ep⟩
    step with read_spec y p (by simp; omega) as ⟨w, ew⟩
    have : w.val = (out.val[j.val + i.val]!).val := by rw [ew, ep, add_comm]; exact hy
    step as ⟨z, ez⟩
    step as ⟨a, ea⟩
    refine ⟨p, z, by omega, ?_, by rw [ea]⟩
    rw [ez, ev, this, ep, add_comm i.val, Nat.add_sub_cancel_left]
  · intro it it' y e
    simp [ring.mul_sparse_loop0_loop0.body, e]
  · intro r h k hk
    rw [h k hk]
    simp only [show (0#usize).val = 0 from rfl]
    split_ifs <;> first | rfl | omega
theorem high_spec (x out : Ints) (j n : Usize) (c : I64) (hj : j.val < 256) (hn : n.val = 256 - j.val) (hc : |c.val| < 2 ^ 1)
    (hx : Small 40 (ip x)) (ho : ∀ k < 256, |(out.val[k]!).val| < 2 ^ 50) :
    ring.mul_sparse_loop0_loop1 ⟨n, ring.N⟩ x out j c ⦃ r => ∀ k < 256, (r.val[k]!).val =
      (out.val[k]!).val - if j.val ≤ k then 0 else c.val * (x.val[k + 256 - j.val]!).val ⦄ := by
  unfold ring.mul_sparse_loop0_loop1
  have hN := N_val
  refine spec_mono (moved_loop _ (fun k => (out.val[k]!).val - c.val * (x.val[k + 256 - j.val]!).val) j.val 256 _ _ out
    (by omega) (by omega) (by omega) ?_ ?_) ?_
  · intro i it it' y h0 hi e hy
    simp only [ring.mul_sparse_loop0_loop1.body, e, bind_tc_ok]
    have h1 := abs_lt.1 (times_small hc (hx.get i.val (by omega)))
    have h2 := abs_lt.1 (ho (j.val + i.val - 256) (by omega))
    step with read_spec x i (by simp; omega) as ⟨u, eu⟩
    subst eu
    step as ⟨v, ev⟩
    step as ⟨p, ep⟩
    step as ⟨p', ep', _⟩
    step with read_spec y p' (by simp; omega) as ⟨w, ew⟩
    have : w.val = (out.val[j.val + i.val - 256]!).val := by rw [ew, ep', ep, add_comm, hN]; exact hy
    step as ⟨z, ez⟩
    step as ⟨a, ea⟩
    refine ⟨p', z, by omega, ?_, by rw [ea]⟩
    rw [ez, ev, this, show p'.val = j.val + i.val - 256 by omega, show j.val + i.val - 256 + 256 - j.val = i.val by omega]
  · intro it it' y e
    simp [ring.mul_sparse_loop0_loop1.body, e]
  · intro r h k hk
    rw [h k hk]
    split_ifs <;> first | rfl | omega

/-- The product, with a bound that follows the size of x. -/
theorem mul_sparse_small (c x : Ints) (e : ℕ) (he : e ≤ 40) (hc : Small 1 (ip c)) (hx : Small e (ip x)) :
    ring.mul_sparse c x ⦃ r => ip r = intProduct (ip x) (ip c) ∧ Small (e + 9) (ip r) ⦄ := by
  unfold ring.mul_sparse ring.mul_sparse_loop0
  have hN := N_val
  have hp : (2 : ℤ) ^ e ≤ 2 ^ 40 := pow_le_pow_right₀ (by norm_num) he
  have hp0 : (0 : ℤ) < 2 ^ e := by positivity
  refine index_loop _ (fun t y => ∀ k < 256, (y.val[k]!).val = ∑ i ∈ Finset.range t, (ip c)[i]! * shifted (ip x) i k ∧
    |(y.val[k]!).val| ≤ (t : ℤ) * 2 ^ e) _ _ _ _ (by simp) (fun k hk => by rw [repeat_get _ _ _ (by simpa using hk)]; simp) ?_ ?_
  · intro j it it' y hj e' hy
    have hj : j.val < 256 := hN ▸ hj
    simp only [ring.mul_sparse_loop0.body, e', bind_tc_ok]
    step with read_spec c j (by simpa using hj) as ⟨cj, ec⟩
    have hcj : |cj.val| < 2 ^ 1 := ec ▸ hc.get _ hj
    have one (k : ℕ) (hk : k < 256) : |cj.val * shifted (ip x) j.val k| < 2 ^ e := by
      refine times_small hcj ?_
      rw [shifted_ip x _ _ hj hk]
      split_ifs
      · exact hx.get _ (by omega)
      · rw [abs_neg]; exact hx.get _ (by omega)
    have next (z : Ints) (h : ∀ k < 256, (z.val[k]!).val = (y.val[k]!).val + cj.val * shifted (ip x) j.val k) : ∀ k < 256,
        (z.val[k]!).val = ∑ i ∈ Finset.range (j.val + 1), (ip c)[i]! * shifted (ip x) i k ∧
        |(z.val[k]!).val| ≤ ((j.val + 1 : ℕ) : ℤ) * 2 ^ e := fun k hk => by
      rw [h k hk, Finset.sum_range_succ, ip_get! c _ hj, ← ec, ← (hy k hk).1]
      refine ⟨rfl, (abs_add_le _ _).trans ?_⟩
      have := (hy k hk).2
      have := one k hk
      push_cast; linarith
    have bound (k : ℕ) (hk : k < 256) : |(y.val[k]!).val| ≤ 2 ^ 48 := by
      have : (j.val : ℤ) ≤ 256 := by omega
      nlinarith [(hy k hk).2]
    split
    · rename_i h0
      exact (spec_ok _).2 ⟨y, rfl, next y fun k _ => by rw [h0]; simp⟩
    · step as ⟨n, en, _⟩
      step with low_spec x y j n cj hj (by omega) hcj (hx.mono he) (fun k hk => (bound k hk).trans_lt (by norm_num)) as ⟨y1, h1⟩
      step as ⟨n', en', _⟩
      have b1 (k : ℕ) (hk : k < 256) : |(y1.val[k]!).val| < 2 ^ 50 := by
        have := abs_le.1 (bound k hk)
        have := abs_lt.1 (times_small hcj ((hx.mono he).get (k - j.val) (by omega)))
        rw [h1 k hk, abs_lt]
        split_ifs <;> constructor <;> linarith
      step with high_spec x y1 j n' cj hj (by omega) hcj (hx.mono he) b1 as ⟨y2, h2⟩
      refine ⟨y2, rfl, next y2 fun k hk => ?_⟩
      rw [h2 k hk, h1 k hk, shifted_ip x _ _ hj hk]
      split_ifs <;> ring
  · intro it it' y e' hy
    simp only [ring.mul_sparse_loop0.body, e', bind_tc_ok]
    rw [hN] at hy
    refine ⟨y, rfl, ip_ext fun k hk => by rw [intProduct_get _ _ k hk, (hy k hk).1], small_iff.2 fun k hk => ?_⟩
    rw [ip_get y k hk, pow_add]
    have := (hy k hk).2
    push_cast at this; linarith
@[step] theorem mul_sparse_spec (c x : Ints) (hc : Small 1 (ip c)) (hx : Small 40 (ip x)) :
    ring.mul_sparse c x ⦃ r => ip r = intProduct (ip x) (ip c) ∧ Small 49 (ip r) ⦄ := mul_sparse_small c x 40 le_rfl hc hx

/-! ## The root returns -/
theorem wide_mul_returns (a b : U128) : fixed.wide_mul a b ⦃ _ => True ⦄ := by
  unfold fixed.wide_mul
  have low (x : U128) : (UScalar.cast .U128 (UScalar.cast .U64 x)).val ≤ 2 ^ 64 - 1 := by
    have := (UScalar.cast .U64 x).hBounds
    simp only [UScalarTy.numBits] at this
    rw [cast128]; omega
  have high (x y : U128) (h : y.val = x.val >>> 64) : y.val ≤ 2 ^ 64 - 1 := by
    have := x.hBounds
    simp only [UScalarTy.numBits] at this
    rw [h, Nat.shiftRight_eq_div_pow]; omega
  have prod {x y : ℕ} (hx : x ≤ 2 ^ 64 - 1) (hy : y ≤ 2 ^ 64 - 1) : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul hx hy
  simp only [lift, bind_tc_ok]
  step as ⟨a1, ea, _⟩
  step as ⟨b1, eb, _⟩
  have a0 := low a
  have b0 := low b
  have ha := high a a1 ea
  have hb := high b b1 eb
  have := prod a0 b0
  have := prod a0 hb
  have := prod ha b0
  have := prod ha hb
  step as ⟨p00, e00⟩
  step as ⟨p01, e01⟩
  step as ⟨p10, e10⟩
  step as ⟨p11, e11⟩
  step as ⟨i2, e2, _⟩
  have := high _ _ e2
  have := low p01
  have := low p10
  step as ⟨i5, e5⟩
  step as ⟨mid, em⟩
  step as ⟨i10, _⟩
  step as ⟨i11, e11', _⟩
  have := high _ _ e11'
  step as ⟨i12, e12⟩
  step as ⟨i13, e13, _⟩
  have := high _ _ e13
  step as ⟨i14, e14⟩
  step as ⟨i15, e15, _⟩
  have : i15.val ≤ 2 := by rw [e15, Nat.shiftRight_eq_div_pow]; omega
  have : p11.val + i11.val + i13.val + 2 < 2 ^ 128 := by
    rw [Nat.shiftRight_eq_div_pow] at e11' e13
    omega
  step as ⟨hi, _⟩
theorem mask_returns (b : Bool) : fixed.mask b ⦃ _ => True ⦄ := by
  unfold fixed.mask
  step*
theorem isqrt_returns (x : U128) : fixed.isqrt x ⦃ _ => True ⦄ := by
  unfold fixed.isqrt fixed.isqrt_wide fixed.isqrt_wide_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  refine loop.spec_decr_nat (fun s => s.1.iter.end.val.toNat)
    (fun s => s.1.iter.start.val = 0 ∧ 0 ≤ s.1.iter.end.val ∧ s.1.iter.end.val ≤ 128) _ _ _ ?_ (by simp)
  rintro ⟨⟨a, b⟩, r⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [fixed.isqrt_wide_loop.body, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep,
    core.iter.range.IScalarStep.backward_checked, core.cmp.impls.PartialOrdI32.lt, bind_tc_ok]
  generalize core.num.U128.overflowing_sub = sub
  revert sub
  refine id fun sub => ?_
  by_cases h : a.val < b.val
  · have one : ((1#usize).val : ℤ) ≤ b.val := by simp; omega
    simp only [h, decide_true, if_true, dif_pos one, bind_tc_ok, lift]
    generalize hi : IScalar.ofIntCore (ty := .I32) (b.val - ((1#usize).val : ℤ)) _ = i
    have hi' : i.val = b.val - 1 := by rw [← hi]; simp
    step as ⟨s, _⟩
    step with wide_mul_returns as ⟨th, tl⟩
    generalize sub x tl = p1
    generalize sub 0#u128 th = p2
    obtain ⟨_, low⟩ := p1
    obtain ⟨left, _⟩ := p2
    simp only [uncurry_apply_pair]
    generalize sub left _ = p3
    obtain ⟨_, _⟩ := p3
    simp only [uncurry_apply_pair]
    step as ⟨s', _⟩
    step with mask_returns as ⟨m⟩
    omega
  · simp [h]

theorem sq_eq (x : ℤ) : x ^ 2 = x * x := sq x
@[step] theorem pad_spec (kappa c : Ints) (b : I64) (hc : Small 1 (ip c)) (hk : Small 31 (ip kappa)) (hb : |b.val| < 2 ^ 31) :
    score.pad kappa c b ⦃ r => let kc := intProduct (ip kappa) (ip c)
      (r.isSome ↔ (kc.toList.map (· ^ 2)).sum ≤ b.val ^ 2) ∧ ∀ x ∈ r, ip x.1 = kc ⦄ := by
  unfold score.pad
  step with mul_sparse_small c kappa 31 (by norm_num) hc hk as ⟨kc, e1, e2⟩
  have hN := N_val
  have sum : score.pad_loop ⟨0#usize, ring.N⟩ kc (Array.repeat 256#usize 0#i64) 0#i128 ⦃ o n => o = kc ∧
      n.val = ((ip kc).toList.map (· ^ 2)).sum ∧ 0 ≤ n.val ∧ n.val ≤ 2 ^ 88 ⦄ := by
    unfold score.pad_loop
    refine index_loop _ (fun t s => (∀ j < t, s.1.val[j]! = kc.val[j]!) ∧
      s.2.val = ∑ j ∈ Finset.range t, (kc.val[j]!).val ^ 2 ∧ 0 ≤ s.2.val ∧ s.2.val ≤ (t : ℤ) * 2 ^ 80) _ _ _ _ (by simp)
      ⟨nofun, rfl, le_rfl, le_of_eq (zero_mul _).symm⟩ ?_ ?_
    · rintro i it it' ⟨o, n⟩ hi e ⟨h1, h2, h3, h4⟩
      have hi : i.val < 256 := hN ▸ hi
      dsimp only at h1 h2 h3 h4
      simp only [score.pad_loop.body, e, bind_tc_ok, lift]
      have small := abs_lt.1 (e2.get _ hi)
      step with read_spec kc i (by simpa using hi) as ⟨u, eu⟩
      step as ⟨o', eo⟩
      step with read_spec kc i (by simpa using hi) as ⟨v, ev⟩
      step with read_spec kc i (by simpa using hi) as ⟨w, ew⟩
      rw [← eu] at ev ew small
      rw [ev, ew]
      have cast : (IScalar.cast .I128 u).val = u.val := by scalar_tac
      have sq : u.val * u.val ≤ 2 ^ 80 := by norm_num at small; nlinarith
      have sq0 : 0 ≤ u.val * u.val := mul_self_nonneg _
      have hi' : (i.val : ℤ) ≤ 256 := by omega
      have : n.val ≤ 2 ^ 88 := by nlinarith
      step as ⟨p, ep⟩
      rw [cast] at ep
      step as ⟨n', en⟩
      refine ⟨_, rfl, fun j hj => ?_, ?_, by dsimp only; omega, by dsimp only; push_cast; linarith⟩
      · rw [eo, set_get o i u j (by simpa using hi)]
        split_ifs with c
        · rw [c, eu]
        · exact h1 j (by omega)
      · rw [Finset.sum_range_succ, ← h2, ← eu, en, ep, sq_eq]
    · rintro it it' ⟨o, n⟩ e ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      simp only [score.pad_loop.body, e, bind_tc_ok]
      rw [hN] at h1 h2 h4
      refine ⟨_, rfl, (Array.eq_iff _ _).2 (List.ext_getElem (by simp) fun j j1 j2 => ?_), ?_, h3, by push_cast at h4; linarith⟩
      · have := h1 j (by simpa using j1)
        rwa [getElem!_pos o.val j j1, getElem!_pos kc.val j j2] at this
      · rw [h2, Finset.sum_range, ← List.sum_ofFn]
        refine congrArg List.sum (List.ext_getElem (by rw [List.length_ofFn, List.length_map, Vector.length_toList]) fun j j1 j2 => ?_)
        rw [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList, ip_get]
  step with sum as ⟨o, n, eo, en, n0, n1⟩
  simp only [lift, bind_tc_ok]
  have cast : (IScalar.cast .I128 b).val = b.val := by scalar_tac
  have small := abs_lt.1 hb
  have sq : b.val * b.val ≤ 2 ^ 62 := by nlinarith
  have sq0 : 0 ≤ b.val * b.val := mul_self_nonneg _
  step as ⟨p, ep⟩
  rw [cast] at ep
  step as ⟨room, er⟩
  simp only [ct.open, bind_tc_ok]
  rw [← e1, ← en, sq_eq]
  split
  · rename_i h
    simp only [spec_ok]
    have : room.val < 0 := by simpa using h
    exact ⟨⟨nofun, fun _ => by omega⟩, nofun⟩
  · rename_i h
    step with isqrt_returns as ⟨s⟩
    have : 0 ≤ room.val := by simpa using h
    exact ⟨⟨fun _ => by omega, fun _ => rfl⟩, by rintro _ ⟨⟩; rw [eo]⟩

end Refine.Glaze
