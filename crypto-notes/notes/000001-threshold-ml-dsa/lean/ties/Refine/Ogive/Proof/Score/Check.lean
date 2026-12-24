import Refine.AllLive.Proof.Piece
import Refine.Ogive.Proof.Sets.Parts
/-! # The key check of three signers -/
noncomputable section
namespace Refine.Ogive.Score
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Refine.Mldsa (SignedPoly read_spec set_get wrap_add)
open AllLive.Tie (coeffs corr corrs corr_eq corrs_eq wrap_mul wrap_mul64 wrap_add64 wrap_mul128 wrap_sub128 neg_spec or_nonneg)
open Rime.Tie (In vz)
variable [X : ogive.Ext]

/-- The coefficients of an array have size 512 at most. -/
def Short {N : Usize} (x : Array I32 N) : Prop := ∀ j < N.val, |(x.val[j]!).val| ≤ 512
theorem lagged_spec (x : SignedPoly) (turned : Array I32 512#usize) (a : Usize) (ha : a.val ≤ 256) (h1 : Short x) (h2 : Short turned) :
    keycheck.lagged x turned a ⦃ s => |s.val| ≤ 2 ^ 26 ∧ s.val = ∑ j ∈ Finset.range 256, (x.val[j]!).val * (turned.val[a.val + j]!).val ⦄ := by
  unfold keycheck.lagged keycheck.lagged_loop
  refine spec_bind (index_loop _ (fun k (s : I32) => |s.val| ≤ 2 ^ 18 * k ∧
    s.val = ∑ j ∈ Finset.range k, (x.val[j]!).val * (turned.val[a.val + j]!).val)
    (fun s : I32 => |s.val| ≤ 2 ^ 26 ∧ s.val = ∑ j ∈ Finset.range 256, (x.val[j]!).val * (turned.val[a.val + j]!).val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun s hs => (spec_ok _).2 (by simpa using hs)
  · rintro j it it' s hj e ⟨s1, s2⟩
    have hj' : j.val < 256 := by simpa using hj
    unfold keycheck.lagged_loop.body
    simp only [e, bind_tc_ok, lift]
    step with read_spec as ⟨u, hu⟩
    step as ⟨i, hi⟩
    step with read_spec as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    have b1 : |u.val| ≤ 512 := hu ▸ h1 _ hj'
    have b2 : |w.val| ≤ 512 := hw ▸ h2 _ (by simp; omega)
    have b3 : |u.val * w.val| ≤ 512 * 512 := by rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) (by norm_num)
    have e1 := wrap_mul u w (by omega)
    rw [abs_le] at s1 b3
    rw [wrap_add _ _ (by omega) (by omega), e1, Finset.sum_range_succ, ← s2, ← hu, ← hi, ← hw, abs_le]
    exact ⟨by push_cast; omega, rfl⟩
  · rintro it it' s e hs
    simp only [keycheck.lagged_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hs⟩
theorem add_correlation_spec (w : I64) (x : SignedPoly) (a : Array I64 128#usize) (hw : |w.val| ≤ 32) (hx : Short x)
    (ha : ∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 40) : keycheck.add_correlation w x a ⦃ r => ∀ d : Fin 256, d.val < 128 →
      |corr (coeffs x) d| ≤ 2 ^ 26 ∧ (r.val[d.val]!).val = (a.val[d.val]!).val + w.val * corr (coeffs x) d ⦄ := by
  unfold keycheck.add_correlation keycheck.add_correlation_loop0 keycheck.add_correlation_loop1
  simp only [wiped_new, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (t : Array I32 512#usize) => ∀ j < k,
      (t.val[j]!).val = -(x.val[j]!).val ∧ (t.val[256 + j]!).val = (x.val[j]!).val)
    (fun t : Array I32 512#usize => ∀ j < 256, (t.val[j]!).val = -(x.val[j]!).val ∧ (t.val[256 + j]!).val = (x.val[j]!).val)
    _ _ _ (by simp) (fun j hj => absurd hj (Nat.not_lt_zero j)) ?_ ?_) fun t ht => ?_
  · rintro j it it' t hj e ht
    have hj' : j.val < 256 := by simpa using hj
    unfold keycheck.add_correlation_loop0.body
    simp only [e, bind_tc_ok]
    step with read_spec as ⟨u, hu⟩
    step with neg_spec as ⟨n, hn⟩
    step as ⟨a1, h1⟩
    step with read_spec as ⟨u', hu'⟩
    step as ⟨i, hi⟩
    step as ⟨a2, h2⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    have := abs_le.1 (hx _ hj')
    rw [h2, h1, set_get _ _ _ _ (by simp; omega), set_get _ _ _ _ (by simp; omega), set_get _ _ _ _ (by simp; omega),
      set_get _ _ _ _ (by simp; omega), if_neg (by omega), if_neg (show ¬ 256 + k = j.val by omega)]
    by_cases c : k = j.val
    · rw [if_pos c, if_pos (by omega), c, hn (by rw [hu]; omega), hu, hu']; exact ⟨rfl, rfl⟩
    · rw [if_neg c, if_neg (by omega)]; exact ht k (by omega)
  · rintro it it' t e ht
    simp only [keycheck.add_correlation_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, ht⟩
  have short : Short t := fun j hj => by
    by_cases c : j < 256
    · rw [(ht j c).1, abs_neg]; exact hx j c
    · have := (ht (j - 256) (by simp at hj; omega)).2
      rw [show 256 + (j - 256) = j by omega] at this
      rw [this]; exact hx _ (by simp at hj ⊢; omega)
  refine index_loop _ (fun k (s : Array I64 128#usize × Array I32 512#usize) => s.2 = t ∧ (∀ d, k ≤ d → s.1.val[d]! = a.val[d]!) ∧
    ∀ d : Fin 256, d.val < k → |corr (coeffs x) d| ≤ 2 ^ 26 ∧ (s.1.val[d.val]!).val = (a.val[d.val]!).val + w.val * corr (coeffs x) d)
    _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro d it it' ⟨s, _⟩ hd e ⟨rfl, h1, h2⟩
    have hd' : d.val < 128 := by simpa using hd
    dsimp only at h1 h2
    unfold keycheck.add_correlation_loop1.body
    simp only [e, bind_tc_ok, lift]
    step with read_spec as ⟨u, hu⟩
    step as ⟨i, hi⟩
    refine spec_bind (lagged_spec x _ i (by omega) hx short) fun l ⟨l1, l2⟩ => ?_
    step as ⟨a1, ha1⟩
    refine ⟨_, rfl, rfl, fun k hk => ?_, fun k hk => ?_⟩
    all_goals dsimp only
    · rw [ha1, set_get _ _ _ _ hd, if_neg (by omega), h1 k (by omega)]
    · rw [ha1, set_get _ _ _ _ hd]
      split_ifs with c
      · rw [hi, ← c, corr_eq (coeffs x) (fun j => (x.val[j]!).val) _ (fun _ => rfl) ht k] at l2
        have b3 : |w.val * l.val| ≤ 32 * 2 ^ 26 := by rw [abs_mul]; exact mul_le_mul hw l1 (abs_nonneg _) (by norm_num)
        have e1 := wrap_mul64 w l (by omega)
        have := ha _ hd'
        rw [h1 _ le_rfl] at hu
        rw [← hu] at this
        rw [wrap_add64 _ _ (by rw [e1, abs_lt]; rw [abs_le] at this b3; omega), e1, ← l2, c, hu]
        exact ⟨l1, rfl⟩
      · exact h2 k (by omega)
  · rintro it it' ⟨s, _⟩ e ⟨-, -, h2⟩
    simp only [keycheck.add_correlation_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, h2⟩
/-- A loop that adds w times x x* to a, for each polynomial x of v. -/
theorem correlate_loop (body : Span × Array I64 128#usize → Result (ControlFlow (Span × Array I64 128#usize) (Array I64 128#usize)))
    (w : I64) (hw : |w.val| ≤ 32) (v : Slice SignedPoly) (n : Usize) (hn : v.val.length = n.val) (h6 : n.val ≤ 6) (hv : In (-512) 513 v.val)
    (a : Array I64 128#usize) (ha : ∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 30)
    (hs : ∀ (l : Usize) it it' s, nextOf it = ok (some l, it') → body (it, s) = do
      let x ← Slice.index_usize v l
      let s' ← keycheck.add_correlation w x s
      ok (cont (it', s')))
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, n⟩, a) ⦃ s => ∀ d : Fin 256, d.val < 128 →
      |corrs v.val n.val d| ≤ 2 ^ 26 * n.val ∧ (s.val[d.val]!).val = (a.val[d.val]!).val + w.val * corrs v.val n.val d ⦄ := by
  refine index_loop _ (fun k (s : Array I64 128#usize) => ∀ d : Fin 256, d.val < 128 →
      |corrs v.val k d| ≤ 2 ^ 26 * k ∧ (s.val[d.val]!).val = (a.val[d.val]!).val + w.val * corrs v.val k d)
    _ _ _ _ (by simp) (by simp [corrs]) ?_ ?_
  · intro l it it' s hl e h
    rw [hs l it it' s e]
    refine spec_bind (Rime.Tie.slice_index v l (by omega)) fun x hx => ?_
    have sx : Short x := fun j hj => by
      have := hv x (by rw [hx, getElem!_pos v.val _ (by omega)]; exact List.getElem_mem _) j hj
      rw [abs_le]; unfold Rime.Tie.co1 at this; omega
    refine spec_bind (add_correlation_spec w x s hw sx fun e he => ?_) fun s' hs' => (spec_ok _).2 ⟨_, rfl, fun d hd => ?_⟩
    · obtain ⟨b1, b2⟩ := h ⟨e, by omega⟩ he
      have := ha e he
      have : |w.val * corrs v.val l.val ⟨e, by omega⟩| ≤ 32 * (2 ^ 26 * 6) := by
        rw [abs_mul]; exact mul_le_mul hw (b1.trans (by omega)) (abs_nonneg _) (by norm_num)
      rw [b2]; exact (abs_add_le _ _).trans (by dsimp only; omega)
    · obtain ⟨c1, c2⟩ := hs' d hd
      obtain ⟨b1, b2⟩ := h d hd
      rw [corrs, Finset.sum_range_succ, ← corrs, ← hx, c2, b2]
      exact ⟨(abs_add_le _ _).trans (by push_cast; omega), by ring⟩
  · intro it it' s e h
    rw [hd it it' s e]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
omit X in
theorem wrap_add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  simp only [core.num.I128.wrapping_add, IScalar.wrapping_add_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem squares_spec (a : Array I64 128#usize) (ha : ∀ d < 128, |(a.val[d]!).val| ≤ 2 ^ 40) :
    keycheck.passes_loop2 ⟨1#usize, 128#usize⟩ a 0#i128 ⦃ b off => b = a ∧ off.val = ∑ d ∈ Finset.Ico 1 128, (a.val[d]!).val ^ 2 ⦄ := by
  unfold keycheck.passes_loop2
  refine index_loop _ (fun k (s : Array I64 128#usize × I128) => 1 ≤ k ∧ s.1 = a ∧
    s.2.val = ∑ d ∈ Finset.Ico 1 k, (a.val[d]!).val ^ 2 ∧ |s.2.val| ≤ 2 ^ 80 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro d it it' ⟨_, off⟩ hd e ⟨h0, rfl, h1, h2⟩
    have hd' : d.val < 128 := by simpa using hd
    dsimp only at h1 h2
    unfold keycheck.passes_loop2.body
    simp only [e, bind_tc_ok, lift]
    step with read_spec as ⟨u, hu⟩
    step with read_spec as ⟨u', hu'⟩
    refine ⟨_, rfl, by omega, rfl, ?_⟩
    have b := ha _ hd'
    rw [← hu] at b hu'
    have c : (core.convert.num.FromI128I64.from u).val = u.val := by simp
    have b3 : |u.val * u.val| ≤ 2 ^ 40 * 2 ^ 40 := by rw [abs_mul]; exact mul_le_mul b b (abs_nonneg _) (by norm_num)
    have e1 := wrap_mul128 _ _ (show |(core.convert.num.FromI128I64.from u).val * (core.convert.num.FromI128I64.from u).val| < _ by
      rw [c]; omega)
    rw [c] at e1
    dsimp only
    rw [hu', wrap_add128 _ _ (by rw [e1]; exact (abs_add_le _ _).trans_lt (by omega)), e1, Finset.sum_Ico_succ_top h0, ← h1, ← hu]
    exact ⟨by ring, (abs_add_le _ _).trans (by push_cast; omega)⟩
  · rintro it it' ⟨_, off⟩ e ⟨-, rfl, h, -⟩
    simp only [keycheck.passes_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
omit X in
/-- No coefficient of x x* is larger than the first. -/
theorem corr_first (x : Fin 256 → ℤ) (d : Fin 256) : |corr x d| ≤ corr x 0 := by
  have sq (e : Fin 256) : Rime.conj x e ^ 2 = x (-e) ^ 2 := by
    unfold Rime.conj; split
    · next c => rw [c, neg_zero]
    · ring
  have z : corr x 0 = ∑ e, x e ^ 2 := by
    rw [corr, Rime.times, ← Equiv.sum_comp (Equiv.neg _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Equiv.neg_apply, zero_sub, neg_neg, Rime.conj, Fin.le_zero_iff, neg_eq_zero]
    split
    · next c => rw [c]; ring
    · ring
  have two : 2 * |corr x d| ≤ ∑ e, (x (d - e) ^ 2 + x (-e) ^ 2) := by
    rw [corr, Rime.times]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← sq, abs_mul, show |if e ≤ d then x (d - e) else -x (d - e)| = |x (d - e)| by split <;> simp, ← sq_abs (x _), ← sq_abs (Rime.conj _ _)]
    nlinarith [sq_nonneg (|x (d - e)| - |Rime.conj x e|)]
  rw [Finset.sum_add_distrib, show ∑ e, x (d - e) ^ 2 = ∑ e, x e ^ 2 from (Equiv.subLeft d).sum_comp fun e => x e ^ 2,
    show ∑ e, x (-e) ^ 2 = ∑ e, x e ^ 2 from Equiv.sum_comp (Equiv.neg _) fun e => x e ^ 2] at two
  omega
omit X in
theorem corrs_le (v : List SignedPoly) (n : ℕ) (d : Fin 256) : |corrs v n d| ≤ corrs v n 0 :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => corr_first _ _)
omit X in
theorem passes_iff (ρ : Row) (p : Pair) (a : ℕ → ℤ) (ha : ∀ d : Fin 256, d.val < 128 → a d = selfProduct p.1 d + 32 * selfProduct p.2 d) :
    ρ.Passes p ↔ 0 ≤ 288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1399489) - 4900000000 * a 0 ∧
      4 * 1250 * 10 ^ 16 * ∑ d ∈ Finset.Ico 1 128, a d ^ 2 ≤ (288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1399489) - 4900000000 * a 0) ^ 2 := by
  have e (f : Fin 256 → ℤ) (hf : ∀ d : Fin 256, d.val < 128 → a d = f d) :
      ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, f d ^ 2 = ∑ d ∈ Finset.Ico 1 128, a d ^ 2 := by
    rw [Finset.sum_congr rfl fun d hd => by rw [← hf d (by have := (Finset.mem_filter.1 hd).2; omega)], Finset.sum_filter,
      Fin.sum_univ_eq_sum_range (fun d => if 1 ≤ d ∧ d ≤ 127 then a d ^ 2 else 0), ← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun d => by simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega) fun _ _ => rfl
  unfold Row.Passes
  dsimp only
  rw [e _ ha, ← ha 0 (by simp), show (1183 ^ 2 : ℤ) = 1399489 by norm_num, show (49 * 10 ^ 8 : ℤ) = 4900000000 by norm_num]
  rfl
theorem passes_full {x : params.Row} {ρ : Row} (hr : IsRow x ρ) (h3 : ρ.n ≠ 0) {v : rime.arith.Pair} {S : Pair} (hv : IsVec 512 v S) :
    keycheck.passes x v ⦃ b => b = true ↔ ρ.Passes S ⦄ := by
  obtain ⟨⟨l1, l2⟩, rfl, i1, i2⟩ := hv
  have z (d : ℕ) (hd : d < 128) : ((Array.repeat 128#usize 0#i64).val[d]!).val = 0 := by
    rw [Refine.Mldsa.repeat_get _ _ _ (by simpa using hd)]; rfl
  unfold keycheck.passes keycheck.passes_loop0 keycheck.passes_loop1
  simp only [wiped_new, one_eq, two_eq, bind_tc_ok]
  refine spec_bind (correlate_loop _ 1#i64 (by simp) v.one.deref _ (by simp) (by simp [l1]) (by rwa [deref_val]) _
    (fun d hd => by rw [z d hd]; simp) (fun l it it' s e => by simp only [keycheck.passes_loop0.body, e, one_eq, bind_tc_ok]; rfl)
    fun it it' s e => by simp only [keycheck.passes_loop0.body, e, bind_tc_ok]; rfl) fun a2 s2 => ?_
  rw [show v.one.deref.len.val = 5 by simp [l1], deref_val] at s2
  refine spec_bind (correlate_loop _ 32#i64 (by simp) v.two.deref _ (by simp) (by simp [l2]) (by rwa [deref_val]) a2
    (fun d hd => by obtain ⟨t1, t2⟩ := s2 ⟨d, by omega⟩ hd; rw [t2, z d hd]; simp at t1 ⊢; omega)
    (fun l it it' s e => by simp only [keycheck.passes_loop1.body, e, two_eq, bind_tc_ok]; rfl)
    fun it it' s e => by simp only [keycheck.passes_loop1.body, e, bind_tc_ok]; rfl) fun a4 s3 => ?_
  rw [show v.two.deref.len.val = 6 by simp [l2], deref_val] at s3
  have s4 (d : Fin 256) (hd : d.val < 128) : (a4.val[d.val]!).val = corrs v.one.val 5 d + 32 * corrs v.two.val 6 d ∧
      |(a4.val[d.val]!).val| ≤ 2 ^ 34 := by
    obtain ⟨t1, t2⟩ := s2 d hd
    obtain ⟨t3, t4⟩ := s3 d hd
    rw [z _ hd] at t2
    have u1 : |corrs v.one.val 5 d| ≤ 2 ^ 26 * 5 := t1
    have u2 : (a2.val[d.val]!).val = 0 + 1 * corrs v.one.val 5 d := t2
    have u3 : |corrs v.two.val 6 d| ≤ 2 ^ 26 * 6 := t3
    have u4 : (a4.val[d.val]!).val = (a2.val[d.val]!).val + 32 * corrs v.two.val 6 d := t4
    rw [abs_le] at u1 u3 ⊢
    omega
  have top (d : ℕ) (hd : d < 128) : |(a4.val[d]!).val| ≤ (a4.val[0]!).val := by
    have := abs_le.1 (corrs_le v.one.val 5 ⟨d, by omega⟩)
    have := abs_le.1 (corrs_le v.two.val 6 ⟨d, by omega⟩)
    have e1 : (a4.val[d]!).val = _ := (s4 ⟨d, by omega⟩ hd).1
    have e0 : (a4.val[0]!).val = _ := (s4 0 (by simp)).1
    rw [abs_le]; omega
  refine spec_bind (squares_spec a4 fun d hd => (s4 ⟨d, by omega⟩ hd).2.trans (by norm_num)) ?_
  rintro ⟨a5, off⟩ ⟨e5, o1⟩
  obtain rfl : a4 = a5 := e5.symm
  rw [passes_iff ρ _ (fun d => (a4.val[d]!).val) fun d hd => by rw [(s4 d hd).1, corrs_eq, corrs_eq]; rfl, ← o1]
  obtain ⟨-, -, -, -, n1, n2, -, v2, -⟩ := hr.tame.three h3
  have v1 := hr.tame.V.1
  have ev := hr.fields.2.2.2.2.1
  have eb := hr.fields.2.2.2.2.2.2.2.2.2.2.1
  have big : 2 ^ 60 ≤ U64.max := by scalar_tac
  show (do
    let i2 ← 288#u64 * x.bnd
    _ : Result Bool) ⦃ _ ⦄
  step as ⟨i, hi⟩
  have b1 : i.val * x.bnd.val ≤ 288000 * 1000 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨j, hj⟩
  refine spec_bind (Pₘ := fun r : U64 => r.val = 1399489) (by unfold keycheck.RESERVE; step as ⟨r, hr⟩; omega) fun r er => ?_
  step as ⟨k, hk⟩
  have b2 : j.val * k.val ≤ 288000 * 1000 * 2 ^ 27 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_bind (U64.mul_spec (b2.trans (le_trans (by norm_num) big))) fun m hm => spec_bind (i128_from_u64_spec m) fun most hmost => ?_
  have k3 : most.val = 288 * (ρ.bnd : ℤ) ^ 2 * (ρ.V - 1399489) := by
    rw [hmost, hm, hj, hi, hk, eb, ev, er]; push_cast [Nat.cast_sub (show 1399489 ≤ ρ.V by omega)]; ring
  have t3 : 0 ≤ most.val ∧ most.val < 2 ^ 56 := by rw [hmost, hm]; omega
  step with read_spec as ⟨a0, h0⟩
  have h0 : a0 = a4.val[0]! := h0
  rw [← h0] at top
  have t5 := abs_le.1 (s4 0 (by simp)).2
  rw [show ((0 : Fin 256) : ℕ) = 0 from rfl, ← h0] at t5
  simp only [lift, bind_tc_ok, show keycheck.FILTER = 1250#i128 by unfold keycheck.FILTER; rfl]
  step as ⟨c1, e1⟩
  step as ⟨c2, e2⟩
  have e2 : c2.val = 4 * 1250 * 10 ^ 16 := by rw [e2, e1]; norm_num
  step as ⟨w, hw⟩
  have c : (core.convert.num.FromI128I64.from a0).val = a0.val := by simp
  generalize core.convert.num.FromI128I64.from a0 = a0' at c hw
  have k6 := wrap_mul128 a0' 4900000000#i128 (by rw [c, abs_lt]; simp; omega)
  rw [c] at k6
  have k6 : (core.num.I128.wrapping_mul a0' 4900000000#i128).val = 4900000000 * a0.val := by rw [k6]; simp [mul_comm]
  have k7 := wrap_sub128 most _ (by rw [k6, abs_lt]; omega)
  rw [k6] at k7
  generalize core.num.I128.wrapping_sub most _ = room at k7 hw
  rw [← h0, ← k3, ← k7, decide_eq_true_iff, IScalar.eq_equiv, hw, shr_sign _ (by rfl)]
  have all := or_nonneg room (core.num.I128.wrapping_sub (core.num.I128.wrapping_mul room room) (core.num.I128.wrapping_mul off c2))
  by_cases p : 0 ≤ room.val
  swap
  · rw [if_pos (by omega)]; exact ⟨fun k => by simp at k, fun k => absurd k.1 p⟩
  have o2 : 0 ≤ off.val ∧ off.val ≤ 2 ^ 55 := by
    rw [o1]
    refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, (Finset.sum_le_card_nsmul _ _ (2 ^ 48) fun d hd => ?_).trans (by simp)⟩
    have := top d (Finset.mem_Ico.1 hd).2
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (this.trans (show a0.val ≤ 2 ^ 24 by omega)) 2).trans (by norm_num)
  have t7 : |room.val| ≤ 2 ^ 56 := by have := (abs_nonneg _).trans (top 0 (by norm_num)); rw [abs_le]; omega
  have t15 : |room.val * room.val| ≤ 2 ^ 56 * 2 ^ 56 := by rw [abs_mul]; exact mul_le_mul t7 t7 (abs_nonneg _) (by norm_num)
  have k15 := wrap_mul128 room room (by omega)
  have ks := wrap_mul128 off c2 (by rw [e2, abs_lt]; omega)
  rw [abs_le] at t15
  rw [wrap_sub128 _ _ (by rw [k15, ks, e2, abs_lt]; omega), k15, ks, e2] at all
  rw [sq room.val]
  split_ifs with q
  · exact ⟨fun k => by simp at k, fun k => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
end Refine.Ogive.Score
