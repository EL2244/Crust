import Refine.RimeEarned.Proof.Cholesky.Math
/-! # One row of the factor -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Chol
theorem slice_at {T : Type} [Inhabited T] (l : List T) (a b k : ℕ) (h : k < b - a) : (List.slice a b l)[k]! = l[a + k]! := by
  simp [List.slice, List.getElem!_eq_getElem?_getD, h]
theorem wide_i32 (x : I32) : lift (core.convert.num.FromI64I32.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
attribute [local step] wide_i32
theorem inner_spec (a b : Slice I32) (k : ℕ) (f h : ℕ → ℤ) (ha : a.length = k) (hb : b.length = k)
    (hf : ∀ l < k, (a.val[l]!).val = f l) (hh : ∀ l < k, (b.val[l]!).val = h l)
    (sf : ∑ l ∈ range k, f l ^ 2 ≤ 2 ^ 60) (sh : ∑ l ∈ range k, h l ^ 2 ≤ 2 ^ 60) :
    cholesky.inner a b ⦃ r => r.val = ∑ l ∈ range k, f l * h l ⦄ := by
  unfold cholesky.inner cholesky.inner_loop
  have e : a.len.val = k := by simpa using ha
  refine index_loop _ (fun j s => s.val = ∑ l ∈ range j, f l * h l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi en hs
    rw [e] at hi
    simp only [cholesky.inner_loop.body, en, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨u', hu'⟩
    step as ⟨v, hv⟩
    step as ⟨v', hv'⟩
    have eu : u'.val = f i := by rw [hu', ← hf _ hi, hu]; simp_lists
    have ev : v'.val = h i := by rw [hv', ← hh _ hi, hv]; simp_lists
    have m : |u'.val * v'.val| < 2 ^ 63 := by
      have : |u'.val| ≤ 2 ^ 31 := by rw [hu']; rw [abs_le]; scalar_tac
      have : |v'.val| ≤ 2 ^ 31 := by rw [hv']; rw [abs_le]; scalar_tac
      rw [abs_mul]; nlinarith [abs_nonneg u'.val, abs_nonneg v'.val]
    have t := inner_le k f h sf sh (j := i.val + 1) hi
    rw [sum_range_succ] at t
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [wadd64, wmul64 _ _ m, hs, eu, ev, sum_range_succ]
    rw [wmul64 _ _ m, hs, eu, ev]; omega
  · intro it it' s en hs
    simp only [cholesky.inner_loop.body, en, bind_tc_ok]
    exact ⟨_, rfl, e ▸ hs⟩
theorem sq_le {v : ℤ} (d : |v| ≤ 2 ^ 30) : v * v ≤ 2 ^ 60 := by rw [← abs_mul_abs_self]; nlinarith [abs_nonneg v]
theorem shl64 (k : ℕ) (h : k < 64) : 1 <<< k % U64.size = 2 ^ k := by
  rw [Nat.one_shiftLeft, U64.size, U64.numBits]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)
theorem branch_spec (row : Slice I32) (norm v : I64) (j : Usize) (i11 i12 : U64) (hj : j.val < row.length) (h11 : i11.val = v.val.natAbs)
    (h12 : i12.val = 2 ^ 30) (hn : 0 ≤ norm.val ∧ norm.val ≤ 2 ^ 60) :
    (if i11 <= i12 then do
        let i13 ← lift (IScalar.cast .I32 v)
        let s2 ← Slice.update row j i13
        let i14 ← v * v
        let norm2 ← norm + i14
        let i15 ← 1#i64 <<< 60#i32
        ok (s2, norm2, decide (norm2 <= i15))
      else ok (row, norm, false) : Result (Slice I32 × I64 × Bool)) ⦃ r => r.1.length = row.length ∧
      if |v.val| ≤ 2 ^ 30 ∧ norm.val + v.val ^ 2 ≤ 2 ^ 60 then r.2.2 = true ∧ r.2.1.val = norm.val + v.val ^ 2 ∧
        (r.1.val[j.val]!).val = v.val ∧ ∀ l < j.val, r.1.val[l]! = row.val[l]! else r.2.2 = false ⦄ := by
  split
  · next d =>
    have d : |v.val| ≤ 2 ^ 30 := by rw [Int.abs_eq_natAbs]; scalar_tac
    have d2 := sq_le d
    have d3 := mul_self_nonneg v.val
    have d' := abs_le.1 d
    refine spec_bind (IScalar.cast_inBounds_spec .I32 v (by scalar_tac)) fun i13 h13 => ?_
    step as ⟨s2, hs2⟩
    step as ⟨i14, h14⟩
    step as ⟨norm2, hn2⟩
    step as ⟨i15, h15⟩
    have e15 : i15.val = 2 ^ 60 := by rw [h15]; simp [I64.size, I64.numBits]; decide
    have en : norm2.val = norm.val + v.val ^ 2 := by rw [hn2, h14, sq]
    refine ⟨by rw [hs2]; simp, ?_⟩
    split
    · next c => exact ⟨by simp only [decide_eq_true_eq]; scalar_tac, en, by rw [hs2, ← h13]; simp_lists, fun l hl => by rw [hs2]; simp_lists⟩
    · next c => simp only [decide_eq_false_iff_not]; scalar_tac
  · next d =>
    have d : ¬ |v.val| ≤ 2 ^ 30 := by rw [Int.abs_eq_natAbs]; scalar_tac
    rw [spec_ok, if_neg (fun h => d h.1)]; exact ⟨rfl, rfl⟩
/-- The state of the loop over a row after j entries. -/
def RowAt (A : ℕ → ℕ → ℤ) (L : List (List ℤ)) (row : Slice I32) (norm : I64) (fine : Bool) (j : ℕ) : Prop :=
  if fine then ∃ x, rowTo A L j = some x ∧ norm.val = squares x ∧ ∀ l < j, (row.val[l]!).val = x[l]! else rowTo A L j = none
theorem next_row_loop_spec (a : Slice I64) (i n : Usize) (above row : Slice I32) (A : ℕ → ℕ → ℤ) (L : List (List ℤ))
    (hn : n.val ≤ 256) (hi : i.val < n.val) (la : a.length = n.val) (lb : above.length = n.val * n.val) (lr : row.length = n.val)
    (hL : L.length = i.val) (tri : Triangle L) (hab : ∀ j < i.val, ∀ l ≤ j, (above.val[n.val * j + l]!).val = (L[j]!)[l]!)
    (ha : ∀ j ≤ i.val, (a.val[j]!).val = A i.val j) (hA : ∀ j < i.val, |A i.val j| ≤ 2 ^ 60) :
    cholesky.next_row_loop a i n above row 0#i64 true 0#usize ⦃ r => r.1.length = n.val ∧ RowAt A L r.1 r.2.1 r.2.2 i.val ⦄ := by
  unfold cholesky.next_row_loop
  refine loop.spec_decr_nat (fun s => i.val - s.2.2.2.val)
    (fun s => s.1.length = n.val ∧ s.2.2.2.val ≤ i.val ∧ RowAt A L s.1 s.2.1 s.2.2.1 s.2.2.2.val) _ _ _ ?_
    ⟨lr, by simp, by simp [RowAt, rowTo, squares]⟩
  rintro ⟨row, norm, fine, j⟩ ⟨lr, hj, h⟩
  dsimp only at lr hj h ⊢
  unfold cholesky.next_row_loop.body
  cases fine with
  | false => simp only [Bool.false_eq_true, if_false, spec_ok]; exact ⟨lr, by simpa [RowAt] using rowTo_none (by simpa [RowAt] using h) hj⟩
  | true =>
    simp only [if_true]
    split
    swap
    · next c => simp only [spec_ok]; exact ⟨lr, by rwa [show i.val = j.val by scalar_tac]⟩
    next c =>
    have c : j.val < i.val := by scalar_tac
    simp only [RowAt, if_true] at h
    obtain ⟨x, hx, hnorm, hrow⟩ := h
    obtain ⟨lx, sx⟩ := rowTo_facts hx
    obtain ⟨-, t1, t2, t3⟩ := tri j.val (by omega)
    have b1 : n.val * j.val + n.val ≤ n.val * n.val := by nlinarith
    have b2 : n.val * n.val ≤ 65536 := by nlinarith
    have := @usize_big
    step as ⟨i1, h1⟩
    step as ⟨s, hs, ls⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨s1, hs1, ls1⟩
    have sx' := sx
    rw [squares_eq, lx] at sx'
    refine spec_bind (inner_spec s s1 j.val (x[·]!) ((L[j.val]!)[·]!) ls (by omega)
      (fun l hl => by rw [hs, slice_at _ _ _ _ (by omega), Nat.zero_add, hrow l hl])
      (fun l hl => by rw [hs1, slice_at _ _ _ _ (by omega), h2, hab _ c l hl.le]) sx' t1) fun i5 h5 => ?_
    have e1 : i1.val = A i.val j.val := by rw [← ha _ c.le, h1]; simp_lists
    have r5 := inner_le _ _ _ sx' t1 le_rfl
    have r1 := hA _ c
    rw [← h5, abs_le] at r5
    rw [← e1, abs_le] at r1
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    have e10 : i10.val = (L[j.val]!)[j.val]! := by rw [h10, ← hab _ c _ le_rfl, h9, ← h7, ← h8]; simp_lists
    step as ⟨v, hv⟩
    refine spec_bind (abs64_spec v) fun i11 h11 => ?_
    step as ⟨i12, h12⟩
    have e12 : i12.val = 2 ^ 30 := by rw [h12, shl64 _ (by norm_num)]
    have ev : v.val = (A L.length j.val - ∑ l ∈ range j.val, x[l]! * (L[j.val]!)[l]!).tdiv (L[j.val]!)[j.val]! := by
      rw [hv, h6, e1, h5, e10, hL]
    have nx : rowTo A L (j.val + 1) = if |v.val| ≤ 2 ^ 30 ∧ squares x + v.val ^ 2 ≤ 2 ^ 60 then some (x ++ [v.val]) else none := by
      rw [rowTo_succ, hx, Option.bind_some, entryStep, ← ev, squares_append]
    refine spec_bind (branch_spec row norm v j i11 i12 (by omega) h11 e12 (by rw [hnorm]; exact ⟨squares_nonneg x, sx⟩)) ?_
    rintro ⟨row1, norm1, fine1⟩ ⟨l1, hb⟩
    dsimp only at l1 hb ⊢
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun j1 hj1 => ?_
    have hj1 : j1.val = j.val + 1 := hj1
    rw [spec_ok]
    dsimp only
    refine ⟨l1.trans lr, by omega, ?_, by omega⟩
    rw [RowAt, hj1, nx]
    rw [hnorm] at hb
    split at hb
    · next f =>
      obtain ⟨rfl, g1, g2, g3⟩ := hb
      rw [if_pos rfl, if_pos f]
      refine ⟨_, rfl, by rw [g1, squares_append], fun l hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with g | rfl
      · rw [g3 l g, hrow l g]; simp [List.getElem?_append_left (lx ▸ g)]
      · rw [g2]; simp [← lx]
    · next f => rw [hb, if_neg f]; simp
theorem next_row_spec (a : Slice I64) (i n : Usize) (above row : Slice I32) (A : ℕ → ℕ → ℤ) (L : List (List ℤ))
    (hn : n.val ≤ 256) (hi : i.val < n.val) (la : a.length = n.val) (lb : above.length = n.val * n.val) (lr : row.length = n.val)
    (hL : L.length = i.val) (tri : Triangle L) (hab : ∀ j < i.val, ∀ l ≤ j, (above.val[n.val * j + l]!).val = (L[j]!)[l]!)
    (ha : ∀ j ≤ i.val, (a.val[j]!).val = A i.val j)
    (hA : (∀ j < i.val, |A i.val j| ≤ 2 ^ 60) ∧ -2 ^ 61 ≤ A i.val i.val ∧ A i.val i.val ≤ 2 ^ 60) :
    cholesky.next_row a i n above row ⦃ r => r.2.length = n.val ∧
      if r.1 then ∃ x, nextRow A L = some x ∧ ∀ l ≤ i.val, (r.2.val[l]!).val = x[l]! else nextRow A L = none ⦄ := by
  unfold cholesky.next_row
  refine spec_bind (next_row_loop_spec a i n above row A L hn hi la lb lr hL tri hab ha hA.1) ?_
  rintro ⟨row1, norm, fine⟩ ⟨l1, h⟩
  dsimp only at l1 h
  simp only [uncurry_apply_pair]
  rw [nextRow_eq, hL]
  cases fine with
  | false => simp only [RowAt, Bool.false_eq_true, if_false] at h ⊢; simp [h, l1]
  | true =>
    simp only [RowAt, if_true] at h ⊢
    obtain ⟨x, hx, hnorm, hrow⟩ := h
    obtain ⟨lx, sx⟩ := rowTo_facts hx
    have s0 := squares_nonneg x
    obtain ⟨-, a1, a2⟩ := hA
    have ea := ha _ le_rfl
    rw [hx, Option.bind_some, ← hnorm]
    rw [← hnorm] at sx s0
    clear hab ha tri lb hx
    step as ⟨i1, h1⟩
    have e1 : i1.val = A i.val i.val := by rw [← ea, h1]; simp_lists
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have e3 : i3.val = 2 ^ 40 := by rw [h3]; simp [I64.size, I64.numBits]; decide
    split
    · next c =>
      have c : 2 ^ 40 ≤ A i.val i.val - norm.val := by scalar_tac
      step as ⟨i4, h4⟩
      have e4 : i4.val = A i.val i.val := by rw [← ea, h4]; simp_lists
      step as ⟨i5, h5⟩
      refine spec_bind (IScalar.hcast_inBounds_spec .U64 i5 (by scalar_tac)) fun i6 h6 => ?_
      have r := sqrt_range c (by omega)
      have e6 : (A i.val i.val - norm.val).sqrt = (Nat.sqrt i6.val : ℕ) := by
        unfold Int.sqrt; congr 2; omega
      have e7 : core.num.U64.isqrt i6 ⦃ y => y.val = Nat.sqrt i6.val ⦄ := by
        unfold core.num.U64.isqrt
        rw [spec_ok]
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine spec_bind e7 fun i7 h7 => ?_
      refine spec_bind (UScalar.hcast_inBounds_spec .I32 i7 (by scalar_tac)) fun i8 h8 => ?_
      step as ⟨row2, hr2⟩
      refine ⟨by rw [hr2]; simpa using l1, _, if_neg (by omega), fun l hl => ?_⟩
      rw [hr2]
      rcases Nat.lt_or_eq_of_le hl with g | rfl
      · rw [show (x ++ [_])[l]! = x[l]! by simp [List.getElem?_append_left (lx ▸ g)], ← hrow l g]; simp_lists
      · rw [show (x ++ [_])[i.val]! = (A i.val i.val - norm.val).sqrt by simp [← lx], e6, ← h7, ← h8]; simp_lists
    · next c =>
      have c : A i.val i.val - norm.val < 2 ^ 40 := by scalar_tac
      rw [if_pos c]; simp [l1]
end Chol
end Refine.RimeEarned
