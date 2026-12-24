import Refine.RimeEarned.Proof.Cholesky.Row
/-! # The certified factor -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Chol
theorem setSlice_at {T : Type} [Inhabited T] (l s : List T) (a k : ℕ) (h : a + s.length ≤ l.length) :
    (l.setSlice! a s)[k]! = if a ≤ k ∧ k < a + s.length then s[k - a]! else l[k]! := by
  split
  · next c => simp_lists
  · next c => by_cases d : k < a <;> simp_lists
/-- The state of the loop over the rows after i rows. -/
def RowsAt (A : ℕ → ℕ → ℤ) (n : ℕ) (l : alloc.vec.Vec I32) (d : alloc.vec.Vec U64) (fine : Bool) (i : ℕ) : Prop :=
  if fine then ∃ L, rowsTo A i = some L ∧ (∀ j < i, ∀ k ≤ j, (l.val[n * j + k]!).val = (L[j]!)[k]!) ∧
    nats d.val = (List.range i).map fun j => (L[j]!)[j]!.toNat else rowsTo A i = none
theorem factor_loop_spec (a : Slice I64) (n : Usize) (A : ℕ → ℕ → ℤ) (hn : n.val ≤ 256) (hl : a.length = n.val * n.val)
    (ha : ∀ i < n.val, ∀ j ≤ i, (a.val[n.val * i + j]!).val = A i j)
    (hA : ∀ i < n.val, (∀ j < i, |A i j| ≤ 2 ^ 60) ∧ -2 ^ 61 ≤ A i i ∧ A i i ≤ 2 ^ 60) (l d row)
    (ll : l.length = n.val * n.val) (ld : d.val = []) (lr : row.length = n.val) :
    cholesky.factor_loop a n l d row true 0#usize ⦃ r => ∃ l, RowsAt A n.val l r.1 r.2 n.val ⦄ := by
  unfold cholesky.factor_loop
  refine loop.spec_decr_nat (fun s => n.val - s.2.2.2.2.val)
    (fun s => s.1.length = n.val * n.val ∧ s.2.1.length = s.2.2.2.2.val ∧ s.2.2.1.length = n.val ∧ s.2.2.2.2.val ≤ n.val ∧
      RowsAt A n.val s.1 s.2.1 s.2.2.2.1 s.2.2.2.2.val) _ _ _ ?_
    ⟨ll, by simp [ld], lr, by simp, by simp [RowsAt, rowsTo, ld, nats]⟩
  rintro ⟨l, d, row, fine, i⟩ ⟨ll, ld, lr, hi, h⟩
  dsimp only at ll ld lr hi h ⊢
  unfold cholesky.factor_loop.body
  cases fine with
  | false => simp only [Bool.false_eq_true, if_false, spec_ok]; exact ⟨l, by simpa [RowsAt] using rowsTo_none (by simpa [RowsAt] using h) hi⟩
  | true =>
    simp only [if_true]
    split
    swap
    · next c => simp only [spec_ok]; exact ⟨l, by rwa [show n.val = i.val by scalar_tac] at h ⊢⟩
    next c =>
    have c : i.val < n.val := by scalar_tac
    simp only [RowsAt, if_true] at h
    obtain ⟨L, hL, hab, hd⟩ := h
    obtain ⟨lL, tri⟩ := rowsTo_facts hL fun j hj => (hA j (by omega)).2.2
    have b1 : n.val * (i.val + 1) ≤ n.val * n.val := Nat.mul_le_mul_left _ c
    have b2 : n.val * n.val ≤ 256 * 256 := Nat.mul_le_mul hn hn
    have b3 : n.val * (i.val + 1) = n.val * i.val + n.val := by ring
    have := @usize_big
    refine spec_bind (Usize.mul_spec (by omega)) fun i1 h1 => ?_
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun i2 h2 => ?_
    have h2 : i2.val = i.val + 1 := h2
    refine spec_bind (Usize.mul_spec (by rw [h2]; omega)) fun i3 h3 => ?_
    rw [h2] at h3
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ (by scalar_tac) (by dsimp only; omega))
      fun s ⟨hs, ls⟩ => ?_
    dsimp only at hs ls
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (next_row_spec s i n _ _ A L hn c (by omega) (by simpa using ll) lr lL tri (by simpa using hab)
      (fun j hj => by rw [hs, slice_at _ _ _ _ (by omega), h1, ha _ c j hj]) (hA _ c)) ?_
    rintro ⟨fine1, s3⟩ ⟨l3, hb⟩
    dsimp only at l3 hb
    simp only [uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (by omega)) fun i4 h4 => ?_
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun i5 h5 => ?_
    have h5 : i5.val = i.val + 1 := h5
    refine spec_bind (Usize.mul_spec (by rw [h5]; omega)) fun i6 h6 => ?_
    rw [h5] at h6
    step as ⟨s4, back, hs4, l4, hback⟩
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [alloc.vec.Vec.deref]; scalar_tac)) fun s6 hs6 => ?_
    have e6 : s6.val = s3.val := by rw [hs6]; simp [alloc.vec.Vec.deref]
    have l3' : s3.val.length = n.val := l3
    have ll' : l.val.length = n.val * n.val := ll
    refine spec_bind (alloc.vec.Vec.index_usize_spec ⟨s3⟩ i (by show _ < s3.val.length; omega)) fun i7 h7 => ?_
    have e7 : i7 = s3.val[i.val]! := by rw [h7, getElem!_pos s3.val _ (by omega)]; rfl
    refine spec_bind (alloc.vec.Vec.push_spec d _ (by have : d.val.length = i.val := ld; omega)) fun d1 hd1 => ?_
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun i9 h9 => ?_
    have h9 : i9.val = i.val + 1 := h9
    have eb : (back s6).val = l.val.setSlice! (n.val * i.val) s3.val := by rw [hback, ← h4, e6]; simp [alloc.vec.Vec.setSlice!]; rfl
    rw [spec_ok]
    dsimp only
    refine ⟨by show (back s6).val.length = _; rw [eb]; simpa using ll', by show d1.val.length = _; rw [hd1, h9]; simpa using ld, l3,
      by omega, ?_, by omega⟩
    rw [RowsAt, h9, rowsTo_succ, hL, Option.bind_some]
    split at hb
    · next f =>
      obtain ⟨x, hx, hrow⟩ := hb
      obtain ⟨-, -, x1, x2⟩ := nextRow_facts hx (by rw [lL]; exact (hA _ c).2.2)
      rw [lL] at x1 x2
      have top : (L ++ [x])[i.val]! = x := by simp [← lL]
      have low : ∀ j < i.val, (L ++ [x])[j]! = L[j]! := fun j hj => by simp [List.getElem?_append_left (lL ▸ hj)]
      rw [if_pos f, hx]
      refine ⟨_, rfl, fun j hj k hk => ?_, ?_⟩
      · rw [eb, setSlice_at _ _ _ _ (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
        · have : n.val * (j + 1) ≤ n.val * i.val := Nat.mul_le_mul_left _ g
          have : n.val * (j + 1) = n.val * j + n.val := by ring
          rw [if_neg (by omega), low j g, hab j g k hk]
        · rw [if_pos (by omega), top, Nat.add_sub_cancel_left, hrow k hk]
      · rw [hd1, nats_append, hd, List.range_succ, List.map_append]
        congr 1
        · exact List.map_congr_left fun j hj => by rw [low j (List.mem_range.1 hj)]
        · have e := hrow _ le_rfl
          rw [← e7] at e
          obtain ⟨y, ey, hy⟩ := spec_imp_exists (IScalar.hcast_inBounds_spec .U64 i7 (by scalar_tac))
          simp only [lift, ok.injEq] at ey
          simp only [nats, List.map_cons, List.map_nil, top, ey, List.cons.injEq, and_true]
          omega
    · next f => rw [if_neg f, hb]; rfl
end Chol
open Chol
theorem factor_range {A n d} (h : factor A n = some d) (hA : ∀ i < n, A i i ≤ 2 ^ 60) :
    d.length = n ∧ ∀ e ∈ d, 0 < e ∧ e ≤ 2 ^ 30 := by
  rw [factor_eq] at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := rowsTo_facts hL hA
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have := h2 i (by simpa [h1] using hi)
  omega
theorem factor_spec (a : Slice I64) (n : Usize) (A : ℕ → ℕ → ℤ) (hn : n.val ≤ 256) (hl : a.length = n.val * n.val)
    (ha : ∀ i < n.val, ∀ j ≤ i, (a.val[n.val * i + j]!).val = A i j)
    (hA : ∀ i < n.val, (∀ j < i, |A i j| ≤ 2 ^ 60) ∧ -2 ^ 61 ≤ A i i ∧ A i i ≤ 2 ^ 60) :
    cholesky.factor a n ⦃ r => r.map (nats ·.val) = factor A n.val ⦄ := by
  unfold cholesky.factor
  have b2 : n.val * n.val ≤ 256 * 256 := Nat.mul_le_mul hn hn
  have := @usize_big
  step as ⟨i, hi⟩
  step as ⟨l, _, ll⟩
  step as ⟨row, _, lr⟩
  refine spec_bind (factor_loop_spec a n A hn hl ha hA l _ row (by omega) rfl lr) ?_
  rintro ⟨d, fine⟩ ⟨l', h⟩
  simp only [uncurry_apply_pair]
  rw [factor_eq]
  cases fine with
  | false => simp only [RowsAt, Bool.false_eq_true, if_false] at h ⊢; simp [h]
  | true =>
    simp only [RowsAt, if_true] at h ⊢
    obtain ⟨L, hL, -, hd⟩ := h
    simp [hL, hd]
end Refine.RimeEarned
