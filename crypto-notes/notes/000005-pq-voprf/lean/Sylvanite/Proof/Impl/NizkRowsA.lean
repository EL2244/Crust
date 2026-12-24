import Sylvanite.Proof.Impl.NizkDecsDefs
import Sylvanite.Proof.Impl.NizkFormMath
import Sylvanite.Spec.Lemmas.Math.Nizk.TailABasicMore
import Sylvanite.Proof.Math.Nizk.Cube
import Sylvanite.Gen.NizkA
/-! The committed rows of tail A. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ}

/-- The number of blinding values. -/
def ParamsA.nCoins (p : nizk_a.ParamsA) : ℕ :=
  p.m.val * (p.decs.ell.val + 1) + (2 * p.e.val + p.decs.eta.val) * p.decs.d1.val

/-- The coins `c` are the values `f` in stream order. -/
structure CoinsRep {K : Type} [Field K] [Algebra (ZMod q) K] {m k l η e : ℕ}
    (basis : Module.Basis (Fin e) (ZMod q) K) (f : ℕ → ZMod q) (c : TailA.Coins (ZMod q) K m k l η) : Prop where
  ρ : ∀ i j, c.ρ i j = f (i * (l + 1) + j)
  u₁ : ∀ j t, basis.repr (c.u₁ j) t = f (m * (l + 1) + t * (k + l + 1) + j)
  u₀ : ∀ j t, basis.repr (c.u₀ j) t = f (m * (l + 1) + (e + t) * (k + l + 1) + j)
  M : ∀ i j, c.M i j = f (m * (l + 1) + (2 * e + i) * (k + l + 1) + j)

theorem ParamsA.WF.bounds {p : nizk_a.ParamsA} (hp : ParamsA.WF q p B) :
    p.m.val ≤ 2 ^ 11 ∧ p.e.val ≤ 8 ∧ p.decs.d1.val ≤ 2 ^ 11 ∧ p.m.val * p.k.val ≤ 2 ^ 21 ∧
      p.m.val * (p.decs.ell.val + 1) ≤ 2 ^ 20 ∧ (2 * p.e.val + p.decs.eta.val) * p.decs.d1.val ≤ 2 ^ 20 := by
  have h1 := hp.cube.1; have h2 : 2 ^ p.mu.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) hp.mu.2
  have h3 := hp.ext.le; have h4 := hp.sizes.2; have h5 := hp.decs.ell.2; have h6 := hp.d1
  have h7 := hp.decs.rows.2.2
  have hm : p.m.val ≤ 2 ^ 11 := by omega
  refine ⟨hm, h3, by omega, (Nat.mul_le_mul hm h4).trans (by norm_num),
    (Nat.mul_le_mul hm (show _ ≤ 2 ^ 9 by omega)).trans (by norm_num),
    (Nat.mul_le_mul (show _ ≤ 2 ^ 9 by omega) (show _ ≤ 2 ^ 11 by omega)).trans (by norm_num)⟩

@[step] theorem coins_a_spec {p : nizk_a.ParamsA} (hp : ParamsA.WF q p B) :
    nizk_a.coins_a p ⦃ r => r.val = ParamsA.nCoins p ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  have := usize_max_ge; have := hp.decs.ell.2; have := hp.decs.rows.2.2
  unfold nizk_a.coins_a
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [h5, h4, h3, h2, h1, hi]; rfl

omit [Fact q.Prime] in
theorem witness_rows_spec (wy coins : Slice U64) (m k nb : Usize) {f g N} (hw : IsVec q (m.val * k.val) wy.val f)
    (hc : IsVec q N coins.val g) (hN : m.val * nb.val ≤ N) (hk : k.val + nb.val ≤ Usize.max) :
    nizk_a.witness_rows wy m k coins nb ⦃ r => IsMat q m.val (k.val + nb.val) r.val
      fun i c => if c < k.val then f (i * k.val + c) else g (i * nb.val + (c - k.val)) ⦄ := by
  unfold nizk_a.witness_rows nizk_a.witness_rows_loop
  have l1 := hw.len; have l2 := hc.len
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => m.val - p.2.val)
    (fun p => p.2.val ≤ m.val ∧ IsMat q p.2.val (k.val + nb.val) p.1.val
      fun i c => if c < k.val then f (i * k.val + c) else g (i * nb.val + (c - k.val)))
  · rintro ⟨o, i⟩ ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    unfold nizk_a.witness_rows_loop.body
    split
    · have hlt : i.val < m.val := by scalar_tac
      have a1 : (i.val + 1) * k.val ≤ m.val * k.val := Nat.mul_le_mul_right _ hlt
      have a2 : (i.val + 1) * nb.val ≤ m.val * nb.val := Nat.mul_le_mul_right _ hlt
      have a3 := add_one_mul i.val k.val; have a4 := add_one_mul i.val nb.val
      have a5 : wy.val.length ≤ Usize.max := wy.property
      have a6 : coins.val.length ≤ Usize.max := coins.property
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      rw [e2] at e3
      step with range_spec wy i1 i3 (by omega) (by omega) as ⟨s, hs⟩
      step with to_vec_u64 as ⟨row, hrow⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      rw [e2] at e5
      step with range_spec coins i4 i5 (by omega) (by omega) as ⟨s1, hs1⟩
      have v1 := (hw.slice (lo := i1.val) (hi := i3.val) (by omega)).cast (show _ = k.val by omega)
      have v2 := (hc.slice (lo := i4.val) (hi := i5.val) (by omega)).cast (show _ = nb.val by omega)
      rw [← hs, ← hrow] at v1; rw [← hs1] at v2
      step with extend_u64 row s1 (by rw [v1.len, v2.len]; exact hk) as ⟨row1, hr1⟩
      have := h4.len
      step as ⟨o1, ho1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, e2]
      exact h4.push (by rw [hr1]; simpa only [e1, e4] using v1.append v2)
    · simp only [WP.spec_ok]
      exact h4.cast (by scalar_tac) rfl
  · exact ⟨by simp, by simpa using IsMat.nil _ _⟩

theorem link_masks_spec (h : Zq.WF z q) (rows : alloc.vec.Vec VecU) (u1 e : Usize) {r d F}
    (hM : IsMat q r d rows.val F) (hr : u1.val + e.val + e.val ≤ r) (hd : 2 ≤ d) :
    nizk_a.link_masks z rows u1 e ⦃ o => IsMat q r d o.val fun i c =>
      if u1.val + e.val ≤ i ∧ i < u1.val + e.val + e.val ∧ c = 0 then -F (i - e.val) 1 else F i c ⦄ := by
  unfold nizk_a.link_masks nizk_a.link_masks_loop
  have a5 : rows.val.length ≤ Usize.max := rows.property
  have l1 := hM.len
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => e.val - p.2.val)
    (fun p => p.2.val ≤ e.val ∧ IsMat q r d p.1.val fun i c =>
      if u1.val + e.val ≤ i ∧ i < u1.val + e.val + p.2.val ∧ c = 0 then -F (i - e.val) 1 else F i c)
  · rintro ⟨o, c⟩ ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    unfold nizk_a.link_masks_loop.body
    split
    · have hlt : c.val < e.val := by scalar_tac
      have := h4.len
      step as ⟨i, e1⟩
      step with vidx_spec as ⟨v, hv⟩
      have r1 := hv ▸ h4.row i.val (by omega)
      have := r1.len
      step with vidx_spec as ⟨x, hx⟩
      have g1 := r1.get (i := 1) (by omega)
      have hx' : x = v.val[1]! := hx
      rw [← hx'] at g1
      step as ⟨y, hy, hy'⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with vget_mut_spec as ⟨v2, back, hv2, hback⟩
      have r2 := hv2 ▸ h4.row i3.val (by omega)
      have := r2.len
      step with vget_mut_spec as ⟨_, back1, _, hback1⟩
      step as ⟨c1, ec⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hback]
      have r3 := r2.set (i := 0) (by omega) hy
      rw [show v2.val.set 0 y = (back1 y).val from (hback1 y).symm] at r3
      refine (h4.set (i := i3.val) (by omega) r3).congr fun a _ b _ => ?_
      by_cases ha : a = i3.val
      · subst ha
        simp only [if_true]
        by_cases hb : b = 0
        · rw [if_pos hb, if_pos (by omega), hy', g1.2, if_neg (by omega)]; congr 2; omega
        · rw [if_neg hb, if_neg (by omega), if_neg (by omega)]
      · simp only [ha, if_false]
        split_ifs <;> first | rfl | omega
    · simp only [WP.spec_ok]
      have : c.val = e.val := by scalar_tac
      exact this ▸ h4
  · exact ⟨by simp, hM.congr fun i _ c _ => by rw [if_neg (by simp; omega)]⟩

theorem rows_coeff {K St X : Type} [Field K] [Algebra (ZMod q) K] [DecidableEq K] {m k l η e nz : ℕ}
    (T : TailA (ZMod q) K St X m k l η e nz) {fc} {c : TailA.Coins (ZMod q) K m k l η} (hr : CoinsRep T.basis fc c)
    (f : ℕ → ZMod q) (a b : ℕ) (ha : a < m + e + e + η) (hb : b < k + l + 1) (hl : 1 ≤ l) :
    (let F := fun i j => if i < m then (if j < k then f (i * k + j) else fc (i * (l + 1) + (j - k)))
        else fc (m * (l + 1) + (i - m) * (k + l + 1) + j)
      if m + e ≤ a ∧ a < m + e + e ∧ b = 0 then -F (a - e) 1 else F a b) =
    if h : a < m + e + e then (T.rows (tableOf _ _ f) c ((TailA.rowIx m e).symm ⟨a, h⟩)).coeff b
    else ext0 (ext0 c.M (a - (m + e + e))) b := by
  dsimp only
  by_cases h1 : a < m
  · have : (TailA.rowIx m e).symm ⟨a, by omega⟩ = .inl (.inl ⟨a, h1⟩) := (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
    rw [if_neg (by omega), if_pos h1, dif_pos (by omega), this]
    simp only [TailA.rows, TailA.rowW, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    by_cases h2 : b < k
    · rw [if_pos h2, if_neg (by omega), Polynomial.ofFn_coeff_eq_val_of_lt _ h2, add_zero]; rfl
    · rw [if_neg h2, if_pos (by omega), Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega), zero_add,
        Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega), hr.ρ]
  by_cases h2 : a < m + e
  · have : (TailA.rowIx m e).symm ⟨a, by omega⟩ = .inl (.inr ⟨a - m, by omega⟩) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (show a = m + (a - m) by omega))
    rw [if_neg (by omega), if_neg h1, dif_pos (by omega), this]
    simp only [TailA.rows, TailA.plane, TailA.U₁, Polynomial.ofFn_coeff_eq_val_of_lt _ hb, hr.u₁]
  by_cases h3 : a < m + e + e
  · have : (TailA.rowIx m e).symm ⟨a, by omega⟩ = .inr ⟨a - (m + e), by omega⟩ :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (show a = m + e + (a - (m + e)) by omega))
    rw [dif_pos h3, this]
    simp only [TailA.rows, TailA.plane, TailA.U₀, TailA.U₁, Polynomial.ofFn_coeff_eq_val_of_lt _ hb]
    by_cases h4 : b = 0
    · subst h4
      rw [if_pos (by omega), if_neg (by omega), Polynomial.ofFn_coeff_eq_val_of_lt _ (show 1 < k + l + 1 by omega)]
      have : (⟨0, hb⟩ : Fin (k + l + 1)) = 0 := rfl
      simp only [this, Function.update_self, map_neg, Finsupp.neg_apply, hr.u₁]
      rw [show a - e - m = a - (m + e) by omega]
    · rw [if_neg (by omega), if_neg h1, Function.update_of_ne (by simpa [Fin.ext_iff] using h4), hr.u₀]
      rw [show a - m = e + (a - (m + e)) by omega]
  · rw [if_neg (by omega), if_neg h1, dif_neg h3, ext0_lt _ (show a - (m + e + e) < η by omega), ext0_lt _ hb, hr.M]
    rw [show a - m = 2 * e + (a - (m + e + e)) by omega]

theorem rows_a_spec (h : Zq.WF z q) {p : nizk_a.ParamsA} (hp : ParamsA.WF q p B)
    {K St X : Type} [Field K] [Algebra (ZMod q) K] [DecidableEq K] [Inhabited X] {nz : ℕ}
    (T : TailA (ZMod q) K St X p.m.val p.k.val p.decs.ell.val p.decs.eta.val p.e.val nz)
    (w y coins : Slice U64) {fw fy fc} {N : ℕ} (hw : IsVec q p.nw.val w.val fw)
    (hy : IsVec q (p.p1.rows.val + p.p2.rows.val) y.val fy) (hc : IsVec q N coins.val fc)
    (hN : ParamsA.nCoins p ≤ N) (c : TailA.Coins (ZMod q) K p.m.val p.k.val p.decs.ell.val p.decs.eta.val)
    (hr : CoinsRep T.basis fc c) :
    nizk_a.rows_a z p w y coins ⦃ r => RowsRep (TailA.rowIx p.m.val p.e.val) r.val
      (T.rows (tableOf _ _ (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0))) c) c.M ⦄ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hp.bounds
  have := usize_max_ge; have := hp.decs.ell.2; have := hp.decs.rows.2.2; have hf := hp.fits
  have hd := hp.d1; have := hp.decs.ell.1
  unfold ParamsA.nCoins at hN
  unfold nizk_a.rows_a
  step with to_vec_u64 as ⟨wy, e1⟩
  step with extend_u64 wy y (by rw [e1, hw.len, hy.len]; omega) as ⟨wy1, e2⟩
  step as ⟨i, ei⟩
  step as ⟨wy2, e3⟩
  step as ⟨nb, enb⟩
  have v1 : IsVec q (p.m.val * p.k.val) (alloc.vec.Vec.deref wy2).val
      (glue p.nw.val fw (glue (p.p1.rows.val + p.p2.rows.val) fy 0)) := by
    rw [val_deref, e3, e2, e1, ei]
    refine ((hw.append hy).resize h.pos hf).congr fun a _ => ?_
    simp only [glue]; split_ifs <;> first | rfl | omega
  step with witness_rows_spec _ coins p.m p.k nb v1 hc (by rw [enb]; omega) (by omega) as ⟨rows, hrows⟩
  step as ⟨i1, e4⟩
  step as ⟨i2, e5⟩
  step as ⟨i3, e6⟩
  step with cut_spec coins i1 i3 p.decs.d1 hc (by rw [e4, e6, e5, enb]; omega) as ⟨v, hv⟩
  step with extend_rows rows v.deref (by rw [val_deref, hrows.len, hv.len]; omega) as ⟨rows1, e7⟩
  have m1 := (hrows.cast rfl (show _ = p.decs.d1.val by omega)).append hv
  rw [val_deref] at e7; rw [← e7] at m1
  refine WP.spec_mono (link_masks_spec h rows1 p.m p.e m1 (by omega) (by omega)) fun o ho => ?_
  refine ⟨(ho.cast (by omega) hd).congr fun a ha b hb => ?_, T.natDegree_rows _ c⟩
  simp only [e4, enb, hd, ite_apply]
  exact rows_coeff T hr _ a b ha hb (by omega)

end Sylvanite.Impl
