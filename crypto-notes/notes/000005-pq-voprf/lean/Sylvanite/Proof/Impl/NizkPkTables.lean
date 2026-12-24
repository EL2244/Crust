import Sylvanite.Spec.Code.NizkPkTables
import Sylvanite.Proof.Impl.NizkPkDefs
import Sylvanite.Proof.Impl.ZqMul
import Sylvanite.Proof.Impl.Ntt
import Sylvanite.Gen.Nizk
/-! The tables that `params_pk` builds. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Math.PkCert
variable {q : ℕ} {z : zq.Zq}

theorem log2_ceil_pk (n : Usize) (hn : n.val ≤ 2 ^ 24) :
    nizk.log2_ceil n ⦃ b => b.val = Nat.clog 2 n.val ⦄ := by
  unfold nizk.log2_ceil nizk.log2_ceil_loop
  have hc : Nat.clog 2 n.val ≤ 24 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hn
  apply loop.spec_decr_nat (fun (b : Usize) => 24 - b.val) (fun b => b.val ≤ Nat.clog 2 n.val)
  · intro b hb
    unfold nizk.log2_ceil_loop.body
    step with one_shl_spec as ⟨i, hi⟩
    split
    · have : b.val < Nat.clog 2 n.val := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by scalar_tac)
      step as ⟨b1, hb1⟩
      omega
    · have : Nat.clog 2 n.val ≤ b.val := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by scalar_tac)
      simp only [WP.spec_ok]; omega
  · simp

theorem root_pk (h : Zq.WF z q) (g : U64) (b : Usize) (hg : g.val < q) (hb : b.val ≤ 16) :
    nizk.root z g b ⦃ r => r.val < q ∧ (r.val : ZMod q) = primRoot q g.val b.val ⦄ := by
  unfold nizk.root
  have hq := h.q_eq
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨r, hr, hr'⟩
  refine ⟨hr, ?_⟩
  rw [hr', hi2, hi, hi1, hq, Nat.shiftRight_eq_div_pow, primRoot]

theorem cos_at_spec (h : Zq.WF z q) (cos : Array I32 257#usize) (v : Usize) (hv : v.val < 1024)
    (hc : ∀ u < 257, 0 ≤ cos.val[u]!.val ∧ cos.val[u]!.val ≤ 512) :
    nizk.cos_at z cos v ⦃ r => r.val < q ∧ (r.val : ZMod q) =
      ((let a := if 512 < v.val then 1024 - v.val else v.val
        if a ≤ 256 then (cos.val.map (·.val)).getD a 0 else -(cos.val.map (·.val)).getD (512 - a) 0 : ℤ) : ZMod q) ⦄ := by
  have hq : 2 ^ 27 < q := by rcases h.ok with a | a <;> omega
  have key : ∀ (i : Usize) (x : I32), i.val < 257 → x = cos.val[i.val]! →
      ((IScalar.hcast .U64 x).val : ℤ) = (cos.val.map (·.val)).getD i.val 0 ∧ (IScalar.hcast .U64 x).val ≤ 512 := by
    intro i x hi hx
    have := hc i.val hi
    rw [← hx] at this
    have e : ((IScalar.hcast .U64 x).val : ℤ) = x.val := by
      rw [IScalar.hcast_val_eq]; simp only [UScalarTy.U64_numBits_eq]; omega
    have hl : i.val < cos.val.length := by simp; omega
    refine ⟨?_, by omega⟩
    rw [e, hx, getElem!_pos cos.val i.val hl, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
  unfold nizk.cos_at
  have ha : (if v > 512#usize then 1024#usize - v else .ok v : Result Usize) ⦃ a =>
      a.val = if 512 < v.val then 1024 - v.val else v.val ⦄ := by
    split
    · step as ⟨a, ha⟩; rw [if_pos (by scalar_tac)]; exact ha
    · simp only [WP.spec_ok]; rw [if_neg (by scalar_tac)]
  step with ha as ⟨a, ha⟩
  have hb : a.val ≤ 512 := by rw [ha]; split <;> omega
  simp only [← ha]
  split
  · step with aidx_spec as ⟨x, hx⟩
    obtain ⟨e, l⟩ := key a x (by scalar_tac) hx
    rw [if_pos (by scalar_tac), ← e]
    exact ⟨by omega, (Int.cast_natCast _).symm⟩
  · step as ⟨i, hi⟩
    step with aidx_spec as ⟨x, hx⟩
    obtain ⟨e, l⟩ := key i x (by scalar_tac) hx
    step as ⟨y, hy⟩
    subst hy
    step as ⟨r, hr, hr'⟩
    rw [if_neg (by scalar_tac), hr', ← hi, ← e]
    exact ⟨hr, by rw [Int.cast_neg, Int.cast_natCast]⟩

theorem snoc_lt {α} [Inhabited α] (l : List α) (x : α) {i : ℕ} (h : i < l.length) : (l ++ [x])[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem IsVec.snoc' {n l} {f : ℕ → ZMod q} (h : IsVec q n l f) {x : U64} (hx : x.val < q)
    (e : (x.val : ZMod q) = f n) : IsVec q (n + 1) (l ++ [x]) f := by
  have hl := h.len
  refine ⟨by simp [hl], fun i hi => ?_, fun i hi => ?_⟩
  · by_cases c : i < n
    · rw [snoc_lt _ _ (by omega)]; exact h.bd i (by omega)
    · have : i = l.length := by simp at hi; omega
      subst this; simpa using hx
  · by_cases c : i < n
    · unfold vw; rw [snoc_lt _ _ (by omega)]; exact h.val i c
    · have : i = l.length := by omega
      subst this; unfold vw; simpa [hl] using e

theorem IsMat.snoc' {r c M} {f : ℕ → ℕ → ZMod q} (h : IsMat q r c M f) {x : VecU}
    (e : IsVec q c x.val (f r)) : IsMat q (r + 1) c (M ++ [x]) f := by
  have hl := h.len
  refine ⟨by simp [hl], fun i hi => ?_⟩
  by_cases c : i < r
  · rw [snoc_lt _ _ (by omega)]; exact h.row i c
  · have : i = M.length := by omega
    subst this; simpa [hl] using e

theorem specT_mod {N : ℕ} (hN : N ∣ 512) (cs : List ℤ) (u : ℕ) :
    specT cs N (u % (2 * N)) = specT cs N u := by
  obtain ⟨k, hk⟩ := hN
  have h0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have e : 512 / N = k := by rw [hk]; exact Nat.mul_div_cancel_left _ h0
  have : k * (u % (2 * N)) % 1024 = k * u % 1024 := by
    rw [show 1024 = k * (2 * N) by nlinarith, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  simp only [specT, e, this]

theorem cos_row_spec (h : Zq.WF z q) (cos : Array I32 257#usize) (deg i : Usize) (hN : deg.val ∣ 512)
    (h2 : 2 ≤ deg.val) (hi : i.val < deg.val / 2)
    (hc : ∀ u < 257, 0 ≤ cos.val[u]!.val ∧ cos.val[u]!.val ≤ 512) :
    nizk.cos_row z cos deg i ⦃ r => IsVec q (deg.val / 2) r.val fun j => if j = 0 then 2 ^ 8 else
      (specT (cos.val.map (·.val)) deg.val (j * (2 * i.val + 1) % (2 * deg.val)) : ZMod q) ⦄ := by
  have hq : 2 ^ 27 < q := by rcases h.ok with a | a <;> omega
  have hd : deg.val ≤ 512 := Nat.le_of_dvd (by norm_num) hN
  have um := usize_max_ge
  unfold nizk.cos_row
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have b1 : i1.val ≤ 512 := by rw [hi1]; exact Nat.div_le_self _ _
  have b2 : i1.val * i3.val ≤ 512 * 1024 := Nat.mul_le_mul b1 (by omega)
  step as ⟨st, hst⟩
  step as ⟨i4, hi4⟩
  have : (alloc.vec.Vec.with_capacity U64 i4).val.length = 0 := rfl
  step as ⟨o1, ho1⟩
  unfold nizk.cos_row_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => 512 - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ deg.val / 2 ∧ IsVec q p.2.val p.1.val fun j => if j = 0 then 2 ^ 8 else
      (specT (cos.val.map (·.val)) deg.val (j * (2 * i.val + 1) % (2 * deg.val)) : ZMod q))
  · rintro ⟨o, j⟩ ⟨h1, h3, h4⟩
    dsimp only at h1 h3 h4 ⊢
    unfold nizk.cos_row_loop.body
    step as ⟨n, hn⟩
    split
    · have b3 : j.val * st.val ≤ 512 * (512 * 1024) := Nat.mul_le_mul (by omega) (by omega)
      have := h4.len
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with cos_at_spec as ⟨x, hx, hx'⟩
      step as ⟨o2, ho2⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      rw [ho2, hj1]
      refine h4.snoc' hx ?_
      rw [hx', if_neg (show ¬ j.val = 0 by omega), specT_mod hN, specT, hb, ha, hst, hi1, hi3, hi2]
      simp only [show j.val * (512 / deg.val * (2 * i.val + 1)) = 512 / deg.val * (j.val * (2 * i.val + 1)) by ring]
    · have : j.val = deg.val / 2 := by scalar_tac
      simp only [WP.spec_ok]; exact this ▸ h4
  · refine ⟨le_rfl, by simp; omega, ?_⟩
    rw [ho1]
    exact IsVec.snoc' (n := 0) ⟨by simp [alloc.vec.Vec.with_capacity], fun _ h => by simp [alloc.vec.Vec.with_capacity] at h, fun _ h => by omega⟩
      (by simp; omega) (by simp; norm_num)

theorem cos_rows_spec (h : Zq.WF z q) (cos : Array I32 257#usize) (deg : Usize) (hN : deg.val ∣ 512)
    (h2 : 2 ≤ deg.val) (hc : ∀ u < 257, 0 ≤ cos.val[u]!.val ∧ cos.val[u]!.val ≤ 512) :
    nizk.cos_rows z cos deg ⦃ r => IsMat q (deg.val / 2) (deg.val / 2) r.val fun i j => if j = 0 then 2 ^ 8 else
      (specT (cos.val.map (·.val)) deg.val (j * (2 * i + 1) % (2 * deg.val)) : ZMod q) ⦄ := by
  have hd : deg.val ≤ 512 := Nat.le_of_dvd (by norm_num) hN
  have um := usize_max_ge
  unfold nizk.cos_rows nizk.cos_rows_loop
  step as ⟨i1, hi1⟩
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => 512 - p.2.val)
    (fun p => p.2.val ≤ deg.val / 2 ∧ IsMat q p.2.val (deg.val / 2) p.1.val fun i j => if j = 0 then 2 ^ 8 else
      (specT (cos.val.map (·.val)) deg.val (j * (2 * i + 1) % (2 * deg.val)) : ZMod q))
  · rintro ⟨o, j⟩ ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    unfold nizk.cos_rows_loop.body
    step as ⟨n, hn⟩
    split
    · have := h4.len
      step with cos_row_spec as ⟨x, hx⟩
      step as ⟨o2, ho2⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ho2, hj1]
      exact h4.snoc' hx
    · have : j.val = deg.val / 2 := by scalar_tac
      simp only [WP.spec_ok]; exact this ▸ h4
  · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity], fun _ h => by simp at h⟩

theorem bounds_spec (g : params.Group) (deg d : Usize) (hd : 2 ∣ d.val ∧ 0 < d.val ∧ d.val ≤ 256)
    (hN : deg.val ≤ 512) :
    nizk.bounds g deg d ⦃ r => r.val.length = deg.val / 2 ∧
      ∀ i < deg.val / 2, r.val[i]!.val = g.bd.val[clsOf d.val i]!.val ⦄ := by
  have um := usize_max_ge
  unfold nizk.bounds nizk.bounds_loop
  step as ⟨i1, hi1⟩
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => 512 - p.2.val)
    (fun p => p.2.val ≤ deg.val / 2 ∧ p.1.val.length = p.2.val ∧
      ∀ i < p.2.val, p.1.val[i]!.val = g.bd.val[clsOf d.val i]!.val)
  · rintro ⟨o, j⟩ ⟨h3, h4, h5⟩
    dsimp only at h3 h4 h5 ⊢
    unfold nizk.bounds_loop.body
    have fin : ∀ (x : U64) (o2 : VecU) (j1 : Usize), x.val = g.bd.val[clsOf d.val j.val]!.val → o2.val = o.val ++ [x] →
        j1.val = j.val + 1 → o2.val.length = j1.val ∧ ∀ i < j1.val, o2.val[i]!.val = g.bd.val[clsOf d.val i]!.val := by
      intro x o2 j1 e1 e2 e3
      refine ⟨by simp [e2, h4, e3], fun i hi => ?_⟩
      rw [e2]
      by_cases c : i < j.val
      · rw [snoc_lt _ _ (by omega)]; exact h5 i c
      · have : i = o.val.length := by omega
        subst this; simpa [h4] using e1
    step as ⟨n, hn⟩
    split
    · step as ⟨c, hc⟩
      have := Nat.mod_lt j.val hd.2.1
      step as ⟨i2, hi2⟩
      split
      · step as ⟨i3, hi3⟩
        step as ⟨c1, hc1⟩
        step with aidx_spec as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step as ⟨o2, ho2⟩
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, (fin y o2 j1 ?_ ho2 hj1).1, (fin y o2 j1 ?_ ho2 hj1).2, by scalar_tac⟩ <;>
        · rw [clsOf, if_neg (by scalar_tac), hy, hx, hc1, hi3, hc]; simp
      · step with aidx_spec as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step as ⟨o2, ho2⟩
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, (fin y o2 j1 ?_ ho2 hj1).1, (fin y o2 j1 ?_ ho2 hj1).2, by scalar_tac⟩ <;>
        · rw [clsOf, if_pos (by scalar_tac), hy, hx, hc]; simp
    · have : j.val = deg.val / 2 := by scalar_tac
      simp only [WP.spec_ok]; exact ⟨this ▸ h4, this ▸ h5⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity], fun _ h => by simp at h⟩

abbrev pairsV (l : List (Usize × Usize)) : List (ℕ × ℕ) := l.map fun uv => (uv.1.val, uv.2.val)
abbrev termsV (l : List (alloc.vec.Vec (Usize × Usize))) : List (List (ℕ × ℕ)) := l.map fun t => pairsV t.val

theorem block_pairs_spec (g : params.Group) (r b : Usize) (hg : g.first.val + g.count.val ≤ 2 ^ 12)
    (hr : r.val ≤ 512) (hb : b.val ≤ 512) :
    nizk.block_pairs g r b ⦃ o => pairsV o.val =
      (List.range' g.first.val g.count.val).map fun e => (e * r.val + b.val, e * r.val + r.val / 2 + b.val) ⦄ := by
  have um := usize_max_ge
  unfold nizk.block_pairs nizk.block_pairs_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (Usize × Usize) × Usize) => 2 ^ 12 - p.2.val)
    (fun p => ∃ n, p.2.val = g.first.val + n ∧ n ≤ g.count.val ∧ pairsV p.1.val =
      (List.range' g.first.val n).map fun e => (e * r.val + b.val, e * r.val + r.val / 2 + b.val))
  · rintro ⟨o, j⟩ ⟨n, h1, h3, h4⟩
    dsimp only at h1 h3 h4 ⊢
    unfold nizk.block_pairs_loop.body
    step as ⟨i1, hi1⟩
    split
    · have hl : o.val.length = n := by simpa using congrArg List.length h4
      have : j.val * r.val ≤ 2 ^ 12 * 512 := Nat.mul_le_mul (by omega) hr
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨o2, ho2⟩
      step as ⟨j1, hj1⟩
      refine ⟨⟨n + 1, by omega, by scalar_tac, ?_⟩, by scalar_tac⟩
      rw [ho2, List.range'_concat, List.map_append, pairsV, List.map_append, ← h4]
      simp [hi3, hi6, hi5, hi4, hi2, h1]
    · have : n = g.count.val := by scalar_tac
      simp only [WP.spec_ok]; exact this ▸ h4
  · exact ⟨0, rfl, by simp, by simp [alloc.vec.Vec.with_capacity]⟩

theorem push_group_terms_spec (g : params.Group) (r : Usize) (out : alloc.vec.Vec (alloc.vec.Vec (Usize × Usize)))
    (hg : g.first.val + g.count.val ≤ 2 ^ 12) (hr : r.val ≤ 512) (ho : out.val.length ≤ 2 ^ 12) :
    nizk.push_group_terms g r out ⦃ o => termsV o.val = termsV out.val ++ groupTerms r.val g.first.val g.count.val ⦄ := by
  have um := usize_max_ge
  unfold nizk.push_group_terms nizk.push_group_terms_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (alloc.vec.Vec (Usize × Usize)) × Usize) => 512 - p.2.val)
    (fun p => p.2.val ≤ r.val / 2 ∧ termsV p.1.val = termsV out.val ++ (List.range p.2.val).map fun b =>
      (List.range' g.first.val g.count.val).map fun e => (e * r.val + b, e * r.val + r.val / 2 + b))
  · rintro ⟨o, j⟩ ⟨h3, h4⟩
    dsimp only at h3 h4 ⊢
    unfold nizk.push_group_terms_loop.body
    step as ⟨i1, hi1⟩
    split
    · have hl : o.val.length = out.val.length + j.val := by simpa using congrArg List.length h4
      step with block_pairs_spec as ⟨v, hv⟩
      step as ⟨o2, ho2⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ho2, hj1, List.range_succ, List.map_append, ← List.append_assoc, ← h4, termsV, List.map_append]
      simp only [List.map_cons, List.map_nil, hv]
    · have : j.val = r.val / 2 := by scalar_tac
      simp only [WP.spec_ok]; rw [h4, this, groupTerms]
  · exact ⟨by simp, by simp⟩

theorem push_bit_terms_spec (first m : Usize) (out : alloc.vec.Vec (alloc.vec.Vec (Usize × Usize)))
    (hf : first.val ≤ m.val) (hm : m.val ≤ 2 ^ 12) (ho : out.val.length ≤ 2 ^ 12) :
    nizk.push_bit_terms first m out ⦃ o => termsV o.val =
      termsV out.val ++ (List.range' first.val (m.val - first.val)).map fun r => [(r, r)] ⦄ := by
  have um := usize_max_ge
  unfold nizk.push_bit_terms nizk.push_bit_terms_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec (alloc.vec.Vec (Usize × Usize)) × Usize) => 2 ^ 12 - p.2.val)
    (fun p => ∃ n, p.2.val = first.val + n ∧ p.2.val ≤ m.val ∧
      termsV p.1.val = termsV out.val ++ (List.range' first.val n).map fun r => [(r, r)])
  · rintro ⟨o, j⟩ ⟨n, h1, h3, h4⟩
    dsimp only at h1 h3 h4 ⊢
    unfold nizk.push_bit_terms_loop.body
    split
    · have hl : o.val.length = out.val.length + n := by simpa using congrArg List.length h4
      step with alloc.vec.from_elem_spec (BuiltinClone (Usize × Usize)) (j, j) 1#usize rfl as ⟨v, hv⟩
      step as ⟨o2, ho2⟩
      step as ⟨j1, hj1⟩
      refine ⟨⟨n + 1, by omega, by scalar_tac, ?_⟩, by scalar_tac⟩
      rw [ho2, List.range'_concat, List.map_append, ← List.append_assoc, ← h4, termsV, List.map_append]
      simp [hv, h1]
    · have : n = m.val - first.val := by scalar_tac
      simp only [WP.spec_ok]; exact this ▸ h4
  · exact ⟨0, rfl, hf, by simp⟩

theorem spectral_len_spec (g : params.Group) (h : Usize) :
    nizk.spectral_len g h ⦃ r => r.val = if g.spectral then h.val else 0 ⦄ := by
  unfold nizk.spectral_len; split <;> simp [*]

end Sylvanite.Impl
