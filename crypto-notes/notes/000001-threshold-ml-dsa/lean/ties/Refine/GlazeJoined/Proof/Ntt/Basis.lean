import Refine.GlazeJoined.Proof.Ntt.Fn
/-! # The basis of an interpolation -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (pol pol_cons eval_pol from_roots_pol over_root_spec quotient_at scaled_spec interp_new small_points_spec gaps_ne cast_ne eval_spec)
open Polynomial (C X)
open scoped Polynomial

theorem poly_eq (c : List F) : poly c = pol c := rfl
theorem coeff_poly (c : List F) (i : ℕ) : (poly c).coeff i = c.getD i 0 := by
  simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · exact (List.getD_eq_default _ _ (by omega)).symm
theorem coeffs_poly (c : List F) : coeffs c.length (poly c) = c := by
  rw [coeffs]; simp only [funext (coeff_poly c)]; exact range_getD c
theorem degree_poly (c : List F) : (poly c).degree < c.length :=
  (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by rw [coeff_poly]; exact List.getD_eq_default _ _ hm
theorem nodes_inj {n : ℕ} (hn : n ≤ 4096) : Set.InjOn (fun i => ((i + 1 : ℕ) : F)) (range n : Finset ℕ) := fun i hi j hj e => by
  by_contra q
  exact cast_ne (by have := mem_range.1 hi; omega) (by have := mem_range.1 hj; omega) (by omega) e
theorem degree_through {n : ℕ} (hn : n ≤ 4096) (v : List F) : (through n v).degree < n := by
  simpa [through] using Lagrange.degree_interpolate_lt (v.getD · 0) (nodes_inj hn)
theorem eval_through {n i : ℕ} (hn : n ≤ 4096) (v : List F) (hi : i < n) : (through n v).eval ((i + 1 : ℕ) : F) = v.getD i 0 := by
  have := Lagrange.eval_interpolate_at_node (s := range n) (v := fun i => ((i + 1 : ℕ) : F)) (v.getD · 0) (nodes_inj hn) (mem_range.2 hi)
  rw [through]; exact this
theorem through_eq {n : ℕ} (hn : n ≤ 4096) (v : List F) (p : F[X]) (hd : p.degree < n) (e : ∀ i < n, p.eval ((i + 1 : ℕ) : F) = v.getD i 0) :
    p = through n v :=
  Lagrange.eq_interpolate_of_eval_eq _ (nodes_inj hn) (by simpa using hd) fun i hi => e i (mem_range.1 hi)
/-- The polynomial that is one at i + 1. -/
abbrev unit (n i : ℕ) : F[X] := through n (.replicate i 0 ++ [1])
theorem unit_getD (i j : ℕ) : (List.replicate i (0 : F) ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), if_neg h.ne]; simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD]
  · rw [if_neg h.ne', List.getD_eq_default _ _ (by simp; omega)]
theorem through_sum {n : ℕ} (hn : n ≤ 4096) (v : List F) (m : ℕ) (hm : v.length ≤ m) : through n v = ∑ i ∈ range m, C (v.getD i 0) * unit n i := by
  refine (through_eq hn v _ ?_ fun j hj => ?_).symm
  · refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_)
    rw [Polynomial.C_mul']
    exact (Polynomial.degree_smul_le _ _).trans_lt (degree_through hn _)
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, eval_through hn _ hj, unit_getD, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_range]
    split
    · rfl
    · exact (List.getD_eq_default _ _ (by omega)).symm
theorem unit_eq {n i : ℕ} (hn : n ≤ 4096) (hi : i < n) {Q : List F} {a : F} (hl : Q.length = n)
    (h : ∏ j ∈ range n, (X - C ((j + 1 : ℕ) : F)) = (X - C ((i + 1 : ℕ) : F)) * pol Q + C a) :
    Q.map (· * (∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ)))⁻¹) = coeffs n (unit n i) := by
  have e : pol Q * C (∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ)))⁻¹ = unit n i := by
    refine through_eq hn _ _ ?_ fun j hj => ?_
    · rw [mul_comm, Polynomial.C_mul']
      exact (Polynomial.degree_smul_le _ _).trans_lt (hl ▸ degree_poly Q)
    · rw [unit_getD, Polynomial.eval_mul, Polynomial.eval_C]
      split
      · rename_i q; subst q
        rw [quotient_at hi (fun j => ((j + 1 : ℕ) : F)) h, mul_inv_cancel₀ (gaps_ne hn hi)]
      · rename_i q
        have z (k : ℕ) (hk : k < n) : (∏ j ∈ range n, (X - C ((j + 1 : ℕ) : F))).eval ((k + 1 : ℕ) : F) = 0 := by
          rw [Polynomial.eval_prod]; exact prod_eq_zero (mem_range.2 hk) (by simp)
        have a0 := z i hi
        have a1 := z j hj
        rw [h] at a0 a1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          zero_add] at a0 a1
        rw [a0, add_zero] at a1
        rw [(mul_eq_zero.1 a1).resolve_left (sub_ne_zero.2 (cast_ne (by omega) (by omega) (by omega))), zero_mul]
  rw [← e, coeffs, ← map_range_getD Q, hl]
  exact List.map_congr_left fun k _ => by rw [Polynomial.coeff_mul_C, ← poly_eq, coeff_poly]

open glaze_proof in
theorem based_new (v : Fps) (n : ℕ) (hn : n ≤ 4096) (h : Holds v.val ((List.range n).map fun i => ((i + 1 : ℕ) : F))) :
    poly.Interp.new v ⦃ ip => Based ip n ⦄ := by
  unfold poly.Interp.new
  have hl : v.val.length = n := by simpa using h.length
  have big := usize_big
  refine spec_bind (from_roots_pol (alloc.vec.Vec.deref v) _ (by simpa using h) (by simpa using hn)) ?_
  rintro master ⟨M, m1, m2, m3⟩
  simp only [List.length_map, List.length_range] at m2 m3
  have m4 : pol M = ∏ j ∈ range n, (X - C ((j + 1 : ℕ) : F)) := by
    rw [m3]; exact prod_congr rfl fun j hj => by rw [getD_map_range _ (mem_range.1 hj)]; simp
  have hv : v.len.val = n := by simp [hl]
  generalize v.len = N at *
  let gap (i : ℕ) := ∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ))
  let Good (i : ℕ) (w : Fps) : Prop := ∃ Q, Holds w.val Q ∧ Q.map (· * (gap i)⁻¹) = coeffs n (unit n i)
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec Fps × Fps => s.1.val.length = n ∧ (∀ i (hi : i < s.1.val.length), Good i s.1.val[i]) ∧
      Fn s.2.val n gap) ?_ ?_
  · unfold poly.Interp.new_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec Fps × Fps) => s.1.val.length = k ∧ (∀ i (hi : i < s.1.val.length), Good i s.1.val[i]) ∧
      Fn s.2.val k gap) _ _ _ _ (by simp) ⟨rfl, by simp, Fn.nil⟩ ?_ ?_
    · rintro i it it' ⟨b, d⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have l1 : i.val < v.val.length := by omega
      have ld := h3.length
      simp only [poly.Interp.new_loop0.body, e, bind_tc_ok]
      step as ⟨f, hf⟩
      have c1 : Canon f := hf ▸ h.canon l1
      have e1 : fp f = ((i.val + 1 : ℕ) : F) := by rw [hf, h.get l1, getD_map_range _ (by omega)]
      refine spec_bind (over_root_spec master.deref f N M (by simpa using m1) c1 (by omega)) ?_
      rintro q ⟨Q, a, q1, q2, q3⟩
      step as ⟨g, hg⟩
      have eg : g = f := by rw [hg, hf]
      subst eg
      step with eval_spec q.deref g Q (by simpa using q1) c1 as ⟨y, cy, ey⟩
      step as ⟨d', hd'⟩
      step as ⟨b', hb'⟩
      rw [m4, e1] at q3
      refine ⟨(b', d'), rfl, by simp [hb', h1], fun t ht => ?_, hd' ▸ h3.push cy ?_⟩
      · simp only [hb'] at ht ⊢
        by_cases c : t < b.val.length
        · rw [List.getElem_append_left c]; exact h2 t c
        · obtain rfl : t = i.val := by simp at ht; omega
          rw [List.getElem_append_right (by omega)]
          exact ⟨Q, by simpa using q1, unit_eq hn (by omega) (by omega) q3⟩
      · rw [ey, ← eval_pol, e1]
        exact quotient_at (by omega) (fun j => ((j + 1 : ℕ) : F)) q3
    · rintro it it' ⟨b, d⟩ e h
      simp only [poly.Interp.new_loop0.body, e, bind_tc_ok]
      rw [hv] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨b, d⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with Glaze.batch_inverse_spec d.slice h3 as ⟨s2, hs2⟩
    rw [Glaze.inverses_of (by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      exact gaps_ne hn (List.mem_range.1 hi)), List.map_map] at hs2
    have hd : Fn (⟨s2⟩ : Fps).val n fun i => (gap i)⁻¹ := hs2
    generalize (⟨s2⟩ : Fps) = den at *
    have ld := hd.length
    refine spec_bind (Pₘ := fun s : alloc.vec.Vec Fps => Grid s.val n n fun i => (unit n i).coeff) ?_ fun b2 hb => (spec_ok _).2 hb.rows
    unfold poly.Interp.new_loop1
    refine index_loop _ (fun k (s : alloc.vec.Vec Fps) => s.val.length = n ∧ ∀ i (hi : i < s.val.length),
      if i < k then Fn s.val[i].val n (unit n i).coeff else Good i s.val[i]) _ _ _ _ (by simp) ⟨h1, by simpa using h2⟩ ?_ ?_
    · rintro i it it' s hi e ⟨g1, g2⟩
      simp only [poly.Interp.new_loop1.body, e, bind_tc_ok]
      step as ⟨t, ht⟩
      step as ⟨f, hf⟩
      obtain ⟨c1, e1⟩ := hd.get (i := i.val) (by omega)
      rw [← hf] at c1 e1
      have := g2 i.val (by omega)
      rw [if_neg (by omega), ← ht] at this
      obtain ⟨Q, q1, q2⟩ := this
      step with scaled_spec t.deref f Q (by simpa using q1) c1 as ⟨t', ht'⟩
      step as ⟨y, bk, hy, hb⟩
      refine ⟨_, rfl, by simp [hb, g1], fun u hu => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      by_cases q : i.val = u
      · subst q
        rw [if_pos (by omega), if_pos rfl]
        rwa [e1, q2] at ht'
      · have := g2 u (by simpa [hb] using hu)
        rwa [if_neg q, if_congr (show u < i.val + 1 ↔ u < i.val by omega) rfl rfl]
    · rintro it it' s e ⟨g1, g2⟩
      simp only [poly.Interp.new_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g1, fun i hi => by have := g2 i hi; rwa [if_pos (by omega)] at this⟩

theorem interp_based (n : Usize) (hn : n.val ≤ 4096) : glaze_proof.poly.small_points 0#u64 n ⦃ v => glaze_proof.poly.Interp.new v ⦃ ip =>
    InterpIs ip n.val ∧ Based ip n.val ⦄ ⦄ :=
  spec_mono (small_points_spec n hn) fun v hv => by
    obtain ⟨ip, e, h⟩ := spec_imp_exists (interp_new v n.val hn hv)
    have := based_new v n.val hn hv
    rw [e] at this ⊢
    exact (spec_ok _).2 ⟨h, (spec_ok ip).1 this⟩

end Refine.GlazeJoined
