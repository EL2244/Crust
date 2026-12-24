import Refine.Freshet.Proof.DecodePoly
/-! # decode.rs: sums, products and quotients -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Polynomial ControlFlow
open Refine.RangeKeys (fq Red)
open Refine.RangeKeys (vidx sidx vmut vmut' vempty vpush vfill add_q sub_q mul_q inverse_spec)

theorem vat (v : alloc.vec.Vec U32) (i : Usize) (h : i.val < v.val.length) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val h]
theorem eq_zero_of_cast {a : U32} (h : a.val < q) (c : (a.val : Fq) = 0) : a = 0#u32 := by
  have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 c) h
  scalar_tac

theorem split_last {l : List U32} (h : 0 < l.length) : l = l.dropLast ++ [l[l.length - 1]!] := by
  rw [getElem!_pos l _ (by omega), ← List.getLast_eq_getElem (List.length_pos_iff.1 h), List.dropLast_concat_getLast]

theorem trim_spec (p : alloc.vec.Vec U32) (hp : Red p.val) : decode.trim p ⦃ r => Tight r.val ∧ polyOf r.val = polyOf p.val ⦄ := by
  unfold decode.trim decode.trim_loop
  refine loop.spec_decr_nat (fun s : alloc.vec.Vec U32 => s.val.length) (fun s => Red s.val ∧ polyOf s.val = polyOf p.val) _ _ p ?_
    ⟨hp, Eq.refl _⟩
  rintro s ⟨h1, h2⟩
  unfold decode.trim_loop.body
  rw [vempty, bind_tc_ok]
  by_cases c : s.val = []
  · rw [if_pos (by simp [c])]
    exact (WP.spec_ok _).2 ⟨by rw [c]; exact tight_nil, h2⟩
  rw [if_neg (by simp [c])]
  have hl := List.length_pos_iff.2 c
  step as ⟨i, hi⟩
  have ei : i.val = s.val.length - 1 := by simpa using hi
  step with vat as ⟨a, ha⟩
  rw [ei] at ha
  split
  · rename_i z
    step as ⟨o, t, _, ht⟩
    have e := split_last hl
    rw [← ha, z, ← ht] at e
    refine ⟨fun z hz => h1 z (by rw [e]; exact List.mem_append_left _ hz), by rw [← h2, e, polyOf_zero], ?_⟩
    rw [e]; simp
  · rename_i z
    exact (WP.spec_ok _).2 ⟨tight_of_last h1 fun c => z (ha.trans (eq_zero_of_cast (h1.get _) c)), h2⟩

theorem step_spec (p : alloc.vec.Vec U32) (x c : U32) (hp : Red p.val) (hx : x.val < q) (hc : c.val < q)
    (hl : p.val.length < Usize.max) : decode.step p x c ⦃ r => Red r.val ∧ r.val.length = p.val.length + 1 ∧
      polyOf r.val = polyOf p.val * (X - C (x.val : Fq)) + C (c.val : Fq) ⦄ := by
  unfold decode.step
  step with vpush as ⟨p1, e1, l1⟩
  step as ⟨k, hk⟩
  have ek : k.val = p.val.length := by scalar_tac
  apply spec_bind (Pₘ := fun r => Red r.val ∧ r.val.length = p.val.length + 1 ∧
    ∀ j, (r.val[j]!.val : Fq) = if j ≤ 0 then (p.val[j]!.val : Fq) else p.val[j - 1]!.val - x.val * p.val[j]!.val)
  · unfold decode.step_loop
    refine loop.spec_decr_nat (fun s => s.2.val) (fun s => s.2.val ≤ p.val.length ∧ Red s.1.val ∧ s.1.val.length = p.val.length + 1 ∧
      ∀ j, (s.1.val[j]!.val : Fq) = if j ≤ s.2.val then (p.val[j]!.val : Fq) else p.val[j - 1]!.val - x.val * p.val[j]!.val) _ _ _ ?_
      ⟨ek.le, e1 ▸ hp.append (by simp [Red]), l1, fun j => ?_⟩
    · rintro ⟨s, k⟩ ⟨h0, h1, h2, h3⟩
      dsimp only at h0 h1 h2 h3 ⊢
      unfold decode.step_loop.body
      split
      · have : 0 < k.val := by scalar_tac
        step as ⟨i, hi⟩
        step with vat as ⟨a, ha⟩
        step with vat as ⟨b, hb⟩
        step with mul_q x b hx (hb ▸ h1.get _) as ⟨u, u1, u2⟩
        step with sub_q a u (ha ▸ h1.get _) u1 as ⟨w, w1, w2⟩
        step with vmut' as ⟨z, back, _, hz⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, hz w ▸ h1.set _ w1, by simp [hz, h2], fun j => ?_, by omega⟩
        rw [hz, get_set (by omega)]
        split
        · subst_vars
          rw [if_neg (by omega), w2, u2, h3, h3, if_pos (by omega), if_pos le_rfl, hi]
        · rw [h3]; exact if_congr (by omega) rfl rfl
      · have : k.val = 0 := by scalar_tac
        exact (WP.spec_ok _).2 ⟨h1, h2, this ▸ h3⟩
    · dsimp only
      rw [e1, get_zero]
      split
      · rfl
      · rw [get_past (by omega), get_past (by omega)]; ring
  rintro r ⟨h1, h2, h3⟩
  step with vat as ⟨a, ha⟩
  step with mul_q x a hx (ha ▸ h1.get _) as ⟨u, u1, u2⟩
  step with sub_q c u hc u1 as ⟨w, w1, w2⟩
  step with vmut' as ⟨z, back, _, hz⟩
  refine ⟨hz w ▸ h1.set _ w1, by simp [hz, h2], ?_⟩
  ext j
  rw [polyOf_coeff, hz, get_set (by scalar_tac), mul_comm, coeff_add]
  cases j with
  | zero => rw [if_pos (by simp), w2, u2, ha, h3, if_pos (by simp), mul_coeff_zero, polyOf_coeff]; simp; ring
  | succ j => rw [if_neg (by simp), h3, if_neg (by omega), coeff_X_sub_C_mul, coeff_C_succ, polyOf_coeff, polyOf_coeff]; simp

theorem take_spec (a b : Slice U32) (c : U32) (k : Usize) (ha : Red a.val) (hb : Red b.val) (hc : c.val < q)
    (hl : b.val.length + k.val ≤ a.val.length) : decode.take a b c k ⦃ r => Red r.val ∧ r.val.length = a.val.length ∧
      polyOf r.val = polyOf a.val - monomial k.val (c.val : Fq) * polyOf b.val ⦄ := by
  unfold decode.take decode.take_loop
  refine index_loop _ (fun i (s : Slice U32) => Red s.val ∧ s.val.length = a.val.length ∧ polyOf s.val = polyOf a.val -
    monomial k.val (c.val : Fq) * ∑ j ∈ Finset.range i, monomial j (b.val[j]!.val : Fq)) _ _ _ _ (by simp) ⟨ha, rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi hn ⟨h1, h2, h3⟩
    have hi : i.val < b.val.length := by simpa using hi
    unfold decode.take_loop.body
    simp only [hn, bind_tc_ok]
    step as ⟨j, hj⟩
    step with sidx as ⟨u, hu⟩
    step with sidx as ⟨v, hv⟩
    step with mul_q c v hc (hv ▸ hb.get _) as ⟨w, w1, w2⟩
    step with sub_q u w (hu ▸ h1.get _) w1 as ⟨z, z1, z2⟩
    step as ⟨j', hj'⟩
    step as ⟨t, ht⟩
    have et : t.val = s.val.set j.val z := by simp [ht, hj, hj']
    refine ⟨_, rfl, et ▸ h1.set _ z1, by simp [et, h2], ?_⟩
    rw [et, polyOf_set (by omega), h3, Finset.sum_range_succ, mul_add, monomial_mul_monomial, z2, w2, hu, hv, hj, add_comm k.val,
      sub_sub_cancel_left, map_neg]
    ring
  · rintro it it' s hn hs
    unfold decode.take_loop.body
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.Freshet
