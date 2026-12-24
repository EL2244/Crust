import Rust.NunatakStatelessKeygen.Funs.Engine
import Refine.StatelessKeygen.Proof.Extension
import Refine.Stateless.Proof.Wipes
/-! # Points and weights -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii)
open Refine.Nunatak (Rule)

open Finset ControlFlow
open Refine.Nunatak (set_at slice_read vec_read)

@[step] theorem end_values_spec : engine.END_VALUES ⦃ r => r.val = 48 ⦄ := by
  have := degree
  unfold engine.END_VALUES
  step as ⟨r, e⟩
  omega
@[step] theorem half_spec : engine.HALF ⦃ r => r.val < q ∧ (r.val : Fq) = 1 / 2 ⦄ := by
  have hQ := Mldsa.Q_val
  unfold engine.HALF
  step as ⟨r, e⟩
  have : r.val = 4190209 := by rw [e, hQ]
  rw [this]
  refine ⟨by norm_num [q], ?_⟩
  have two : (2 : Fq) ≠ 0 := by decide
  rw [eq_div_iff two]
  decide
@[step] theorem point_spec (i : Usize) (h : i.val < 4) : engine.point i ⦃ r => r.val < q ∧ (r.val : Fq) = point i.val ⦄ := by
  unfold engine.point
  step as ⟨j, e⟩
  have e1 : j.val = i.val := by rw [e]; simp; omega
  have : (core.num.U32.wrapping_add j 1#u32).val = i.val + 1 := by
    rw [core.num.U32.wrapping_add_val_eq, e1, Mldsa.size32]; simp; omega
  rw [this]
  exact ⟨by rw [Mldsa.q_val]; omega, by simp [point]⟩
theorem pow_inv (x : Fq) : x ^ (q - 2) = x⁻¹ := by
  by_cases z : x = 0
  · rw [z, inv_zero, zero_pow (by norm_num [q])]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show q - 2 + 1 = q - 1 by norm_num [q], ZMod.pow_card_sub_one_eq_one z]
@[step] theorem inverse_spec (x : U32) (hx : x.val < q) : engine.inverse x ⦃ r => r.val < q ∧ (r.val : Fq) = (x.val : Fq)⁻¹ ⦄ := by
  have hQ := Mldsa.Q_val
  unfold engine.inverse
  step as ⟨e, he⟩
  have he' : e.val = q - 2 := by rw [he, hQ]
  unfold engine.inverse_loop
  refine loop.spec_decr_nat (fun s => s.2.2.val) (fun s => s.1.val < q ∧ s.2.1.val < q ∧
    (s.1.val : Fq) * (s.2.1.val : Fq) ^ s.2.2.val = (x.val : Fq)⁻¹) _ _ _ ?_ ⟨by simp [q], hx, by simp [he', pow_inv]⟩
  rintro ⟨r, b, n⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [engine.inverse_loop.body]
  refine branch_spec (fun c => ?_) fun c => ?_
  · have c' : 0 < n.val := by scalar_tac
    step as ⟨i, ei⟩
    have ei' : i.val = n.val % 2 := by rw [ei]; simp [Nat.and_one_is_mod]
    refine spec_bind (Pₘ := fun r' : U32 => r'.val < q ∧ (r'.val : Fq) = r.val * (b.val : Fq) ^ (n.val % 2))
      (branch_spec (fun d => ?_) fun d => ?_) fun r' hr => ?_
    · have : n.val % 2 = 1 := by rw [← ei', d]; rfl
      exact spec_mono (Mldsa.mul_spec r b h1 h2) fun _ h => ⟨h.1, by rw [h.2, this, pow_one]⟩
    · have : n.val % 2 = 0 := by
        have : i.val ≠ 1 := fun h => d (UScalar.eq_of_val_eq h)
        omega
      exact (spec_ok _).2 ⟨h1, by rw [this, pow_zero, mul_one]⟩
    · step with Mldsa.mul_spec b b h2 h2 as ⟨b', b1, b2⟩
      step as ⟨n', en⟩
      have en' : n'.val = n.val / 2 := by rw [en, Nat.shiftRight_eq_div_pow]
      refine ⟨hr.1, b1, ?_, by omega⟩
      rw [hr.2, b2, en', ← h3, ← sq, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]
  · have : n.val = 0 := by scalar_tac
    exact (spec_ok _).2 ⟨h1, by rw [← h3, this, pow_zero, mul_one]⟩
@[step] theorem weight_spec (l j : Usize) (hl : l.val < 4) (hj : j.val < 4) :
    engine.weight l j ⦃ r => r.val < q ∧ (r.val : Fq) = phi l.val j.val ⦄ := by
  unfold engine.weight
  step as ⟨a, a1, a2⟩
  step as ⟨b, b1, b2⟩
  step as ⟨c, c1, c2⟩
  step as ⟨d, d1, d2⟩
  step as ⟨e, e1, e2⟩
  step as ⟨r, r1, r2⟩
  exact ⟨r1, by rw [r2, c2, e2, a2, b2, d2, phi, div_eq_mul_inv]⟩
@[step] theorem label_spec (kind : Slice U8) (a : Std.Array U8 64#usize) (n : U32) (h : kind.val.length ≤ 2 ^ 20) :
    engine.label kind a n ⦃ r => (∀ s, bytes kind.val = ascii s → bytes r.val = Calls.label s (bytes a.val) n.val) ∧
      r.val.length = kind.val.length + 76 ⦄ := by
  have := usize_big
  unfold engine.label
  step as ⟨c, e⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨s, es⟩
  have ls : s.val = a.val := by rw [es]; simp
  have la : a.val.length = 64 := a.property
  step with code_fixed_spec c1 s (by rw [l1, e, ls, la]; simp; omega) as ⟨c2, e2, l2⟩
  step with code_number_spec c2 n (by rw [l2, l1, e, ls, la]; simp; omega) as ⟨c3, e3, l3⟩
  refine ⟨fun t ht => by rw [e3, e2, e1, e, ls, ht]; simp [Calls.label], by rw [l3, l2, l1, e, ls, la]; simp; omega⟩
@[step] theorem lagrange_spec (W : Slice Usize) (h : Usize) (x : U32) (hW : ∀ i ∈ W.val, i.val < 4) (hh : h.val < 4)
    (hx : x.val < q) : engine.lagrange W h x ⦃ r => r.val < q ∧ (r.val : Fq) = weight (nats W.val) h.val x.val ⦄ := by
  unfold engine.lagrange engine.lagrange_loop
  let I (k : ℕ) (s : U32 × U32) : Prop := s.1.val < q ∧ s.2.val < q ∧
    (s.1.val : Fq) = ((((nats W.val).take k).filter (· ≠ h.val)).map fun k => (x.val : Fq) - point k).prod ∧
    (s.2.val : Fq) = ((((nats W.val).take k).filter (· ≠ h.val)).map fun k => point h.val - point k).prod
  refine spec_bind (index_loop _ I (I W.val.length) _ _ _ (by simp) ⟨by simp [q], by simp [q], by simp, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨t, b⟩ hk e ⟨h1, h2, h3, h4⟩
    have hk' : k.val < W.val.length := by simpa using hk
    have tk : (nats W.val).take (k.val + 1) = (nats W.val).take k.val ++ [(W.val[k.val]!).val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk'), getElem!_pos W.val _ hk']; simp [nats]
    have lt : (W.val[k.val]!).val < 4 := by rw [getElem!_pos W.val _ hk']; exact hW _ (List.getElem_mem hk')
    simp only [engine.lagrange_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨i, ei⟩
    refine branch_spec (fun c => ?_) fun c => ?_
    · have ne : (W.val[k.val]!).val ≠ h.val := by rw [← ei]; scalar_tac
      step with slice_read as ⟨i1, ei1⟩
      step with point_spec i1 (ei1 ▸ lt) as ⟨p, p1, p2⟩
      step as ⟨d, d1, d2⟩
      step as ⟨t', t1, t2⟩
      step as ⟨o, o1, o2⟩
      step with slice_read as ⟨i2, ei2⟩
      step with point_spec i2 (ei2 ▸ lt) as ⟨p', p1', p2'⟩
      step as ⟨d', d1', d2'⟩
      step as ⟨b', b1, b2⟩
      refine ⟨_, rfl, t1, b1, ?_, ?_⟩
      · rw [tk, List.filter_append, List.filter_cons_of_pos (by simpa using ne)]
        simp only [List.filter_nil, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [← h3, t2, d2, p2, ei1]
      · rw [tk, List.filter_append, List.filter_cons_of_pos (by simpa using ne)]
        simp only [List.filter_nil, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        rw [← h4, b2, d2', o2, p2', ei2]
    · have eq : (W.val[k.val]!).val = h.val := by rw [← ei]; scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, h1, h2, ?_, ?_⟩ <;>
        rw [tk, List.filter_append, List.filter_cons_of_neg (by simpa using eq), List.filter_nil, List.append_nil]
      exacts [h3, h4]
  · rintro it it' ⟨t, b⟩ e h
    simp only [engine.lagrange_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨t, b⟩ ⟨h1, h2, h3, h4⟩
    rw [List.take_of_length_le (by simp)] at h3 h4
    step with inverse_spec b h2 as ⟨i, i1, i2⟩
    step with Mldsa.mul_spec t i h1 i1 as ⟨r, r1, r2⟩
    exact ⟨r1, by rw [r2, i2, weight, div_eq_mul_inv, ← h3, ← h4]⟩
@[step] theorem least_spec (a b : Usize) : engine.least a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold engine.least
  exact branch_spec (fun c => (spec_ok _).2 (by scalar_tac)) fun c => (spec_ok _).2 (by scalar_tac)
/-- A loop that adds w times value i at each place i. -/
theorem scaled_loop (body : Span × Slice U32 → Result (ControlFlow (Span × Slice U32) (Slice U32))) (out : Slice U32)
    (f : ℕ → Fq) (ho : Low out.val)
    (hs : ∀ (i : Usize) it it' (x : Slice U32), i.val < x.val.length → x.val.length = out.val.length →
      nextOf it = ok (some i, it') → (x.val[i.val]!).val < q → body (it, x) ⦃ r =>
        ∃ v : U32, (v.val < q ∧ (v.val : Fq) = (x.val[i.val]!).val + f i.val) ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, out.len⟩, out) ⦃ r => Has out.val.length r.val fun i => (out.val[i]!).val + f i ⦄ := by
  refine index_loop body (fun k x => x.val.length = out.val.length ∧ (∀ j, k ≤ j → x.val[j]! = out.val[j]!) ∧
    ∀ j < k, (x.val[j]!).val < q ∧ (((x.val[j]!).val : ℕ) : Fq) = (out.val[j]!).val + f j) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    have hi' : i.val < x.val.length := by rw [h1]; simpa using hi
    refine spec_mono (hs i it it' x hi' h1 e (by rw [h2 _ le_rfl]; exact ho.get _)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simpa using h1, fun j hj => ?_, fun j hj => ?_⟩
    · rw [Slice.set_val_eq, set_at _ _ _ _ hi', if_neg (by omega), h2 j (by omega)]
    · rw [Slice.set_val_eq, set_at _ _ _ _ hi']
      split_ifs with c
      · rw [c, ← h2 _ le_rfl]; exact hv
      · exact h3 j (by omega)
  · rintro it it' x e ⟨h1, h2, h3⟩
    exact spec_mono (hd it it' x e) fun r er => ⟨x, er, has_of_get h1 fun j hj => h3 j (by simpa using hj)⟩
@[step] theorem add_scaled_spec (out : Slice U32) (w : U32) (v : Slice U32) (ho : Low out.val) (hw : w.val < q)
    (hv : Low v.val) (hl : out.val.length ≤ v.val.length) :
    engine.add_scaled out w v ⦃ r => Has out.val.length r.val fun i => (out.val[i]!).val + w.val * ((v.val[i]!).val : Fq) ⦄ := by
  unfold engine.add_scaled engine.add_scaled_loop
  refine scaled_loop _ out _ ho ?_ ?_
  · intro i it it' x hi hx e lo
    simp only [engine.add_scaled_loop.body, e, bind_tc_ok]
    step with slice_read as ⟨a, ea⟩
    step with slice_read v i (by omega) as ⟨b, eb⟩
    step with Mldsa.mul_spec w b hw (eb ▸ hv.get _) as ⟨m, m1, m2⟩
    step with Mldsa.add_spec a m (ea ▸ lo) m1 as ⟨s, s1, s2⟩
    step as ⟨y, ey⟩
    exact ⟨s, s1, by rw [s2, m2, ea, eb], by rw [ey]⟩
  · intro it it' x e
    simp only [engine.add_scaled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.StatelessKeygen
