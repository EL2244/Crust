import Refine.Aggregate.Proof.Load.MathList
import Refine.Aggregate.Proof.Load.MathVal
import Refine.Aggregate.Proof.Table.MathTerms
open Refine.Aggregate.Terms

namespace Refine.Aggregate.Packed

open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Fidelity.Tie

noncomputable def toTpl (p : ℕ × List REntry) : Template E4 :=
  ⟨p.1, p.2.map fun x => (x.sel, x.r, x.c, val4 x.e)⟩

noncomputable def toTerm (t : RTerm) : Terms.Term E4 :=
  ⟨t.ty, t.tpl, ⟨t.r0, t.sr, t.c0, t.sc, t.len⟩, val4 t.coef⟩

noncomputable def toLst (R : RList) : TermList E4 :=
  ⟨R.mu, R.m, R.lty, R.dims, R.tpls.map toTpl, R.terms.map toTerm⟩

theorem toLst_tplOf (R : RList) (t : RTerm) :
    (toLst R).tplOf (toTerm t) = toTpl (R.tpls.getD t.tpl (0, [])) := by
  simp only [TermList.tplOf, toLst, toTerm, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases R.tpls[t.tpl]? <;> rfl

theorem tplValue_toLst (R : RList) (P : ℕ → E4) (p : ℕ × List REntry) :
    (toLst R).tplValue (toTpl p) P = tplVal R.mu R.m P p := by
  simp only [TermList.tplValue, tplVal, toTpl, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  simp only [Function.comp, toLst]
  rw [mul_comm, mul_assoc (val4 x.e), mul_assoc (val4 x.e)]

theorem value_toLst (R : RList) (P : ℕ → E4) : (toLst R).value P = R.value P := by
  unfold TermList.value RList.value
  rw [show (toLst R).terms = R.terms.map toTerm from rfl, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp, TermList.termValue, toLst_tplOf, RList.termVal]
  rw [tplValue_toLst]
  rfl

theorem value_toLst_ofTie (L : Terms) (P : ℕ → E4) : (toLst (ofPlain L)).value P = listing L P := by
  rw [value_toLst, value_ofTie]

theorem formed_term {R : RList} (h : R.formed = true) {t : RTerm} (ht : t ∈ R.terms) :
    ∃ d p, R.dims[t.ty]? = some d ∧ R.tpls[t.tpl]? = some p ∧ p.1 = d.2.2 ∧ 1 ≤ t.len ∧ t.len ≤ 2 ^ 30 ∧
      t.r0 + t.sr * (t.len - 1) < 2 ^ (d.2.1 - d.2.2) ∧ t.c0 + t.sc * (t.len - 1) < 2 ^ (d.1 - 6) := by
  simp only [RList.formed, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 t ht
  simp only [List.getElem?_toArray, List.getElem?_map] at this
  cases hd : R.dims[t.ty]? <;> cases hp : R.tpls[t.tpl]? <;> simp [hd, hp, termOk] at this
  exact ⟨_, _, rfl, rfl, this.1.1.1.1, this.1.1.1.2, by simpa using this.1.1.2, this.1.2, this.2⟩

theorem formed_dim {R : RList} (h : R.formed = true) {d : ℕ × ℕ × ℕ} (hd : d ∈ R.dims) :
    6 ≤ d.1 ∧ d.1 ≤ R.mu ∧ d.2.2 ≤ d.2.1 ∧ d.2.1 ≤ R.m ∧ (d.2.2 = 5 ∨ d.2.2 = 6) := by
  simp only [RList.formed, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.1.2 d hd
  simp only [RList.dimOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  tauto

theorem formed_stacked {R : RList} (h : R.formed = true) : (toLst R).Stacked := by
  have h' := h
  simp only [RList.formed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h7⟩, -⟩ := h'
  have h6 : 6 ≤ R.mu := by
    have : 0 < R.dims.length := by rw [h5]; positivity
    have := formed_dim h (List.getElem_mem this)
    omega
  refine ⟨⟨h6, h2, h3, h4, h1, ?_, ?_⟩, h5⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h7 q hq
    simp only [tplOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨(this.2 y hy).1.1, (this.2 y hy).1.2, (this.2 y hy).2⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨d, p, hd, hp, e, l, l', r, c⟩ := formed_term h hu
    have dd := formed_dim h (List.mem_of_getElem? hd)
    have a := (List.getElem?_eq_some_iff.1 hd).1
    have b := (List.getElem?_eq_some_iff.1 hp).1
    rw [toLst_tplOf]
    simp only [List.getD_eq_getElem?_getD, hp, Option.getD_some]
    refine ⟨a, by simpa [toLst, toTerm] using b, l, ?_, ?_, l'⟩
    · exact lt_of_lt_of_le r (Nat.pow_le_pow_right (by omega) (by simp only [toLst, toTpl]; omega))
    · exact lt_of_lt_of_le c (Nat.pow_le_pow_right (by omega) (by simp only [toLst]; omega))

end Refine.Aggregate.Packed
