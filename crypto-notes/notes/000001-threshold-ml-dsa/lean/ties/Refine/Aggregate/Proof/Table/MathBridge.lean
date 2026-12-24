import Aggregate.Outer.Statement.Verifier
import Refine.Aggregate.Proof.Table.MathPoints
open Aggregate.Iop.Fields

open Finset

namespace Refine.Aggregate.Terms

open Aggregate.Iop

section Eq
variable {E : Type} [Field E]

theorem eqv_split (a b : ℕ) (p : ℕ → E) (h : ℕ) {l : ℕ} (hl : l < 2 ^ a) :
    eqv (a + b) p (2 ^ a * h + l) = eqv a p l * eqv b (drop a p) h := by
  unfold eqv
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun k hk => by
      rw [Nat.testBit_two_pow_mul_add _ hl, if_pos (mem_range.1 hk)]
  · exact prod_congr rfl fun k _ => by
      rw [Nat.testBit_two_pow_mul_add _ hl, if_neg (show ¬ a + k < a by omega),
        Nat.add_sub_cancel_left]; rfl

theorem eqv_congr {n : ℕ} {p q : ℕ → E} (h : ∀ k < n, p k = q k) (j : ℕ) :
    eqv n p j = eqv n q j :=
  prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]

theorem eqv_drop_congr {n a m : ℕ} {p q : ℕ → E} (h : ∀ k < m, p k = q k) (hm : a + n ≤ m)
    (j : ℕ) : eqv n (drop a p) j = eqv n (drop a q) j :=
  eqv_congr (fun k hk => h (a + k) (by omega)) j

theorem sum_filter_ite {α : Type} (l : List α) (q : α → Bool) (g : α → E) :
    ((l.filter q).map g).sum = (l.map fun a => if q a then g a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : q a <;> simp [h, ih]

omit [Field E] in
theorem TermList.Formed.term {L : TermList E} (h : L.Formed) {t : Term E} (ht : t ∈ L.terms) :
    ((L.tplOf t).rb = 5 ∨ (L.tplOf t).rb = 6) ∧
      (∀ x ∈ (L.tplOf t).entries, x.1 < 4 ∧ x.2.1 < 2 ^ (L.tplOf t).rb ∧ x.2.2.1 < 64) ∧
      ∀ i < t.run.len, t.run.r0 + t.run.sr * i < 2 ^ (L.M - (L.tplOf t).rb) ∧
        t.run.c0 + t.run.sc * i < 2 ^ (L.MU - 6) := by
  obtain ⟨-, -, -, -, -, hp, hts⟩ := h
  obtain ⟨-, htp, -, hr, hc, -⟩ := hts t ht
  have hm : L.tplOf t ∈ L.tpls := by
    rw [tplOf, List.getD_eq_getElem _ _ htp]; exact List.getElem_mem _
  refine ⟨(hp _ hm).1, (hp _ hm).2, fun i hi => ⟨?_, ?_⟩⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_lt hr
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_lt hc

theorem TermList.Formed.value_congr {L : TermList E} (h : L.Formed) {P Q : ℕ → E}
    (e : ∀ k < L.MU + L.M + 2 + L.lty, P k = Q k) : L.value P = L.value Q := by
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hrb := (h.term ht).1
  have h6 := h.1
  have hM := h.2.2.1
  unfold termValue tplValue runValue
  rw [eqv_drop_congr e le_rfl]
  congr 2
  · refine congrArg _ (List.map_congr_left fun x _ => ?_)
    rw [eqv_drop_congr e (by omega), eqv_drop_congr e (by omega),
      eqv_congr (fun k hk => e k (by omega))]
  · refine List.map_congr_left fun i _ => ?_
    rw [eqv_drop_congr e (by omega), eqv_drop_congr e (by omega)]

end Eq

section Mstar
variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]

theorem mstar_congr (S : Sys K E E4) {P Q : ℕ → E4}
    (e : ∀ k < S.MU + S.M + 2 + S.lty, P k = Q k) : S.tab P = S.tab Q := by
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => ?_
  rw [eqv_drop_congr e le_rfl, eqv_drop_congr e (by omega), eqv_drop_congr e (by omega),
    eqv_congr (fun k hk => e k (by omega))]

theorem mlam_eq (S : Sys K E E4) (ρ : E) (P : ℕ → E) :
    S.tabLam ρ P = S.lam ρ (S.tab fun b => algebraMap E E4 (P b)) := by
  have lin : ∀ (z : E) (e : E4), S.lam ρ (algebraMap E E4 z * e) = z * S.lam ρ e := fun z e => by
    simp only [Sys.lam, ← Algebra.smul_def, map_smul, smul_eq_mul]; ring
  have add : ∀ {ι : Type} (s : Finset ι) (f : ι → E4),
      S.lam ρ (∑ i ∈ s, f i) = ∑ i ∈ s, S.lam ρ (f i) :=
    fun s f => by simp only [Sys.lam, map_sum, mul_sum, sum_add_distrib]
  have e : ∀ (n : ℕ) (p : ℕ → E) (j : ℕ),
      algebraMap E E4 (eqv n p j) = eqv n (fun b => algebraMap E E4 (p b)) j := fun n p j => by
    unfold eqv
    rw [map_prod]
    exact prod_congr rfl fun b _ => by split_ifs <;> simp
  simp only [Sys.tabLam, Sys.tab, add]
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => ?_
  rw [← lin, map_mul, map_mul, map_mul, e, e, e, e]; rfl

end Mstar

theorem tower_mlam (S : Sys Fields.K E2 Fields.E4) (h0 : S.p₀ = p0L)
    (h1 : S.p₁ = p1L) (ρ : E2) (P : ℕ → E2) :
    lam ρ (S.tab fun k => iota (P k)) = S.tabLam ρ P := by
  rw [mlam_eq, iota_eq, Sys.lam, h0, h1]; rfl

end Refine.Aggregate.Terms
