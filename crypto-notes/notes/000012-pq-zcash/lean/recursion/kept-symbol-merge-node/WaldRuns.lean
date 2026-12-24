import Mathlib
open Finset Classical
set_option linter.unusedSectionVars false
/-! The sum in Lemma 6(c), by Wald's identity, for every finite horizon N of i.i.d. trials.
The bound is K-1+s when a race is entered from a trial that shows at most s values.
Lemma 6 is the case s = 1. -/
namespace Wald
variable {Tr V : Type*} [Fintype Tr] [Fintype V] {N : ℕ}
noncomputable def wt (q : Tr → ℝ) (f : Fin N → Tr) : ℝ := ∏ i, q (f i)
lemma wt_sum (q : Tr → ℝ) (h1 : ∑ t, q t = 1) : ∑ f : Fin N → Tr, wt q f = 1 := by
  unfold wt
  have := Finset.prod_univ_sum (fun _ : Fin N => (univ : Finset Tr)) (fun _ t => q t)
  simp only [Fintype.piFinset_univ, h1, prod_const_one] at this
  exact this.symm
lemma indep (q : Tr → ℝ) (h1 : ∑ t, q t = 1) (n : Fin N) (B : (Fin N → Tr) → Prop) (C : Tr → Prop)
    (hB : ∀ f t, B (Function.update f n t) ↔ B f) :
    (∑ t, if C t then q t else 0) * (∑ f, if B f then wt q f else 0) =
      ∑ f, if B f ∧ C (f n) then wt q f else 0 := by
  let σ : Tr × (Fin N → Tr) → Tr × (Fin N → Tr) := fun p => (p.2 n, Function.update p.2 n p.1)
  have inv : Function.Involutive σ := fun p => by simp [σ]
  have w : ∀ (f : Fin N → Tr) t, q (f n) * wt q (Function.update f n t) = q t * wt q f := by
    intro f t; unfold wt
    rw [← mul_prod_erase univ _ (mem_univ n), ← mul_prod_erase univ (fun i => q (f i)) (mem_univ n)]
    have : ∏ i ∈ univ.erase n, q (Function.update f n t i) = ∏ i ∈ univ.erase n, q (f i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [this]; simp only [Function.update_self]; ring
  rw [sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp inv.toPerm, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp only [Function.Involutive.coe_toPerm, σ, hB]
  by_cases b : B f <;> by_cases c : C (f n) <;> simp [b, c, w, ← sum_mul, h1]
variable (sh : Tr → Finset (V × Bool)) (K s : ℕ)
noncomputable def seen (f : Fin N → Tr) (n : Fin N) : Finset V :=
  (univ.filter (· < n)).biUnion fun i => (sh (f i)).image Prod.fst
/-- Race(v) has not stopped before trial n, so it pays trial n -/
def running (v : V) (n : Fin N) (f : Fin N → Tr) : Prop :=
  (∀ i < n, (v, true) ∉ sh (f i)) ∧ ((seen sh f n).erase v).card < K
def entry (v : V) (t : Tr) : Prop := ((sh t).image Prod.fst).card ≤ s ∧ (v, true) ∈ sh t
/-- trials paid by Race(v) within the horizon -/
noncomputable def trials (v : V) (f : Fin N → Tr) : ℕ := (univ.filter fun n => running sh K v n f).card
lemma hits (f : Fin N → Tr) :
    (univ.filter fun p : V × Fin N => running sh K p.1 p.2 f ∧ entry sh s p.1 (f p.2)).card
      ≤ K - 1 + s := by
  set H := univ.filter fun p : V × Fin N => running sh K p.1 p.2 f ∧ entry sh s p.1 (f p.2)
  rcases H.eq_empty_or_nonempty with h | hne
  · simp [h]
  obtain ⟨⟨v, n⟩, hp, hmax⟩ := H.exists_max_image Prod.snd hne
  have mem : ∀ p ∈ H, running sh K p.1 p.2 f ∧ entry sh s p.1 (f p.2) := fun p h => (mem_filter.1 h).2
  obtain ⟨r, e⟩ := mem _ hp
  have inj : Set.InjOn Prod.fst (H : Set (V × Fin N)) := fun a ha b hb h => by
    refine Prod.ext h ?_
    rcases lt_trichotomy a.2 b.2 with l | l | l
    · exact absurd (h ▸ (mem a ha).2.2) ((mem b hb).1.1 _ l)
    · exact l
    · exact absurd (h ▸ (mem b hb).2.2) ((mem a ha).1.1 _ l)
  have sub : ∀ p ∈ H, p.1 ∈ (seen sh f n).erase v ∪ (sh (f n)).image Prod.fst := fun p h => by
    rcases (hmax p h).lt_or_eq with l | l
    · refine mem_union_left _ (mem_erase.2 ⟨fun e => r.1 _ l (e ▸ (mem p h).2.2), ?_⟩)
      simp only [seen, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨p.2, l, _, (mem p h).2.2, rfl⟩
    · refine mem_union_right _ (mem_image.2 ⟨(p.1, true), ?_, rfl⟩)
      have := (mem p h).2.2
      simp only at l; rwa [l] at this
  have c := card_le_card_of_injOn Prod.fst sub inj
  have := card_union_le ((seen sh f n).erase v) ((sh (f n)).image Prod.fst)
  have := r.2; have := e.1
  simp only at *; omega
/-- sum_v A_v E[N_v] <= K-1+s, uniformly in the horizon N -/
theorem wald (q : Tr → ℝ) (hq : ∀ t, 0 ≤ q t) (h1 : ∑ t, q t = 1) :
    ∑ v, (∑ t, if entry sh s v t then q t else 0) *
      (∑ f : Fin N → Tr, wt q f * trials sh K v f) ≤ ((K - 1 + s : ℕ) : ℝ) := by
  have w0 : ∀ f : Fin N → Tr, 0 ≤ wt q f := fun f => prod_nonneg fun i _ => hq _
  have e : ∀ v, (∑ t, if entry sh s v t then q t else 0) *
      (∑ f : Fin N → Tr, wt q f * trials sh K v f) =
      ∑ n : Fin N, ∑ f, if running sh K v n f ∧ entry sh s v (f n) then wt q f else 0 := by
    intro v
    have : (∑ f : Fin N → Tr, wt q f * trials sh K v f) =
        ∑ n : Fin N, ∑ f, if running sh K v n f then wt q f else 0 := by
      rw [sum_comm]; refine sum_congr rfl fun f _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
    rw [this, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    convert indep q h1 n (running sh K v n) (entry sh s v) fun f t => ?_
    have u : ∀ i < n, Function.update f n t i = f i := fun i hi => Function.update_of_ne hi.ne _ _
    have : seen sh (Function.update f n t) n = seen sh f n :=
      biUnion_congr rfl fun i hi => by rw [u i (mem_filter.1 hi).2]
    unfold running; rw [this]
    exact and_congr_left' (forall₂_congr fun i hi => by rw [u i hi])
  simp only [e]
  rw [← Fintype.sum_prod_type', sum_comm]
  calc _ ≤ ∑ f : Fin N → Tr, ((K - 1 + s : ℕ) : ℝ) * wt q f := by
        refine sum_le_sum fun f _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hits sh K s f) (w0 f)
    _ = _ := by rw [← mul_sum, wt_sum q h1, mul_one]
end Wald
#print axioms Wald.wald
