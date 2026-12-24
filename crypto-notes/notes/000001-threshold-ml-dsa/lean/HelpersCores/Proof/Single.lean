import HelpersCores.Proof.Values
/-! # Single messages -/
noncomputable section
namespace HelpersCores
open Classical Finset Function Common
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]

section Pads
variable {M : Type} [AddCommGroup M] (d : J → J)
theorem padOf_add (P P' : J → J → J → M) (j : J) : padOf d (P + P') j = padOf d P j + padOf d P' j := by
  simp only [padOf, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun l _ => by split_ifs <;> abel
theorem padOf_apply {ι : Type} (P : J → J → J → ι → M) (j : J) (i : ι) : padOf d P j i = padOf d (fun a b c => P a b c i) j := by
  simp only [padOf, Finset.sum_apply]
  exact sum_congr rfl fun l _ => by split_ifs <;> rfl
/-- A table that is antisymmetric in the ends gives the plain sum over the other ends. -/
theorem padOf_of (F : J → J → J → M) (j : J) (h : ∀ l, F (d j) l j = -F (d j) j l) (h0 : F (d j) j j = 0) : padOf d F j = ∑ l, F (d j) j l :=
  sum_congr rfl fun l _ => by
    split_ifs with a b
    exacts [rfl, by rw [h, neg_neg], by rw [le_antisymm (not_lt.1 a) (not_lt.1 b), h0]]
/-- On any digests the pads take each vector with sum zero. -/
theorem pads_zero [Nonempty J] (e : J → M) (he : ∑ j, e j = 0) : ∃ P, ∀ j, padOf d P j = e j := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  refine ⟨fun _ a b => (if b = j₀ then e a else 0) - if a = j₀ then e b else 0, fun j => ?_⟩
  rw [padOf_of _ _ _ (fun l => (neg_sub ..).symm) (sub_self _), sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _)]
  split_ifs <;> simp [he]
/-- On different digests they take each vector. -/
theorem pads_split (hd : ¬ ∀ j l, d j = d l) (e : J → M) : ∃ P, ∀ j, padOf d P j = e j := by
  have other (j : J) : ∃ l, d l ≠ d j := by_contra fun z => hd fun a b => by
    push Not at z; rw [z a, z b]
  choose o ho using other
  refine ⟨fun D a b => (if D = d a ∧ b = o a then e a else 0) - if D = d b ∧ a = o b then e b else 0, fun j => ?_⟩
  rw [padOf_of _ _ _ (fun l => (neg_sub ..).symm) (sub_self _), sum_sub_distrib]
  have this (l : J) : ¬ (d j = d l ∧ j = o l) := fun z => ho l (z.2 ▸ z.1)
  simp [this]
/-- The pads of the signers in `T` take the values `e`, unless all have sent on one digest and the sum of `e` is not zero. -/
theorem pads_take [Nonempty J] (T : J → Prop) (e : J → M) (h : (∀ j l, d j = d l) → (∀ j, T j) → ∑ j, e j = 0) : ∃ P, ∀ j, T j → padOf d P j = e j := by
  by_cases one : ∀ j l, d j = d l
  · by_cases all : ∀ j, T j
    · exact (pads_zero d e (h one all)).imp fun P hP j _ => hP j
    · obtain ⟨j₁, h₁⟩ := not_forall.1 all
      obtain ⟨P, hP⟩ := pads_zero d (fun j => e j - if j = j₁ then ∑ l, e l else 0) (by simp)
      exact ⟨P, fun j hj => by rw [hP, if_neg (by rintro rfl; exact h₁ hj), sub_zero]⟩
  · exact (pads_split d one e).imp fun P hP j _ => hP j
end Pads

theorem single : Single := fun I J _ _ _ _ A π u u' h => by
  obtain ⟨j₀, h₀⟩ : ∃ j₀, j₀ ∈ π.third → u.v = u'.v := by
    by_cases all : ∀ j, j ∈ π.third
    · exact ⟨Classical.arbitrary J, fun _ => by simpa only [shown, if_pos all] using congrArg (·.2.2) h⟩
    · exact (not_forall.1 all).imp fun j hj z => absurd z hj
  let e (j : J) : Vec 5 Fq := u.z j - u'.z j + if j = j₀ then ∑ a, (u.y a - u'.y a) else 0
  let e' (j : J) : Vec 6 Fq := 2 • A.app (e j) + if j = j₀ then ∑ a, (u.v a - u'.v a) else 0
  have se : ∑ j, e j = ∑ a, u.y a + ∑ j, u.z j - (∑ a, u'.y a + ∑ j, u'.z j) := by
    simp only [e, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]; abel
  obtain ⟨P, hP⟩ := pads_take π.d (· ∈ π.third) e fun one all => by
    rw [se, sub_eq_zero]; simpa only [shown, if_pos (And.intro one all)] using congrArg (·.1) h
  choose P' hP' using fun i => pads_take π.d (i ∈ π.sent ·) (e' · i) fun one all => by
    have := congrFun (congrArg (·.2.1) h) i
    simp only [shown, if_pos (And.intro one all)] at this
    rw [← Finset.sum_apply]
    simp only [e', sum_add_distrib, ← smul_sum, ← app_sum, se, app_sub, sum_ite_eq', mem_univ, if_true, sum_sub_distrib, smul_sub]
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    linear_combination this
  let δ : Hidden I J := (fun a j => if j = j₀ then u'.y a - u.y a else 0, fun a j => if j = j₀ then u'.v a - u.v a else 0, P, fun a b c i => P' i a b c)
  refine Eq.trans ?_ (congrArg (PMF.map _) (unif_map_add δ))
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ω => ?_)
  have r (j) : ∑ a, (δ + ω).1 a j + u'.z j + e j = ∑ a, ω.1 a j + u.z j := by
    simp only [δ, e, Prod.fst_add, Pi.add_apply, sum_add_distrib]
    split_ifs <;> simp only [sum_sub_distrib, sum_const_zero] <;> abel
  refine Prod.ext (Prod.ext (funext fun a => ?_) (funext fun a => ?_)) (Prod.ext (funext fun j => ?_) (funext fun j => funext fun i => ?_)) <;>
    simp only [messages, comp_apply]
  · simp only [δ, Prod.fst_add, Pi.add_apply, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; abel
  · simp only [δ, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; abel
  · split_ifs with x
    · refine Prod.ext ?_ (funext fun a => ?_)
      · rw [← r, show (δ + ω).2.2.1 = P + ω.2.2.1 from rfl, padOf_add, hP j x]; dsimp only; abel
      · show _ = (if j = j₀ then u'.v a - u.v a else 0) + ω.2.1 a j
        split_ifs with z
        exacts [by rw [h₀ (z ▸ x), sub_self, zero_add], (zero_add _).symm]
    · rfl
  · split_ifs with x
    · have v : ∑ a, (δ + ω).2.1 a j + (if j = j₀ then ∑ a, (u.v a - u'.v a) else 0) = ∑ a, ω.2.1 a j := by
        simp only [δ, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
        split_ifs <;> simp only [sum_sub_distrib, sum_const_zero] <;> abel
      have p := hP' i j x
      rw [← r, ← v, show (δ + ω).2.2.2 = δ.2.2.2 + ω.2.2.2 from rfl, padOf_add, app_add]
      simp only [Pi.add_apply, padOf_apply π.d δ.2.2.2, smul_add, e'] at p ⊢
      rw [show padOf π.d (fun a b c => δ.2.2.2 a b c i) j = _ from p]; ring
    · rfl
theorem padded : Padded := fun J M _ _ _ _ _ d sent e e' h => by
  obtain ⟨δ, hδ⟩ := pads_take d (· ∈ sent) (e - e') fun one all => by simp only [Pi.sub_apply, sum_sub_distrib, h one all, sub_self]
  refine Eq.trans ?_ (congrArg (PMF.map _) (unif_map_add δ))
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun P => funext fun j => ?_)
  simp only [comp_apply, padOf_add]
  split_ifs with x
  exacts [by rw [hδ j x, Pi.sub_apply]; abel, rfl]
end HelpersCores
