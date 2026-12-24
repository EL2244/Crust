import GyreHelped.Statement.Layer
import Common.Tools.Law
import Common.Channels.Proof.PadsLaw
/-! # Uniform vectors with a given sum

`fill P t` is uniform among the vectors that vanish off `P` and sum to `t` over `P`. So one member's value is uniform as long
as another member is left, and the rest is then uniform with the sum that is left. These are the facts about pads and
additive shares that the reduction of the signing layer uses. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped ENNReal

section Onto
variable {A A' B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup A'] [Fintype A'] [AddCommGroup B]
/-- An additive map onto a finite group carries the uniform law to the uniform law. -/
theorem map_unif_onto [Fintype B] (f : A →+ B) (hf : Surjective f) : (unif A).map f = unif B :=
  ext_mean fun g => by rw [mean_map]; exact Channels.Pads.mean_unif_onto f hf g
/-- The image of the uniform law under an additive map is uniform on its range. -/
theorem map_unif_range (f : A →+ B) (Z : AddSubgroup B) [Fintype Z] (h : f.range = Z) :
    (unif A).map f = (unif Z).map Subtype.val := by
  subst h
  rw [← map_unif_onto f.rangeRestrict f.rangeRestrict_surjective, PMF.map_comp]
  rfl
end Onto

variable {N : ℕ} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ]

/-- The vectors that vanish off `P` and sum to zero over `P`. -/
def zeroSum (Γ : Type) [AddCommGroup Γ] (P : Finset (Fin N)) : AddSubgroup (Fin N → Γ) where
  carrier := {p | (∀ j ∉ P, p j = 0) ∧ ∑ j ∈ P, p j = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => ⟨fun j hj => by simp [ha.1 j hj, hb.1 j hj], by simp [sum_add_distrib, ha.2, hb.2]⟩
  neg_mem' := fun {a} ha => ⟨fun j hj => by simp [ha.1 j hj], by simp [ha.2]⟩
omit [Fintype Γ] [Nonempty Γ] in
theorem mem_zeroSum {P : Finset (Fin N)} {p : Fin N → Γ} :
    p ∈ zeroSum Γ P ↔ (∀ j ∉ P, p j = 0) ∧ ∑ j ∈ P, p j = 0 := Iff.rfl

omit [Fintype Γ] [Nonempty Γ] in
theorem single_off {P : Finset (Fin N)} {m : Fin N} (hm : m ∈ P) (t : Γ) : ∀ j ∉ P, (Pi.single m t : Fin N → Γ) j = 0 :=
  fun _ hj => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hm hj).symm _
omit [Fintype Γ] [Nonempty Γ] in
theorem single_sum {P : Finset (Fin N)} {m : Fin N} (hm : m ∈ P) (t : Γ) : ∑ j ∈ P, (Pi.single m t : Fin N → Γ) j = t := by
  simp [Pi.single_apply, hm]

theorem fill_empty (t : Γ) : fill (∅ : Finset (Fin N)) t = PMF.pure 0 := by
  rw [fill, ← PMF.map_const (unif (Fin N → Γ)) (0 : Fin N → Γ)]
  congr 1

theorem fill_singleton (j : Fin N) (t : Γ) : fill {j} t = PMF.pure (Pi.single j t) := by
  rw [fill, ← PMF.map_const (unif (Fin N → Γ)) (Pi.single j t : Fin N → Γ)]
  congr 1
  funext p i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `fill P t` is a uniform vector of sum zero, moved by any vector on `P` of sum `t`. -/
theorem fill_eq {P : Finset (Fin N)} (hP : P.Nonempty) {t : Γ} {v : Fin N → Γ} (hv0 : ∀ j ∉ P, v j = 0)
    (hv : ∑ j ∈ P, v j = t) : fill P t = (unif (zeroSum Γ P)).map fun z => z.1 + v := by
  have hm : P.min' hP ∈ P := min'_mem P hP
  have hmin (j : Fin N) : P.min = (j : WithTop (Fin N)) ↔ j = P.min' hP := by
    rw [← coe_min' hP, WithTop.coe_eq_coe, eq_comm]
  generalize P.min' hP = m at hm hmin
  let φ : (Fin N → Γ) →+ (Fin N → Γ) := .mk' (fun p j => if j ∈ P then p j - (if j = m then ∑ i ∈ P, p i else 0) else 0)
    fun p p' => by
      funext j
      simp only [Pi.add_apply, sum_add_distrib]
      split_ifs <;> abel
  have hφ : φ.range = zeroSum Γ P := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨fun j hj => if_neg hj, ?_⟩
      show ∑ j ∈ P, (if j ∈ P then p j - (if j = m then ∑ i ∈ P, p i else 0) else 0) = 0
      rw [sum_congr rfl fun j hj => if_pos hj, sum_sub_distrib, sum_ite_eq' P m, if_pos hm, sub_self]
    · rintro ⟨h0, hs⟩
      refine ⟨z, funext fun j => ?_⟩
      show (if j ∈ P then z j - (if j = m then ∑ i ∈ P, z i else 0) else 0) = z j
      by_cases hj : j ∈ P
      · simp [hj, hs]
      · simp [hj, h0 j hj]
  have e1 : fill P t = ((unif (Fin N → Γ)).map φ).map fun z => z + Pi.single m t := by
    rw [fill, PMF.map_comp]
    congr 1
    funext p j
    show _ = (if j ∈ P then p j - (if j = m then ∑ i ∈ P, p i else 0) else 0) + (Pi.single m t : Fin N → Γ) j
    simp only [hmin]
    by_cases hj : j = m
    · subst hj; simp only [hm, if_true, Pi.single_eq_same]; abel
    · simp [hj]
  have hd : Pi.single m t - v ∈ zeroSum Γ P := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have : j ≠ m := fun e => hj (e ▸ hm)
      simp [this, hv0 j hj]
    · simp [sum_sub_distrib, hv, Pi.single_apply, hm]
  rw [e1, map_unif_range φ _ hφ, PMF.map_comp]
  conv_lhs => rw [← unif_map_equiv (Equiv.subRight (⟨_, hd⟩ : zeroSum Γ P)), PMF.map_comp]
  congr 1
  funext z
  show z.1 - (Pi.single m t - v) + Pi.single m t = z.1 + v
  abel

/-- The support of `fill P t`: the vectors that vanish off `P` and sum to `t` over `P`. -/
theorem mem_support_fill {P : Finset (Fin N)} (hP : P.Nonempty) {t : Γ} {p : Fin N → Γ} :
    p ∈ (fill P t).support ↔ (∀ j ∉ P, p j = 0) ∧ ∑ j ∈ P, p j = t := by
  obtain ⟨m, hm⟩ := hP
  have h0 := single_off hm t
  have hs := single_sum hm t
  rw [fill_eq ⟨m, hm⟩ h0 hs, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨z, -, rfl⟩
    exact ⟨fun j hj => by simp [z.2.1 j hj, h0 j hj], by simp only [Pi.add_apply, sum_add_distrib, z.2.2, hs, zero_add]⟩
  · rintro ⟨a, b⟩
    refine ⟨⟨p - Pi.single m t, fun j hj => by simp [a j hj, h0 j hj], ?_⟩, PMF.mem_support_uniformOfFintype _, by simp⟩
    simp only [Pi.sub_apply, sum_sub_distrib, b, hs, sub_self]
/-- Every value of `fill P t` vanishes off `P`. -/
theorem fill_off {P : Finset (Fin N)} {t : Γ} {p : Fin N → Γ} (hp : p ∈ (fill P t).support) {j : Fin N} (hj : j ∉ P) :
    p j = 0 := by
  obtain ⟨p', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hp
  exact if_neg hj
/-- Every value of `fill P t` sums to `t` over a nonempty `P`. -/
theorem fill_sum {P : Finset (Fin N)} (hP : P.Nonempty) {t : Γ} {p : Fin N → Γ} (hp : p ∈ (fill P t).support) :
    ∑ j ∈ P, p j = t := ((mem_support_fill hP).1 hp).2

/-- Adding a vector on `P` adds its sum to the target. -/
theorem fill_add {P : Finset (Fin N)} (t : Γ) {v : Fin N → Γ} (hv : ∀ j ∉ P, v j = 0) :
    (fill P t).map (· + v) = fill P (t + ∑ i ∈ P, v i) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · have : v = 0 := funext fun j => hv j (notMem_empty j)
    simp [this, fill_empty, PMF.pure_map]
  have h0 := single_off hm t
  have hs := single_sum hm t
  rw [fill_eq ⟨m, hm⟩ h0 hs, fill_eq (v := Pi.single m t + v) ⟨m, hm⟩ (fun j hj => by simp [h0 j hj, hv j hj])
    (by simp only [Pi.add_apply, sum_add_distrib, hs]), PMF.map_comp]
  congr 1
  funext z
  simp [add_assoc]

/-- **One member first.** While another member is left, one member's value is uniform, and the rest is uniform with the sum
that is left. -/
theorem fill_split_add {P : Finset (Fin N)} {j : Fin N} (hj : j ∈ P) (hP : (P.erase j).Nonempty) (t : Γ) :
    fill P t = (unif Γ).bind fun u => (fill (P.erase j) (t - u)).map (· + Pi.single j u) := by
  obtain ⟨k, hk⟩ := hP
  have hkj : k ≠ j := ne_of_mem_erase hk
  have hkP : k ∈ P := mem_of_mem_erase hk
  let ψ : Γ × zeroSum Γ (P.erase j) →+ (Fin N → Γ) := .mk' (fun c => c.2.1 + Pi.single j c.1 - Pi.single k c.1)
    fun c c' => by simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, Pi.single_add]; abel
  have hψ : ψ.range = zeroSum Γ P := by
    ext z
    constructor
    · rintro ⟨⟨u, w⟩, rfl⟩
      have hwj : w.1 j = 0 := w.2.1 j (notMem_erase j P)
      refine ⟨fun i hi => ?_, ?_⟩
      · have a : i ≠ j := fun e => hi (e ▸ hj)
        have b : i ≠ k := fun e => hi (e ▸ hkP)
        show w.1 i + (Pi.single j u : Fin N → Γ) i - (Pi.single k u : Fin N → Γ) i = 0
        simp [a, b, w.2.1 i fun h => hi (mem_of_mem_erase h)]
      · show ∑ i ∈ P, (w.1 i + (Pi.single j u : Fin N → Γ) i - (Pi.single k u : Fin N → Γ) i) = 0
        have : ∑ i ∈ P, w.1 i = 0 := by rw [← add_sum_erase P _ hj, hwj, w.2.2, add_zero]
        simp [sum_sub_distrib, sum_add_distrib, this, Pi.single_apply, hj, hkP]
    · rintro ⟨a, b⟩
      refine ⟨(z j, ⟨z - Pi.single j (z j) + Pi.single k (z j), fun i hi => ?_, ?_⟩), ?_⟩
      · by_cases e : i = j
        · subst e; simp [hkj.symm]
        · have hi' : i ∉ P := fun h => hi (mem_erase.2 ⟨e, h⟩)
          have : i ≠ k := fun e' => hi' (e' ▸ hkP)
          simp [e, this, a i hi']
      · have : ∑ i ∈ P.erase j, z i = -z j := by
          rw [eq_neg_iff_add_eq_zero, sum_erase_add _ _ hj, b]
        simp [sum_sub_distrib, sum_add_distrib, this, Pi.single_apply, hkj, hkP]
      · show z - Pi.single j (z j) + Pi.single k (z j) + Pi.single j (z j) - Pi.single k (z j) = z
        abel
  have e : fill P t = ((unif (Γ × zeroSum Γ (P.erase j))).map ψ).map fun z => z + Pi.single k t := by
    rw [map_unif_range ψ _ hψ, PMF.map_comp, fill_eq ⟨j, hj⟩ (single_off hkP t) (single_sum hkP t)]
    rfl
  rw [e, unif_prod, PMF.map_bind, PMF.map_bind]
  congr 1
  funext u
  rw [fill_eq ⟨k, hk⟩ (single_off hk (t - u)) (single_sum hk (t - u))]
  simp only [PMF.map_comp]
  congr 1
  funext z
  show z.1 + Pi.single j u - Pi.single k u + Pi.single k t = z.1 + Pi.single k (t - u) + Pi.single j u
  rw [Pi.single_sub]
  abel
/-- The same, with the member's value set in place. -/
theorem fill_split {P : Finset (Fin N)} {j : Fin N} (hj : j ∈ P) (hP : (P.erase j).Nonempty) (t : Γ) :
    fill P t = (unif Γ).bind fun u => (fill (P.erase j) (t - u)).map (update · j u) := by
  rw [fill_split_add hj hP]
  congr 1
  funext u
  refine bind_congr_support _ fun c hc => ?_
  have h0 : c j = 0 := fill_off hc (notMem_erase j P)
  show PMF.pure (c + Pi.single j u) = PMF.pure (update c j u)
  congr 1
  funext i
  by_cases e : i = j
  · subst e; simp [h0]
  · simp [e]
/-- The value of one member is uniform when another member is left. -/
theorem fill_map_apply {P : Finset (Fin N)} {j : Fin N} (hj : j ∈ P) (hP : (P.erase j).Nonempty) (t : Γ) :
    (fill P t).map (· j) = unif Γ := by
  rw [fill_split hj hP, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (unif Γ)]
  congr 1
  funext u
  rw [PMF.map_comp, ← PMF.map_const (fill (P.erase j) (t - u)) u]
  congr 1
  funext c
  simp
/-- The mean form of `fill_split`, with the member's value moved by a known `a`: what the member sends, `a` plus its value,
is uniform, and the rest has the sum that is left. -/
theorem mean_fill_split {P : Finset (Fin N)} {j : Fin N} (hj : j ∈ P) (hP : (P.erase j).Nonempty) (t a : Γ)
    (F : (Fin N → Γ) → ℝ≥0∞) : mean (fill P t) F =
      mean (unif Γ) fun w => mean (fill (P.erase j) (t - (w - a))) fun c => F (update c j (w - a)) := by
  rw [fill_split hj hP, mean_bind, ← mean_unif_equiv (Equiv.subRight a)]
  simp only [mean_map, Equiv.subRight_apply]
/-- The members that are left after a set `A` has shown its values: one more member shows a uniform value while another is
left. -/
theorem fill_split_sdiff {P A : Finset (Fin N)} {j : Fin N} (hj : j ∈ P) (hA : j ∉ A) (hP : (P \ insert j A).Nonempty)
    (t : Γ) : fill (P \ A) t = (unif Γ).bind fun u => (fill (P \ insert j A) (t - u)).map (update · j u) := by
  rw [sdiff_insert] at hP ⊢
  exact fill_split (mem_sdiff.2 ⟨hj, hA⟩) hP t

end GyreHelped.Layer
