import QuorumLock.Proof.Span.Buckets
import QuorumLock.Proof.Span.BoundTwo
/-! # Patterns of votes -/
open Polynomial Finset
open scoped BigOperators

namespace QuorumLock.Poles

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
  [DecidableEq G]

def Sπ (π : G × (ι → Option G)) : Finset (Option ι) :=
  insert none ((univ.filter (fun i => (π.2 i).isSome)).image some)
def grpπ (π : G × (ι → Option G)) : Option ι → G
  | none => π.1
  | some i => (π.2 i).getD π.1

theorem mem_Sπ (π : G × (ι → Option G)) (a : Option ι) :
    a ∈ Sπ π ↔ a = none ∨ ∃ i, a = some i ∧ (π.2 i).isSome := by
  unfold Sπ
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, rfl, (Finset.mem_filter.1 hi).2⟩
  · rintro (h | ⟨i, rfl, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩

theorem small_relation_fractions {K D : ℕ} (x : ι → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (H : G → Fin K → F)
    (h : SmallRelation K D x H) :
    ∃ π : G × (ι → Option G), (∀ g, ∃ a ∈ Sπ π, grpπ π a = g) ∧ Nonempty (Wit K D x H (Sπ π) (grpπ π)) := by
  obtain ⟨S, grp, lam, hn, hlam, hmeet, _, hrel⟩ := h
  set π : G × (ι → Option G) := (grp none, fun i => if some i ∈ S then some (grp (some i)) else none)
  have hSπ : Sπ π = S := by
    ext a; rw [mem_Sπ]
    cases a with
    | none => simp [hn]
    | some i => by_cases hi : some i ∈ S <;> simp [π, hi]
  have hgrp : ∀ a ∈ S, grpπ π a = grp a := by
    intro a ha
    cases a with
    | none => rfl
    | some i => simp [grpπ, π, ha]
  have hinj := point_injOn x hx h0 S
  have hrow : ∀ (k : Fin (K + 1)) (i : Fin D), ∑ a ∈ S, lam a * mult (H (grp a)) k * point x a ^ (i : ℕ) = 0 := by
    intro k i
    have := congrFun (congrFun hrel k) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor, Pi.zero_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun a _ => by ring
  have hD : D ≤ S.card := by
    by_contra hc
    have hz := Interp.vandermonde_indep hinj (D := D) (by omega) lam (fun i hi => by
      have := hrow 0 ⟨i, hi⟩
      simpa [mult] using this)
    exact hlam none hn (hz none hn)
  obtain ⟨P, hP, hlamP, hPk⟩ := Interp.bad_relation hinj hD grp (fun k g => H g k) lam
    (fun i hi => by have := hrow 0 ⟨i, hi⟩; simpa [mult] using this)
    (fun k i hi => by
      have := hrow k.succ ⟨i, hi⟩
      simp only [mult, Fin.cons_succ] at this
      rw [← this])
  choose Pk hPkd hPkv using hPk
  refine ⟨π, fun g => ?_, ⟨{ P := P, Pk := Pk, hP := ?_, hPk := ?_, hnz := ?_, hval := ?_ }⟩⟩
  · obtain ⟨a, ha, hg⟩ := hmeet g
    exact ⟨a, hSπ ▸ ha, by rw [hgrp a ha, hg]⟩
  · rw [hSπ]; exact hP
  · intro k; rw [hSπ]; exact hPkd k
  · intro a ha
    rw [hSπ] at ha
    intro h0'
    apply hlam a ha
    rw [hlamP a ha, h0', mul_zero]
  · intro k a ha
    rw [hSπ] at ha
    rw [hgrp a ha]
    exact hPkv k a ha

theorem ceil_mul_ge (r m N : ℕ) (hN : 0 < N) : r * m ≤ (r * m + N - 1) / N * N := by
  have h1 := Nat.div_add_mod (r * m + N - 1) N
  have h2 := Nat.mod_lt (r * m + N - 1) hN
  rw [mul_comm ((r * m + N - 1) / N) N]
  generalize N * ((r * m + N - 1) / N) = X at *
  generalize r * m = Y at *
  omega

theorem exists_heavy_groups (S : Finset (Option ι)) (grp : Option ι → G) (hS : 0 < S.card) {K : ℕ} (e : Fin K → ℕ)
    (j : Fin K) :
    ∃ Gs : Finset G, Gs.card = needed (Fintype.card G) S.card e j ∧
      (Gs = univ ∨ partialSum e j + e j + 1 ≤ (S.filter (fun a => grp a ∈ Gs)).card) := by
  set r := Fintype.card G
  set t := needed r S.card e j
  by_cases ht : t = r
  · exact ⟨univ, by rw [Finset.card_univ, ht], Or.inl rfl⟩
  have htr : t < r := lt_of_le_of_ne (min_le_left _ _) ht
  have htdef : t = (r * (partialSum e j + e j + 1) + S.card - 1) / S.card := by
    rcases le_total r ((r * (partialSum e j + e j + 1) + S.card - 1) / S.card) with h | h
    · exfalso; apply ht; simp only [t, needed]; exact min_eq_left h
    · simp only [t, needed]; exact min_eq_right h
  set c : G → ℕ := fun g => (S.filter (fun a => grp a = g)).card
  obtain ⟨Gs, hcard, hsum⟩ := exists_top c t htr.le
  refine ⟨Gs, hcard, Or.inr ?_⟩
  have htot : ∑ g, c g = S.card := (Finset.card_eq_sum_card_fiberwise (f := grp) (t := univ)
    (fun a _ => Finset.mem_univ _)).symm
  have hGs : (S.filter (fun a => grp a ∈ Gs)).card = ∑ g ∈ Gs, c g := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := S.filter (fun a => grp a ∈ Gs)) (t := Gs) (f := grp)
      (fun a ha => (Finset.mem_filter.1 ha).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun g hg => ?_
    congr 1; ext a; simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hg⟩, h2⟩
  rw [hGs]
  have hc := ceil_mul_ge r (partialSum e j + e j + 1) S.card hS
  rw [← htdef] at hc
  rw [htot] at hsum
  have hr : 0 < r := by omega
  have : r * (partialSum e j + e j + 1) ≤ r * ∑ g ∈ Gs, c g := by nlinarith
  exact Nat.le_of_mul_le_mul_left this hr

end QuorumLock.Poles
