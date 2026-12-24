import Adaptive.Statement.Session
import Adaptive.Proof.Views

namespace Adaptive.Session

open Finset

variable {N m d : ℕ} {L F V W X : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]

theorem order_nodup (as : List (Act N L F V)) : (order as).Nodup := by
  induction as with
  | nil => simp [order]
  | cons a as ih =>
    cases a with
    | commit => exact ih
    | respond => exact ih
    | corrupt i =>
      simp only [order]
      split
      · exact ih
      · rename_i hi
        rw [List.nodup_append]
        exact ⟨ih, by simp, by rintro a ha b hb rfl; simp at hb; exact hi (hb ▸ ha)⟩

theorem order_prefix (a : Act N L F V) (as : List (Act N L F V)) : order as <+: order (a :: as) := by
  cases a with
  | commit => exact List.prefix_rfl
  | respond => exact List.prefix_rfl
  | corrupt i =>
    simp only [order]
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

theorem mem_order (i : Fin N) (as : List (Act N L F V)) : i ∈ order (.corrupt i :: as) := by
  simp only [order]; split <;> simp [*]

/-- A numbering of a set that begins with a given list. -/
theorem numbering (S : Finset (Fin N)) (o : List (Fin N)) (hn : o.Nodup) (hs : ∀ i ∈ o, i ∈ S) (k : ℕ)
    (hk : S.card = k) :
    ∃ e : {i // i ∈ S} ≃ Fin k, ∀ o', o' <+: o → ∀ i : {i // i ∈ S},
      (i.1 ∈ o' → (e i).1 = o'.idxOf i.1) ∧ (i.1 ∈ o' ↔ (e i).1 < o'.length) := by
  let rest := (List.finRange N).filter fun i => i ∉ o ∧ i ∈ S
  let l := o ++ rest
  have hmem : ∀ i, i ∈ l ↔ i ∈ S := by
    intro i
    simp only [l, rest, List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro (a | a)
      · exact hs i a
      · exact a.2
    · intro a; by_cases b : i ∈ o <;> simp [a, b]
  have hnd : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨hn, (List.nodup_finRange _).filter _, ?_⟩
    rintro a ha b hb rfl
    simp [rest, ha] at hb
  have hlen : l.length = k := by
    rw [← List.toFinset_card_of_nodup hnd, ← hk]
    congr 1; ext i; simp [hmem]
  let g : {i // i ∈ S} → Fin k := fun i =>
    ⟨l.idxOf i.1, lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr ((hmem _).mpr i.2)) hlen⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => Subtype.ext ?_, by simp [hk]⟩
    exact (List.idxOf_inj ((hmem _).mpr a.2)).mp (congrArg Fin.val hab)
  refine ⟨Equiv.ofBijective g hg, fun o' hp i => ?_⟩
  obtain ⟨r, hr⟩ := hp.trans (List.prefix_append o rest)
  have hv : (Equiv.ofBijective g hg i).1 = (o' ++ r).idxOf i.1 := by rw [hr]; rfl
  rw [hv]
  refine ⟨fun h => List.idxOf_append_of_mem h, fun h => ?_, fun h => ?_⟩
  · rw [List.idxOf_append_of_mem h]; exact List.idxOf_lt_length_iff.mpr h
  · by_contra c
    rw [List.idxOf_append_of_notMem c] at h
    omega

variable (P : Setting N L F V W X)

omit [AddCommGroup W] in
/-- The shares at `m` distinct nonzero points are a bijective image of the higher coefficients. -/
theorem shares_bijective [Fintype V] (hi : Function.Injective P.point) (h0 : ∀ i, P.point i ≠ 0) (s : V)
    (β : Fin m → Fin N) (hβ : Function.Injective β) :
    Function.Bijective fun (a : Fin m → V) (j : Fin m) => share P s a (β j) := by
  classical
  rw [← Finite.injective_iff_bijective]
  intro a b hab
  let M : Matrix (Fin m) (Fin m) F := fun j k => P.point (β j) ^ (k.1 + 1)
  have hM : M = Matrix.diagonal (fun j => P.point (β j)) * Matrix.vandermonde fun j => P.point (β j) := by
    ext j k; simp [M, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_succ']
  have hdet : IsUnit M.det := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => h0 _)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (hi.comp hβ))
  have back : ∀ (x : Fin m → V) (i : Fin m), ∑ j, M⁻¹ i j • ∑ k, M j k • x k = x i := by
    intro x i
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul M hdet, Matrix.one_apply]
    simp
  funext i
  rw [← back a i, ← back b i]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  exact add_left_cancel (congrFun hab j)

omit [AddCommGroup W] in
/-- The weighted shares of a large enough set sum to the secret. -/
theorem weighted (hi : Function.Injective P.point) (ℓ : L) (hc : m < (P.signers ℓ).card) (s : V) (a : Fin m → V) :
    ∑ i ∈ P.signers ℓ, weight P ℓ i • share P s a i = s := by
  have pow : ∀ k, k ≤ m → ∑ i ∈ P.signers ℓ, weight P ℓ i * P.point i ^ k = (0 : F) ^ k := by
    intro k hk
    have h := Lagrange.eq_interpolate (s := P.signers ℓ) (v := P.point) (f := (Polynomial.X : Polynomial F) ^ k)
      hi.injOn (by rw [Polynomial.degree_X_pow]; exact_mod_cast lt_of_le_of_lt hk hc)
    have := congrArg (Polynomial.eval 0) h
    simp only [Lagrange.interpolate_apply, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C] at this
    rw [this]
    exact sum_congr rfl fun i _ => mul_comm _ _
  simp only [share, smul_add, sum_add_distrib, smul_sum, smul_smul]
  rw [← sum_smul, sum_comm]
  have h1 := pow 0 (Nat.zero_le _)
  simp only [pow_zero, mul_one] at h1
  rw [h1, one_smul, sum_eq_zero, add_zero]
  intro k _
  rw [← sum_smul, pow (k.1 + 1) k.2]
  simp

/-- A sum over the signers that are not corrupted splits into the core and the rest of the pool. -/
theorem split {M : Type} [AddCommMonoid M] {S : Finset (Fin N)} {ν n : ℕ} (e : {i // i ∈ S} ≃ Fin (m + ν))
    (o : List (Fin N)) (hn : n ≤ m) (he : ∀ i, i.1 ∈ o ↔ (e i).1 < n) (x : {i // i ∈ S} → M) :
    ∑ i with i.1 ∉ o, x i =
      ∑ k : Fin ν, x (e.symm (Fin.natAdd m k)) + ∑ j : Fin m with n ≤ j.1, x (e.symm (Fin.castAdd ν j)) := by
  rw [sum_filter, sum_filter, ← Equiv.sum_comp e.symm, Fin.sum_univ_add, add_comm]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [if_pos]
    rw [he]; simp; omega
  · refine sum_congr rfl fun j _ => ?_
    simp [he]

/-- For a fixed list of acts, one bijection of tapes serves each list whose corruptions begin the same way. -/
theorem matching [Fintype V] (hi : Function.Injective P.point) (h0 : ∀ i, P.point i ≠ 0) (hd : m ≤ d) (hm : d ≤ N)
    (hS : ∀ ℓ, (P.signers ℓ).card = m + P.core ℓ ∧ d < (P.signers ℓ).card) (s : V) (as : List (Act N L F V))
    (hA : (order as).length ≤ m) :
    ∃ φ : (((ℓ : L) → {i // i ∈ P.signers ℓ} → X) × (Fin d → V)) ≃
      (((L → Fin m → X) × (Fin d → V)) × ((ℓ : L) → Fin (P.core ℓ) → X)),
      ∀ t bs, order bs <+: order as → replay (real P s) t bs = replay (ideal P s) (φ t) bs := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨g, hg⟩ := numbering (univ : Finset (Fin (d + r))) (order as) (order_nodup as) (fun _ _ => mem_univ _)
    (d + r) (by simp)
  have he := fun ℓ => numbering (P.signers ℓ) (fallen P ℓ as) ((order_nodup as).filter _)
    (fun i h => by simpa using (List.mem_filter.mp h).2) _ (hS ℓ).1
  choose e he using he
  let β : Fin d → Fin (d + r) := fun j => (g.symm (Fin.castAdd r j)).1
  have hβ : Function.Injective β := fun a b h =>
    Fin.castAdd_injective _ _ (g.symm.injective (Subtype.ext h))
  let σ := Equiv.ofBijective _ (shares_bijective P hi h0 s β hβ)
  let φ : (((ℓ : L) → {i // i ∈ P.signers ℓ} → X) × (Fin d → V)) ≃
      (((L → Fin m → X) × (Fin d → V)) × ((ℓ : L) → Fin (P.core ℓ) → X)) :=
    { toFun := fun t => ((fun ℓ j => t.1 ℓ ((e ℓ).symm (Fin.castAdd _ j)), σ t.2),
        fun ℓ k => t.1 ℓ ((e ℓ).symm (Fin.natAdd m k)))
      invFun := fun u => (fun ℓ i => Fin.append (u.1.1 ℓ) (u.2 ℓ) (e ℓ i), σ.symm u.1.2)
      left_inv := fun t => by
        refine Prod.ext (funext fun ℓ => funext fun i => ?_) (by simp)
        obtain ⟨j, rfl⟩ := (e ℓ).symm.surjective i
        simp only [Equiv.apply_symm_apply]
        induction j using Fin.addCases <;> simp
      right_inv := fun u => by simp }
  refine ⟨φ, fun t => ?_⟩
  have hshare : ∀ o', o' <+: order as → ∀ i ∈ o', nth (σ t.2) (o'.idxOf i) = some (share P s t.2 i) := by
    intro o' hp i h
    have h1 := (hg o' hp ⟨i, mem_univ i⟩).1 h
    have h2 : o'.idxOf i < d := lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr h) ((hp.length_le.trans hA).trans hd)
    have h3 : Fin.castAdd r ⟨_, h2⟩ = g ⟨i, mem_univ i⟩ := Fin.ext h1.symm
    simp only [nth, dif_pos h2]
    congr 1
    show share P s t.2 (β _) = _
    simp only [β, h3, Equiv.symm_apply_apply]
  have main : ∀ bs : List (Act (d + r) L F V), order bs <+: order as →
      replay (real P s) t bs = replay (ideal P s) (φ t) bs := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons a bs ih =>
      intro hp
      have hp' := (order_prefix a bs).trans hp
      have hf : ∀ ℓ, fallen P ℓ bs <+: fallen P ℓ as := fun ℓ => hp'.filter _
      have hl : ∀ ℓ, (fallen P ℓ bs).length ≤ m := fun ℓ =>
        (List.length_filter_le _ _).trans (hp'.length_le.trans hA)
      have hin : ∀ ℓ (i : {i // i ∈ P.signers ℓ}), i.1 ∈ order bs ↔ (e ℓ i).1 < (fallen P ℓ bs).length := fun ℓ i => by
        rw [← (he ℓ _ (hf ℓ) i).2]; simp [fallen, i.2]
      simp only [replay]
      rw [ih hp']
      congr 2
      cases a with
      | commit ℓ =>
        simp only [real, ideal, simulator]
        congr 1
        exact split (e ℓ) _ (hl ℓ) (hin ℓ) fun i => P.commit (t.1 ℓ i)
      | respond ℓ c =>
        simp only [real, ideal, simulator]
        congr 1
        rw [sum_add_distrib, split (e ℓ) _ (hl ℓ) (hin ℓ) fun i => P.respond (t.1 ℓ i)]
        have all := congrArg c (weighted P hi ℓ (hS ℓ).2 s t.2)
        rw [map_sum, ← sum_filter_add_sum_filter_not _ (· ∈ order bs)] at all
        have a1 : ∑ i ∈ P.signers ℓ with i ∈ order bs,
            c (weight P ℓ i • (nth (φ t).1.2 ((order bs).idxOf i)).getD 0) =
            ∑ i ∈ P.signers ℓ with i ∈ order bs, c (weight P ℓ i • share P s t.2 i) :=
          sum_congr rfl fun i h => by
            rw [show (φ t).1.2 = σ t.2 from rfl, hshare _ hp' i (mem_filter.mp h).2]; rfl
        have a2 : ∑ i : {i // i ∈ P.signers ℓ} with i.1 ∉ order bs, c (weight P ℓ i.1 • share P s t.2 i.1) =
            ∑ i ∈ P.signers ℓ with i ∉ order bs, c (weight P ℓ i • share P s t.2 i) := by
          rw [sum_filter, sum_filter]
          exact sum_coe_sort (P.signers ℓ) fun i => if i ∉ order bs then c (weight P ℓ i • share P s t.2 i) else 0
        rw [a1, a2, ← all]
        show _ = _ + ∑ k, P.respond (t.1 ℓ ((e ℓ).symm (Fin.natAdd m k))) +
          ∑ j with (fallen P ℓ bs).length ≤ j.1, P.respond (t.1 ℓ ((e ℓ).symm (Fin.castAdd _ j))) - _
        abel
      | corrupt i =>
        simp only [real, ideal, simulator]
        congr 1
        · exact (hshare _ hp i (mem_order i bs)).symm
        · funext ℓ
          by_cases h : i ∈ P.signers ℓ
          · have hm' : i ∈ fallen P ℓ (.corrupt i :: bs) := by simp [fallen, h, mem_order]
            have hpf : fallen P ℓ (.corrupt i :: bs) <+: fallen P ℓ as := hp.filter _
            have h1 := (he ℓ _ hpf ⟨i, h⟩).1 hm'
            have h2 : (fallen P ℓ (.corrupt i :: bs)).idxOf i < m :=
              lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hm')
                ((List.length_filter_le _ _).trans (hp.length_le.trans hA))
            have h3 : Fin.castAdd (P.core ℓ) ⟨_, h2⟩ = e ℓ ⟨i, h⟩ := Fin.ext h1.symm
            simp only [dif_pos h, if_pos h, nth, dif_pos h2]
            congr 1
            show _ = t.1 ℓ ((e ℓ).symm _)
            rw [h3, Equiv.symm_apply_apply]
          · simp [h]
  exact main

omit [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] in
theorem cards [Fintype L] [DecidableEq L] [Fintype V] [Fintype X]
    (hS : ∀ ℓ, (P.signers ℓ).card = m + P.core ℓ ∧ d < (P.signers ℓ).card) :
    Fintype.card (((ℓ : L) → {i // i ∈ P.signers ℓ} → X) × (Fin d → V)) =
      Fintype.card (((L → Fin m → X) × (Fin d → V)) × ((ℓ : L) → Fin (P.core ℓ) → X)) := by
  simp only [Fintype.card_prod, Fintype.card_pi, prod_const, Fintype.card_coe, card_univ, Fintype.card_fin,
    fun ℓ => (hS ℓ).1, pow_add, prod_mul_distrib]
  ring

theorem claim : Claim := by
  intro N m d L F V W X _ _ _ _ _ _ _ _ P hi h0 hd hm hS s env n E hE
  refine chance_eq _ _ (fun as => (order as).length ≤ m) (cards P hS) (fun as hA => ?_) env n E hE
  obtain ⟨φ, hφ⟩ := matching P hi h0 hd hm hS s as hA
  exact ⟨φ, fun t => hφ t as List.prefix_rfl⟩

end Adaptive.Session
