import Whiteout.Proof.Smoothing.Defs
/-! # The slots of the ring -/

namespace Whiteout.Smoothing
open Real Finset Matrix
theorem zeta_pow_256 : (1753 : Base.Negacyclic.Fq) ^ 256 = -1 := by decide +kernel

theorem root_pow (j : Fin 256) : root j ^ 256 = -1 := by
  unfold root
  rw [← pow_mul, mul_comm, pow_mul, zeta_pow_256]
  exact Odd.neg_one_pow ⟨j, rfl⟩

theorem orderOf_zeta : orderOf (1753 : Base.Negacyclic.Fq) = 512 := by
  have h : orderOf (1753 : Base.Negacyclic.Fq) = 2 ^ (8 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [show (2 : ℕ) ^ 8 = 256 by norm_num, zeta_pow_256]
      decide +kernel
    · rw [show (2 : ℕ) ^ (8 + 1) = 256 * 2 by norm_num, pow_mul, zeta_pow_256]
      norm_num
  simpa using h

theorem root_injective : Function.Injective root := by
  intro i j h
  unfold root at h
  have hi := i.2
  have hj := j.2
  have := pow_injOn_Iio_orderOf (x := (1753 : Base.Negacyclic.Fq))
    (show 2 * (i : ℕ) + 1 ∈ Set.Iio (orderOf (1753 : Base.Negacyclic.Fq)) by rw [orderOf_zeta]; simp; omega)
    (show 2 * (j : ℕ) + 1 ∈ Set.Iio (orderOf (1753 : Base.Negacyclic.Fq)) by rw [orderOf_zeta]; simp; omega) h
  ext; omega
def slots (x : Base.Negacyclic.Rq) : Fin 256 → Base.Negacyclic.Fq := fun j => ∑ i : Fin 256, x i * root j ^ (i : ℕ)

theorem slots_add (a b : Base.Negacyclic.Rq) : slots (a + b) = slots a + slots b := by
  funext j; simp [slots, add_mul, Finset.sum_add_distrib]

theorem slots_sub (a b : Base.Negacyclic.Rq) : slots (a - b) = slots a - slots b := by
  funext j; simp [slots, sub_mul, Finset.sum_sub_distrib]
theorem slots_zero : slots 0 = 0 := by funext j; simp [slots]

theorem slots_sum {α : Type*} (s : Finset α) (g : α → Base.Negacyclic.Rq) :
    slots (∑ k ∈ s, g k) = ∑ k ∈ s, slots (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slots_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, slots_add, ih]

theorem slots_injective : Function.Injective slots := by
  intro a b h
  have h0 : slots (a - b) = 0 := by rw [slots_sub, h, sub_self]
  have := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := root) (v := a - b)
    root_injective (fun j => congrFun h0 j)
  exact sub_eq_zero.1 this

theorem slots_bijective : Function.Bijective slots :=
  Finite.injective_iff_bijective.1 slots_injective

theorem slots_rmul (a b : Base.Negacyclic.Rq) : slots (Base.Negacyclic.rmul a b) = slots a * slots b := by
  funext j
  exact Base.Negacyclic.rmul_eval (root j) (root_pow j) a b
theorem mem_IJ {J : Finset (Fin 256)} {x : Base.Negacyclic.Rq} : x ∈ IJ J ↔ ∀ j ∈ J, slots x j = 0 := Iff.rfl

open Classical in
theorem card_vanish {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [Zero F] (J : Finset ι) :
    #(univ.filter (fun y : ι → F => ∀ j ∈ J, y j = 0)) = Fintype.card F ^ (Fintype.card ι - #J) := by
  have h1 : univ.filter (fun y : ι → F => ∀ j ∈ J, y j = 0) =
      Fintype.piFinset (fun j : ι => if j ∈ J then ({0} : Finset F) else univ) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      split_ifs with hj
      · simpa using h j hj
      · exact Finset.mem_univ _
    · intro h j hj
      simpa [hj] using h j
  rw [h1, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have : univ.filter (fun j : ι => ¬ j ∈ J) = Jᶜ := by ext; simp
  rw [this, Finset.card_compl]

theorem card_filter_of_bij {α β : Type*} [Fintype α] [Fintype β] (e : α → β)
    (he : Function.Bijective e) (P : α → Prop) (R : β → Prop) [DecidablePred P] [DecidablePred R]
    (h : ∀ x, P x ↔ R (e x)) : #(univ.filter P) = #(univ.filter R) := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (h x).1 hx.2⟩
  · intro x _ y _ hxy; exact he.1 hxy
  · intro y hy
    obtain ⟨x, rfl⟩ := he.2 y
    rw [Finset.mem_filter] at hy
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h x).2 hy.2⟩, rfl⟩
theorem card_Fq : Fintype.card Base.Negacyclic.Fq = Base.Negacyclic.Q := ZMod.card Base.Negacyclic.Q

open Classical in
theorem card_IJ (J : Finset (Fin 256)) :
    #(univ.filter (fun x : Base.Negacyclic.Rq => x ∈ IJ J)) = Base.Negacyclic.Q ^ (256 - #J) := by
  have h1 := card_filter_of_bij slots slots_bijective (fun x : Base.Negacyclic.Rq => x ∈ IJ J)
    (fun y : Fin 256 → Base.Negacyclic.Fq => ∀ j ∈ J, y j = 0) (fun x => mem_IJ)
  have h2 := card_vanish (ι := Fin 256) (F := Base.Negacyclic.Fq) J
  rw [card_Fq, Fintype.card_fin] at h2
  rw [h1, ← h2]
  congr
end Whiteout.Smoothing
