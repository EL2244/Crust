import ExactTest.RingForms
import ExactTest.SubsetSumHash

/-! Many rows answered from shared pools: the distances add. -/
open Finset
open scoped Classical
namespace ExactLinearTest

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (A : Ω' → Prop) :
    prob A = prob fun ω => A (e ω) := by
  rw [prob_eq, prob_eq, Fintype.card_congr e]
  congr 2
  exact (card_equiv e fun ω => by simp).symm

variable {X G : Type} [Fintype X] [Fintype G]

/-- H is a universal hash with key a. -/
def Universal {K : Type} [Fintype K] (H : K → X → G) : Prop :=
  ∀ x x', x' ≠ x → #{a | H a x' = H a x} * Fintype.card G ≤ Fintype.card K

omit [Fintype X] in
theorem Universal.prod {K : Type} [Fintype K] {H : K → X → G} (h : Universal H) (Y : Type)
    [Fintype Y] : Universal fun a : K × Y => H a.1 := fun x x' hne => by
  have : ({a | H a.1 x' = H a.1 x} : Finset (K × Y)) = ({a | H a x' = H a x} : Finset K) ×ˢ univ := by
    ext a; simp
  rw [this, card_product, card_univ, Fintype.card_prod, mul_right_comm]
  exact Nat.mul_le_mul_right _ (h x x' hne)

/-- Swap of the last two factors. -/
def swp (K A B : Type) : (K × A) × B ≃ (K × B) × A :=
  ⟨fun y => ((y.1.1, y.2), y.1.2), fun y => ((y.1.1, y.2), y.1.2), fun _ => rfl, fun _ => rfl⟩
/-- Head and tail. -/
def cns (K A : Type) (N : ℕ) : (K × A) × (Fin N → A) ≃ K × (Fin (N + 1) → A) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl K) (Fin.consEquiv fun _ => A))

theorem leftover_many [Nonempty X] [Nonempty G] (N : ℕ) : ∀ (K : Type) [Fintype K] [Nonempty K]
    (H : Fin N → K → X → G) (_ : ∀ j, Universal (H j)) (E : K → (Fin N → G) → Prop),
    |(prob (fun y : K × (Fin N → X) => E y.1 fun j => H j y.1 (y.2 j)) : ℝ)
      - prob (fun y : K × (Fin N → G) => E y.1 y.2)|
      ≤ N * (1 / 2 * √(Fintype.card G / Fintype.card X)) := by
  induction N with
  | zero =>
    intro K _ _ H _ E
    rw [prob_equiv (Equiv.prodCongr (Equiv.refl K) (Equiv.ofUnique (Fin 0 → X) (Fin 0 → G)))
      (fun y => E y.1 y.2)]
    have : (fun y : K × (Fin 0 → X) => E y.1 fun j => H j y.1 (y.2 j)) = fun y => E y.1
        (Equiv.ofUnique (Fin 0 → X) (Fin 0 → G) y.2) := by
      funext y; congr 1; exact Subsingleton.elim _ _
    rw [this]; simp
  | succ N ih =>
    intro K _ _ H hu E
    have h1 := ih (K × X) (fun j a => H j.succ a.1) (fun j => (hu j.succ).prod X)
      fun a g => E a.1 (Fin.cons (H 0 a.1 a.2) g)
    have h2 := (adv_le_sdist (fun a : K × (Fin N → G) => H 0 a.1)
      fun a g => E a.1 (Fin.cons g a.2)).trans (leftover _ ((hu 0).prod _))
    have e1 : prob (fun y : K × (Fin (N + 1) → X) => E y.1 fun j => H j y.1 (y.2 j))
        = prob fun y : (K × X) × (Fin N → X) =>
          E y.1.1 (Fin.cons (H 0 y.1.1 y.1.2) fun j => H j.succ y.1.1 (y.2 j)) := by
      rw [prob_equiv (cns K X N)]
      congr 1; funext y; congr 1; funext j
      cases j using Fin.cases <;> rfl
    have e2 : prob (fun y : (K × X) × (Fin N → G) => E y.1.1 (Fin.cons (H 0 y.1.1 y.1.2) y.2))
        = prob fun y : (K × (Fin N → G)) × X => E y.1.1 (Fin.cons (H 0 y.1.1 y.2) y.1.2) :=
      prob_equiv (swp _ _ _) _
    have e3 : prob (fun y : K × (Fin (N + 1) → G) => E y.1 y.2)
        = prob fun y : (K × (Fin N → G)) × G => E y.1.1 (Fin.cons y.2 y.1.2) :=
      prob_equiv ((swp _ _ _).trans (cns K G N)) _
    rw [e2] at h1
    rw [e1, e3]
    refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast; ring

/-- **All planted rows at once.** c pools of M values and one value a*, all shown to the test E.
Answer j is a sum over a fresh uniform subset of pool row(j), plus a* if star(j). The N answers are
within N (1/2) sqrt(|G| 2^-M) of uniform. -/
theorem pools_leftover [AddCommGroup G] (c M N : ℕ) (row : Fin N → Fin c) (star : Fin N → Bool)
    (E : (Fin c → Fin M → G) × G → (Fin N → G) → Prop) :
    |(prob (fun y : ((Fin c → Fin M → G) × G) × (Fin N → Finset (Fin M)) =>
        E y.1 fun j => ∑ i ∈ y.2 j, y.1.1 (row j) i + if star j then y.1.2 else 0) : ℝ)
      - prob (fun y : ((Fin c → Fin M → G) × G) × (Fin N → G) => E y.1 y.2)|
      ≤ N * (1 / 2 * √(Fintype.card G / 2 ^ M)) := by
  have := leftover_many N ((Fin c → Fin M → G) × G)
    (fun j a (S : Finset (Fin M)) => ∑ i ∈ S, a.1 (row j) i + if star j then a.2 else 0)
    (fun j S S' hne => by
      have h1 := card_comp (AddMonoidHom.mk' (fun a : (Fin c → Fin M → G) × G => a.1 (row j))
        fun _ _ => rfl) (fun v => ⟨(fun _ => v, 0), rfl⟩) fun v => ∑ i ∈ S', v i = ∑ i ∈ S, v i
      have h2 := subset_card (G := G) S' S hne
      simp only [add_left_inj]
      simp only [AddMonoidHom.mk'_apply] at h1
      refine Nat.le_of_mul_le_mul_right (le_of_eq ?_) (Fintype.card_pos (α := Fin M → G))
      rw [mul_right_comm, h1, mul_right_comm, h2, mul_comm]) E
  simpa using this

/-- With |G| = q^n, q = 2^l and M = n l + 512, each row costs 2^-257. -/
theorem pools_number (n l : ℕ) (hG : Fintype.card G = (2 ^ l) ^ n) :
    1 / 2 * √(Fintype.card G / 2 ^ (n * l + 512) : ℝ) = 1 / 2 ^ 257 := by
  have : ((Fintype.card G : ℕ) : ℝ) / 2 ^ (n * l + 512) = (1 / 2 ^ 256) ^ 2 := by
    rw [hG, ← pow_mul, mul_comm l n, pow_add, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div,
      div_self (by positivity), div_pow, one_pow, ← pow_mul]
  rw [this, Real.sqrt_sq (by positivity), div_mul_div_comm, one_mul, ← pow_succ']

end ExactLinearTest
