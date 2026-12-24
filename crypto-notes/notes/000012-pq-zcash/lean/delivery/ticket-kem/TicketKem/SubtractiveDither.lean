import LatticeCommitment.Basic
import Mathlib.Data.ZMod.Basic

/-! Subtractive dither. -/
open Finset BigOperators FiniteLaw

namespace TicketKem

/-- (top part, low part) of an element of ZMod (p*k). -/
def quoRem (p k : ℕ) [NeZero p] [NeZero k] (y : ZMod (p * k)) : Fin p × Fin k :=
  (⟨y.val / k, by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne k))]; exact ZMod.val_lt y⟩,
   ⟨y.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne k))⟩)

theorem quoRem_bijective (p k : ℕ) [NeZero p] [NeZero k] : Function.Bijective (quoRem p k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp⟩
  simp only [quoRem, Prod.mk.injEq, Fin.mk.injEq] at h
  apply ZMod.val_injective
  rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, h.1, h.2]

section chain
variable {J : Type*} [Fintype J] [DecidableEq J] [PartialOrder J]
  {G : J → Type*} [∀ j, Fintype (G j)] [∀ j, AddCommGroup (G j)]

/-- x j depends only on the z i with i < j. -/
def Causal (x : (j : J) → ((i : J) → G i) → G j) : Prop :=
  ∀ j z z', (∀ i, i < j → z i = z' i) → x j z = x j z'

omit [DecidableEq J] in
theorem chain_bijective {x : (j : J) → ((i : J) → G i) → G j} (hx : Causal x) :
    Function.Bijective fun (z : (i : J) → G i) (j : J) => x j z + z j := by
  rw [← Finite.injective_iff_bijective]
  intro z z' h
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h1 : x j z + z j = x j z' + z' j := congrFun h j
    rw [hx j z z' ih] at h1
    exact add_left_cancel h1

/-- **Dither chain.** All dithered values along the chain are jointly uniform. J is any finite partial
order, so two children per level (J = levels x sides) are covered. -/
theorem dither_chain {x : (j : J) → ((i : J) → G i) → G j} (hx : Causal x) :
    IsUnif fun (z : (i : J) → G i) (j : J) => x j z + z j :=
  IsUnif.of_bijective (chain_bijective hx)

/-- After any per-level bijection (digits, rounding error) all pieces stay jointly uniform. -/
theorem dither_chain_split {x : (j : J) → ((i : J) → G i) → G j} (hx : Causal x)
    {A : J → Type*} [∀ j, Fintype (A j)] (e : ∀ j, G j → A j) (he : ∀ j, Function.Bijective (e j)) :
    IsUnif fun (z : (i : J) → G i) (j : J) => e j (x j z + z j) :=
  IsUnif.of_bijective ((Function.Bijective.piMap he).comp (chain_bijective hx))

/-- Independence from adversarial leaves ω of arbitrary law μ: expectations factor. -/
theorem dither_chain_indep {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    {x : Ω → (j : J) → ((i : J) → G i) → G j} (hx : ∀ ω, Causal (x ω))
    {A : J → Type*} [∀ j, Fintype (A j)] (e : ∀ j, G j → A j) (he : ∀ j, Function.Bijective (e j))
    (g : Ω → ((j : J) → A j) → ℝ) :
    ∑ ω, μ ω * 𝔼 z, g ω (fun j => e j (x ω j z + z j)) = ∑ ω, μ ω * 𝔼 a, g ω a :=
  Finset.sum_congr rfl fun ω _ => by rw [dither_chain_split (hx ω) e he (g ω)]
end chain

/-- Uniform on a product means mutually independent uniform coordinates. -/
theorem _root_.FiniteLaw.IsUnif.expect_prod {Ω J : Type*} [Fintype Ω] [Fintype J] [DecidableEq J] {A : J → Type*}
    [∀ j, Fintype (A j)] {f : Ω → (j : J) → A j} (hf : IsUnif f) (g : ∀ j, A j → ℝ) :
    𝔼 ω, ∏ j, g j (f ω j) = ∏ j, 𝔼 a, g j a := by
  rw [hf (fun a => ∏ j, g j (a j))]
  simp only [expect_eq, Finset.prod_div_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Fintype.card_pi]
  push_cast; rfl

/-- Causality cannot be dropped: a value that reads its own dither can cancel it. -/
theorem not_unif_of_reading_own_dither :
    ¬ IsUnif fun (z : Unit → ZMod 2) (j : Unit) => -z j + z j := by
  intro h
  have := h fun v => if v () = 0 then 1 else 0
  simp only [neg_add_cancel] at this
  rw [expect_eq, expect_eq, ← (Equiv.funUnique Unit (ZMod 2)).symm.sum_comp,
    ← (Equiv.funUnique Unit (ZMod 2)).symm.sum_comp] at this
  simp at this

#print axioms not_unif_of_reading_own_dither
#print axioms dither_chain
#print axioms dither_chain_split
#print axioms dither_chain_indep
#print axioms IsUnif.expect_prod
end TicketKem
