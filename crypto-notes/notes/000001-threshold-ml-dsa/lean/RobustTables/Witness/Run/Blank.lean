import RobustTables.Witness.Run.Replies
import SeedEngine.Proof.SharingTools
import Common.Tools.RingConj

/-! # The run for `u`: the form on points, when all named points are zero -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁]

/-- All named points that the form `u - r` reads are zero. -/
structure BlankGround (G : Y.Ground) : Prop where
  (s₁ : G.known.s₁ = 0) (s₂ : G.known.s₂ = 0) (r : G.offer.r = 0)
  named : ∀ a, (G.named a).x₁ = 0 ∧ (G.named a).x₂ = 0
/-- The map `twice` keeps points and slots, and doubles integers. This is the first part of the premises. -/
def Doubles (Y : X.Course) : Prop := (∀ j y, Y.twice (X.R.pts₂.x j * y) = X.R.pts₁.x j * Y.twice y) ∧
  (∀ s y, Y.twice (X.R.slot₂ s * y) = X.R.slot₁ s * Y.twice y) ∧ ∀ n : ℤ, Y.twice n = 2 * n

/-- The raised factors give the coefficient of the product, in any ring. -/
theorem raised_cross {R : Type} [CommRing R] {k : ℕ} (x s : Vec k ℤ) (c : Fin 256) :
    ∑ i : Fin (k * 256), raised c (fun i => (x i : R)) i * s i = (cross x s c : R) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, cross, Finset.sum_apply, Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Negacyclic.mul, Int.cast_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun e _ => ?_
  simp only [raised, Negacyclic.divNat_pair, Negacyclic.modNat_pair, Equiv.neg_apply, Negacyclic.conj, Negacyclic.elt, neg_add_eq_sub]
  by_cases h0 : e = 0
  · subst h0; simp
  · have : e ≤ c ↔ ¬ (-e).val + c.val < 256 := by
      have : e.val ≠ 0 := fun z => h0 (Fin.ext z)
      have := c.2; have := e.2
      simp only [Fin.le_def, Fin.neg_def]; omega
    by_cases h1 : e ≤ c
    · rw [if_neg (this.1 h1), if_pos h1, if_neg h0]; push_cast; ring
    · rw [if_pos (not_not.1 (mt this.2 h1)), if_neg h1, if_neg h0]; push_cast; ring
theorem raised_mul {R : Type} [CommRing R] {k : ℕ} (x : Vec k R) (n φ : R) (c : Fin 256) (i) : raised c (fun i => n * x i * φ) i = n * raised c x i * φ := by
  simp only [raised]; split_ifs <;> ring
theorem fill_zero {H R : Type} [CommRing R] (π : Points H R) (a : R) (B : Finset H) (v : R) (j : H) : π.fill a B v (fun _ => 0) j = v * π.phi a B (π.x j) := by
  simp [Points.fill]
/-- The doubled point of a value modulo `2^16` whose named points are zero. -/
theorem twice_fill (tw : Doubles Y) {s : X.R.Slot} (h : X.R.pts₂.Slot (X.R.slot₂ s)) (B : Finset p.Party) (n : ℤ) (j : p.Party) :
    Y.twice (X.R.pts₂.fill (X.R.slot₂ s) B n (fun _ => 0) j) = 2 * n * X.R.pts₁.phi (X.R.slot₁ s) B (X.R.pts₁.x j) := by
  have e := (Points.Shares.map_add (π' := X.R.pts₁) Y.twice tw.1 (tw.2.1 s) (Points.shares_fill h Set.univ B n fun _ => 0)).eq_fill (Y.isSlot s)
    (Set.subset_univ _) (j := j) trivial
  rw [e, Points.fill_congr _ _ _ (y' := fun _ => 0) fun l hl => by rw [Points.fill_mem h _ _ hl, map_zero], fill_zero, tw.2.2]

/-- **The form on the points of `j`, when all named points are zero,** is `u φ² - r φ`, for the value `φ` at `j` of the polynomial with zeros on the named
holders and the value 1 at the slot. -/
theorem form_blank {ε : ℝ} (hR : X.R.Ok ε) (tw : Doubles Y) {G : Y.Ground} (z : BlankGround G) (C' : Finset p.Party) (j : p.Party) (a : Name) (c : Fin 256) :
    G.form C' j a c = X.R.up₁ (product (G.under.x a) G.under.s c) * X.R.pts₁.phi (X.R.slot₁ (Y.slotOf a)) C' (X.R.pts₁.x j) ^ 2 -
      X.R.up₁ (G.under.r a c) * X.R.pts₁.phi (X.R.slot₁ (Y.slotOf a)) C' (X.R.pts₁.x j) := by
  have f {v} := fill_zero X.R.pts₁ (X.R.slot₁ (Y.slotOf a)) C' v j
  have t n := twice_fill tw (hR.slots (Y.slotOf a)).2.2 C' n j
  have e {k : ℕ} (x s : Vec k ℤ) (φ n : X.R.R₁) : ∑ i, raised c (fun i => n * x i * φ) i * (s i * φ) = n * cross x s c * φ ^ 2 := by
    rw [← raised_cross, mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by rw [raised_mul]; ring
  have e₁ := e (G.under.x a).1 G.under.s.1 (X.R.pts₁.phi (X.R.slot₁ (Y.slotOf a)) C' (X.R.pts₁.x j)) 1
  simp only [one_mul] at e₁
  simp only [Ground.form, Ground.key, Ground.nonce, Ground.cover, z.s₁, z.s₂, z.r, (z.named a).1, (z.named a).2, Pi.zero_apply, Pi.zero_def, f, t]
  rw [e₁, e, map_intCast, show product (G.under.x a) G.under.s c = cross (G.under.x a).1 G.under.s.1 c + 2 * cross (G.under.x a).2 G.under.s.2 c from rfl]
  push_cast; ring

end RobustTables.Witness.Run
