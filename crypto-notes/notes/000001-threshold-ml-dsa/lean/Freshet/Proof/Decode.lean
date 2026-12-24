import Freshet.Proof.Basic
/-! # Lemmas 1 and 2: base rows, decoded rows, one full digest and a certified salt -/
open Finset Polynomial
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace Freshet.Locks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {Party : Type} [Fintype Party] [DecidableEq Party]

theorem dealt_at_base (x : Party → F) (inj : Function.Injective x) (f : ℕ) (base : Finset Party)
    (rows : Party → Fin (f + 1) → F) (b : Party) (hb : b ∈ base) (y : F) :
    dealt x base rows (x b) y = evalRow (rows b) y := by
  unfold dealt
  rw [Finset.sum_eq_single b]
  · rw [lag_self x inj]; ring
  · intro b' _ hb'; rw [lag_other x base b b' hb (Ne.symm hb')]; ring
  · intro h; exact absurd hb h

/-- The row of the dealt polynomial at any point, as a coefficient array. -/
def rowAt {f : ℕ} (x : Party → F) (base : Finset Party) (rows : Party → Fin (f + 1) → F) (a : F) : Fin (f + 1) → F :=
  fun τ => ∑ b ∈ base, lag x base b a * rows b τ

theorem evalRow_rowAt {f : ℕ} (x : Party → F) (base : Finset Party) (rows : Party → Fin (f + 1) → F) (a y : F) :
    evalRow (rowAt x base rows a) y = dealt x base rows a y := by
  simp only [evalRow, rowAt, dealt, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun τ _ => by ring

theorem rowsAtBase_core : RowsAtBase (F := F) (Party := Party) := by
  intro x f C base hs rows b hb y
  exact dealt_at_base x hs.inj f base rows b hb y

theorem rowDecodes_core : RowDecodes (F := F) (Party := Party) := by
  intro x f C base hs rows j S v p hS hv hp y
  have hon : f + 1 ≤ (S.filter fun l => l ∉ C).card := by
    have h1 : (S.filter fun l => l ∈ C).card ≤ C.card := card_le_card fun l hl => (mem_filter.1 hl).2
    have h2 := Finset.card_filter_add_card_filter_not (s := S) (fun l => l ∈ C)
    have := hs.corrupt
    omega
  have key : p = rowAt x base rows (x j) := by
    refine row_ext_of_agree p _ ((S.filter fun l => l ∉ C).image x) ?_ fun y hy => ?_
    · rw [card_image_of_injective _ hs.inj]; exact hon
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
      obtain ⟨hlS, hlC⟩ := mem_filter.1 hl
      rw [hp l hlS, hv l hlS hlC, evalRow_rowAt]
  rw [key, evalRow_rowAt]

theorem certifiedSalt_core : CertifiedSalt (F := F) (Party := Party) := by
  intro x f C listed inj hN hC hcard φ φt h
  have hon : f + 1 ≤ (listed.filter fun i => i ∉ C).card := by
    have h1 : (listed.filter fun i => i ∈ C).card = (listed ∩ C).card := by
      rw [filter_mem_eq_inter]
    have h2 := Finset.card_filter_add_card_filter_not (s := listed) (fun i => i ∈ C)
    omega
  refine row_ext_of_agree φ φt ((listed.filter fun i => i ∉ C).image x) ?_ fun y hy => ?_
  · rw [card_image_of_injective _ inj]; exact hon
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    obtain ⟨hil, hiC⟩ := mem_filter.1 hi
    exact h i hil hiC

theorem oneFull_core : OneFull (Party := Party) := by
  intro G _ f C hN hC vote d d' hd hd'
  by_contra hne
  have hdisj : Disjoint (univ.filter fun i => i ∉ C ∧ vote i = some d)
      (univ.filter fun i => i ∉ C ∧ vote i = some d') := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hne (Option.some_injective _ (h1.2.symm.trans h2.2))
  have hsub : (univ.filter fun i => i ∉ C ∧ vote i = some d) ∪ (univ.filter fun i => i ∉ C ∧ vote i = some d') ⊆
      univ.filter fun i => i ∉ C := by
    intro i hi
    rcases mem_union.1 hi with h | h <;> exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1⟩
  have hcardH : (univ.filter fun i => i ∉ C).card = Fintype.card Party - C.card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset Party)) (fun i => i ∈ C)
    rw [filter_mem_eq_inter, univ_inter] at this
    rw [card_univ] at this
    omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hcardH] at this
  unfold Full at hd hd'
  omega

end Freshet.Locks
