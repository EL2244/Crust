import Gyre.Party.Many.Witness.Premises
import Gyre.Party.Many.Proof.Gifts
/-! # Controls: decoders that meet the specification, where more than `f` gifts must be left out

The runs of the other witnesses use a decoder that refuses in this case. The claims hold for each decoder that meets the specification, and one of them answers.
No run on bytes uses it. `Agree` is defined in `Gyre.Party.Many.Proof.Gifts`. -/
noncomputable section
namespace Gyre.Party.Many.Witness.Loose
open Common Classical Polynomial
open Gyre.Party.Witness (decoder Closed)

/-- The decoder of the runs answers only where all but `f` vectors lie on polynomials. -/
theorem strict (f : ℕ) (l g : List (ℕ × List Fq)) (h : decoder f 1280 l = some g) : Agree f l := by
  unfold decoder at h
  split at h
  · rename_i k
    obtain ⟨a, -, b, c, -⟩ := k.choose_spec
    exact ⟨_, a, b, c⟩
  · cases h

/-- A decoder that also answers beyond the radius. -/
def loose (f n : ℕ) (l : List (ℕ × List Fq)) : Option (List (ℕ × List Fq)) :=
  if ∃ g, Closed f n l g then decoder f n l else
    if h : ∃ g : List (ℕ × List Fq), g.Sublist l ∧ 2 * f + 1 ≤ g.length ∧ OnCurves f n g then some h.choose else none
theorem loose_good : Decoder.Good loose := fun f l nd h hf => by
  have d := good f l nd h hf
  unfold loose
  split
  · exact d
  · rename_i no
    refine ⟨fun g hg => ?_, fun g a b c e m => (no ⟨g, a, b, c, e, m⟩).elim⟩
    split at hg
    · rename_i k; cases hg; exact k.choose_spec
    · cases hg
/-- The vectors of zeros and of ones. -/
def zs : List Fq := List.replicate 1280 0
def os : List Fq := List.replicate 1280 1
/-- Five gifts at bound 1, two of them off the line. -/
def five : List (ℕ × List Fq) := [(1, zs), (2, zs), (3, zs), (4, os), (5, os)]
theorem line {P : Fq[X]} (d : P.natDegree ≤ 1) {a b c : Fq} (ab : a ≠ b) (ha : P.eval a = 0) (hb : P.eval b = 0) : P.eval c = 0 := by
  have e := eq_X_add_C_of_natDegree_le_one d
  rw [e] at ha hb ⊢
  simp only [eval_add, eval_mul, eval_C, eval_X] at ha hb ⊢
  have : P.coeff 1 * (a - b) = 0 := by linear_combination ha - hb
  have h1 : P.coeff 1 = 0 := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 ab)
  rw [h1] at ha ⊢; simpa using ha
theorem off {g : List (ℕ × List Fq)} (on : OnCurves 1 1280 g) {a b c : ℕ} (ab : (a : Fq) ≠ b) (ha : (a, zs) ∈ g) (hb : (b, zs) ∈ g) (hc : (c, os) ∈ g) : False := by
  obtain ⟨P, hP⟩ := on
  obtain ⟨d, v⟩ := hP 0 (by norm_num)
  have z0 : zs.getD 0 0 = 0 := rfl
  have o0 : os.getD 0 0 = 1 := rfl
  have := line d (c := c) ab ((v _ ha).symm.trans z0) ((v _ hb).symm.trans z0)
  exact one_ne_zero (o0.symm.trans ((v _ hc).trans this))
theorem not_agree : ¬ Agree 1 five := by
  rintro ⟨g, s, n, on⟩
  have m : g ∈ five.sublists := List.mem_sublists.2 s
  simp only [five, List.length_cons, List.length_nil] at n
  simp only [five, List.sublists_cons, List.sublists_nil] at m
  simp at m
  have d12 : ((1 : ℕ) : Fq) ≠ (2 : ℕ) := by decide
  have d13 : ((1 : ℕ) : Fq) ≠ (3 : ℕ) := by decide
  have d23 : ((2 : ℕ) : Fq) ≠ (3 : ℕ) := by decide
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (simp at n; done)
    | (refine off on (c := 4) d12 ?_ ?_ ?_ <;> (simp; done))
    | (refine off on (c := 5) d12 ?_ ?_ ?_ <;> (simp; done))
    | (refine off on (c := 4) d13 ?_ ?_ ?_ <;> (simp; done))
    | (refine off on (c := 4) d23 ?_ ?_ ?_ <;> (simp; done))
/-- Control. A decoder that meets the specification answers where two of five gifts must be left out at bound 1. -/
theorem beyond : Decoder.Good loose ∧ (loose 1 1280 five).isSome ∧ ¬ Agree 1 five := by
  refine ⟨loose_good, ?_, not_agree⟩
  unfold loose
  rw [if_neg fun ⟨g, a, _, b, c, _⟩ => not_agree ⟨g, a, b, c⟩, dif_pos]
  · rfl
  · refine ⟨[(1, zs), (2, zs), (3, zs)], by simp [five], le_rfl, fun _ => 0, fun c hc => ⟨by simp, fun a ha => ?_⟩⟩
    have : a.2 = zs := by simp at ha; rcases ha with rfl | rfl | rfl <;> rfl
    rw [this, eval_zero, zs, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hc), List.getElem_replicate]
end Gyre.Party.Many.Witness.Loose
