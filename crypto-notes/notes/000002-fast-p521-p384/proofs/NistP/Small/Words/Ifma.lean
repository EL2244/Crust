import NistP.Small.Words.Format
import NistP.Small.Check.IfmaBounds
import NistP.Small.Check.Judge
import NistP.Small.Check.Turn
import NistP.Kernel.Written
/-! # The elements of the fields ifma384 and ifma521 (part of the statements) -/
namespace NistP.Small.X86
open Isa

/-- Class 0 for products, sums and tables, and the bounds of c/ifma.c for all else (Check/IfmaBounds, `most`). -/
def classIfma521 (c : ℕ) : Class := ⟨[0, 379, 237, 95, 474, 332, 190, 48, 427, 285, 143], Ifma.most 11 c, none⟩
def classIfma384 (c : ℕ) : Class := ⟨(List.range 8).map (48 * ·), Ifma.most 8 c, none⟩
def inEights (limbs _k i j : ℕ) : ℕ := (i / 8 * limbs + j) * 8 + i % 8
def limbsIfma521 : Format params521.p := limbFormat _ classIfma521 (inEights 11)
def limbsIfma384 : Format params384.p := limbFormat _ classIfma384 (inEights 8)

def weighed (w : List ℤ) (l : List W) : ℤ := ((w.zip l).map fun e => e.1 * (e.2.toNat : ℤ)).sum
def powers (at' : List ℕ) : List ℤ := at'.map (2 ^ ·)
theorem weighed_powers : ∀ (at' : List ℕ) (l : List W), weighed (powers at') l = wsum at' l
  | [], _ | _ :: _, [] => by simp [weighed, powers, wsum]
  | a :: r, x :: l => by have := weighed_powers r l; simp only [weighed, powers, wsum, List.map_cons, List.zip_cons_cons, List.sum_cons] at this ⊢; rw [this]; push_cast; rfl

/-- Words with these weights between a least and a most value -/
def Within {p : ℕ} (w : List ℤ) (span : List (ℕ × ℕ)) (l : List W) (v : ZMod p) : Prop :=
  l.length = span.length ∧ (∀ e ∈ l.zip span, e.2.1 ≤ e.1.toNat ∧ e.1.toNat ≤ e.2.2) ∧ (weighed w l : ZMod p) = v

variable {p : ℕ} {at' : List ℕ} {L : ℕ} {place}

theorem within_iff {c l v} (h : c < 200) : (limbFormat p (fun c => ⟨at', Ifma.most L c, none⟩) place).rep c l v ↔ Within (powers at') (Ifma.span L c) l v := by
  simp only [limbFormat, Class.Fits, Within, weighed_powers, Ifma.span, if_pos h, List.zip_map_right, List.forall_mem_map, List.length_map, and_assoc]; simp

theorem Within.mono {c d l} {at' : List ℤ} {v : ZMod p} (h : Ifma.le L c d) (w : Within at' (Ifma.span L c) l v) : Within at' (Ifma.span L d) l v := by
  simp only [Ifma.le, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  replace h := And.intro h.1.2 h.2
  refine ⟨w.1.trans h.1, fun e he => ?_, w.2.2⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have n : i < l.length ∧ i < (Ifma.span L c).length ∧ i < (Ifma.span L d).length := by have := w.1; simp at hi; omega
  have a := w.2.1 (l[i]'n.1, (Ifma.span L c)[i]'n.2.1) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  have b := h.2 ((Ifma.span L c)[i]'n.2.1, (Ifma.span L d)[i]'n.2.2) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  simp only [List.getElem_zip] at *; omega

def placed (at' : List ℕ) (L c : ℕ) : List ℤ := if Ifma.usual L c then powers at' else Ifma.weights L c

theorem placed_le {c d} (h : Ifma.le L c d) : placed at' L c = placed at' L d := by
  simp only [Ifma.le, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h.1.1 with h | rfl <;> simp [placed, *]

/-- The classes from 200 on occur inside TWICE and STEP only. -/
def raised (p : ℕ) (at' : List ℕ) (L : ℕ) : Format p where
  le := Ifma.le L
  rep c l v := if c < 200 then (limbFormat p (fun c => ⟨at', Ifma.most L c, none⟩) (inEights L)).rep c l v else Within (placed at' L c) (Ifma.span L c) l v
  is := (limbFormat p (fun c => ⟨at', Ifma.most L c, none⟩) (inEights L)).is
  rep_mono {c d l v} h r := by
    have low {c} (h : c < 200) : placed at' L c = powers at' := if_pos (by simp [Ifma.usual]; omega)
    have : Within (placed at' L d) (Ifma.span L d) l v := placed_le (at' := at') h ▸ Within.mono h (by split at r <;> [exact (low ‹_›).symm ▸ (within_iff ‹_›).1 r; exact r])
    split <;> [exact (within_iff ‹_›).2 (low ‹_› ▸ this); exact this]

def formatIfma521 : Format params521.p := raised _ (classIfma521 0).at' 11
def formatIfma384 : Format params384.p := raised _ (classIfma384 0).at' 8

end NistP.Small.X86
