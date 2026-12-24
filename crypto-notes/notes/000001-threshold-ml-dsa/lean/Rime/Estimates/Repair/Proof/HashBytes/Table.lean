import Common.Hops.Proof.On
import Rime.Estimates.Proof.HashBytes.Table
import Rime.Estimates.Repair.Proof.HashBytes.Plan
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
open Classical Function Shared.Games Common Rime.Estimates.Repair.Encoding
variable {G : Setting} {T : Signer G} (C : Coding T)
export Rime.Estimates.Whole (via_twice)
theorem sort_cases (y : Bytes) : (C.Own (C.sort y) ∧ C.code (C.sort y) = y) ∨ C.sort y = .h (.other y) ∨ C.sort y = .f y := by
  unfold Coding.sort
  split_ifs with h h'
  · exact .inl h.choose_spec
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
theorem code_sort (y : Bytes) : C.code (C.sort y) = y := by
  rcases sort_cases C y with h | h | h
  · exact h.2
  · rw [h]; rfl
  · rw [h]; rfl
theorem sort_ne (y : Bytes) (rho : Key) : C.sort y ≠ .a rho := by
  intro e
  rcases sort_cases C y with h | h | h
  · rw [e] at h; exact h.1
  · rw [e] at h; cases h
  · rw [e] at h; cases h
theorem sort_inj : Injective C.sort := fun y y' e => by rw [← code_sort C y, e, code_sort]
abbrev Paired (C : Coding T) : Key ⊕ Bytes → Type := Two (fun _ => Mat) fun y => (C.sort y).Ans × B C.L
abbrev Parted (C : Coding T) : Key ⊕ Bytes ⊕ Bytes → Type := Two (fun _ => Mat) (Two (fun y => (C.sort y).Ans) fun _ => B C.L)
export Rime.Estimates.Whole (toPaired)
def ofPaired : (z : Hash) → Paired C (toPaired z) → z.Ans C.L | .o y, v => C.fill (C.sort y) v.1 v.2 | .a _, v => v
def toBoth : Key ⊕ Bytes ⊕ Bytes → Bytes ⊕ Ora T | .inl rho => .inr (.a rho) | .inr (.inl y) => .inr (C.sort y) | .inr (.inr y) => .inl y
def ofBoth : (z : Key ⊕ Bytes ⊕ Bytes) → Both C (toBoth C z) → Parted C z
  | .inl _, v => v | .inr (.inl _), v => v | .inr (.inr _), v => v
theorem joined_law (tl : Tools) (S : C.Sound) (p : Prog Hash (Hash.Ans C.L) Bool) :
    lazy (laws (fun _ => unif _) Ora.law) (p.via (joined C)) (fun _ => none) = lazy (Hash.law C.L) p fun _ => none := by
  have a := tl.tables.1 Hash _ Bool (Hash.Ans C.L) (Paired C) (Hash.law C.L) (laws (fun _ => unif Mat)
    fun y => (C.sort y).law.bind fun v => (unif (B C.L)).map (v, ·)) toPaired (ofPaired C) p
    (by rintro (y | y) (y' | y') e <;> cases e <;> rfl) (by
      rintro (y | rho)
      · refine Eq.trans ?_ (S.law _ (sort_ne C y))
        exact (PMF.map_bind ..).trans (congrArg _ (funext fun v => PMF.map_comp ..))
      · exact PMF.map_id _)
  have b := tl.tables.2.2.1 Key Bytes Bool (fun _ => Mat) (fun _ => unif Mat) (fun y => (C.sort y).Ans) (fun _ => B C.L)
    (fun y => (C.sort y).law) (fun _ => unif _) (p.via fun z => ofPaired C z <$> call (toPaired z))
  have c := tl.tables.1 _ _ Bool (Parted C) (Both C) (laws (fun _ => unif Mat) (laws (fun y => (C.sort y).law) fun _ => unif _))
    (laws (fun _ => unif _) Ora.law) (toBoth C) (ofBoth C) ((p.via fun z => ofPaired C z <$> call (toPaired z)).via Hop.halved) (by
      rintro (x | x | x) (y | y | y) e <;> simp only [toBoth, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Ora.a.injEq] at e
      · rw [e]
      · exact absurd e.symm (sort_ne C _ _)
      · exact absurd e (sort_ne C _ _)
      · rw [sort_inj C e]
      · rw [e]) (by rintro (x | x | x) <;> exact PMF.map_id _)
  rw [← a, ← b, ← c, via_twice, via_twice]
  congr 2
  funext z; cases z <;> rfl
variable [Caps]
theorem tabled (tl : Tools) : Tabled := fun _ _ C _ _ A S => (on_via (joined C) (joined_law C tl S) _ _ _ A).symm
end Rime.Estimates.Repair.Whole
