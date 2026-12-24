import Nunatak.Engine.Proof.Laws.Tools
/-! # The fresh view of one coordinate is uniform

The law of what a corrupt signer receives in one coordinate (`Engine.Adder.freshView`) is uniform on the bits that it
reads: the dealt halves at the dealt slots, and the honest signer's bits at the places from `w` on. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Adder
open scoped ENNReal

/-- The bits of one coordinate that a corrupt signer reads: the dealt halves at the dealt slots (when `two` holds, for a
corrupt second signer) and the honest signer's bit at each place from `w` to `n - 1`. -/
abbrev Reads (S : Shape) (two : Bool) := {l : Slot S.n // two = true ∧ Dealt S l} ⊕ Fin (S.n - S.w)

/-- A pair of a fresh view, read at the bits of `Reads`. -/
def readView (S : Shape) (two : Bool) (v : (Slot S.n → Bit) × (ℕ → Bit)) : Reads S two → Bit
  | .inl l => v.1 l.1
  | .inr j => v.2 (S.w + j.val)

/-- Where a read bit of a fresh view comes from: a slot of the seed, or a bit of the top part. -/
def readSource (S : Shape) (two : Bool) : Reads S two → Slot S.n ⊕ Fin (S.n - S.b)
  | .inl l => .inl l.1
  | .inr j => if h : S.w + j.val < S.b then .inl (.mask ⟨S.w + j.val, by omega⟩)
      else .inr ⟨S.w + j.val - S.b, by omega⟩

theorem readSource_injective (S : Shape) (two : Bool) (hS : S.Ok) : Injective (readSource S two) := by
  intro q q' h
  obtain ⟨hw, hb, hn⟩ := hS
  rcases q with ⟨l, hl⟩ | j <;> rcases q' with ⟨l', hl'⟩ | j'
  · simp only [readSource, Sum.inl.injEq] at h; subst h; rfl
  · simp only [readSource] at h
    split_ifs at h <;> simp only [Sum.inl.injEq, reduceCtorEq] at h
    subst h; exact hl.2.elim
  · simp only [readSource] at h
    split_ifs at h <;> simp only [Sum.inl.injEq, reduceCtorEq] at h
    subst h; exact hl'.2.elim
  · simp only [readSource] at h
    split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Slot.mask.injEq, Fin.mk.injEq, reduceCtorEq] at h <;>
      first | exact h.elim | exact congrArg Sum.inr (Fin.ext (by omega))

/-- A seed and a top part as one function on slots and top bits. -/
def seedBits (S : Shape) : Nunatak.Adder.Seed S.n × Fin (2 ^ (S.n - S.b)) ≃ (Slot S.n ⊕ Fin (S.n - S.b) → Bit) :=
  (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

theorem seedBits_inl (S : Shape) (ug : Nunatak.Adder.Seed S.n × Fin (2 ^ (S.n - S.b))) (l : Slot S.n) :
    seedBits S ug (.inl l) = ug.1 l := rfl

theorem seedBits_inr (S : Shape) (ug : Nunatak.Adder.Seed S.n × Fin (2 ^ (S.n - S.b))) (i : Fin (S.n - S.b)) :
    seedBits S ug (.inr i) = (finFunctionFinEquiv.symm ug.2 i : Fin 2) := rfl

theorem bit_eq_fin {k : ℕ} (G : Fin (2 ^ k)) (i : Fin k) :
    bit G.val i.val = ((finFunctionFinEquiv.symm G i : Fin 2) : ZMod 2) := by
  apply Fin.ext
  rw [finFunctionFinEquiv_symm_apply_val]
  simp [bit, ZMod.val_natCast]
  rfl

/-- **A fresh view is uniform on what is read.** -/
theorem freshView_unif (S : Shape) (two : Bool) (hS : S.Ok) :
    (unif (Nunatak.Adder.Seed S.n × Fin (2 ^ (S.n - S.b)))).map (fun ug => readView S two (Engine.Adder.freshView S ug)) =
      unif (Reads S two → Bit) := by
  have h : (fun ug => readView S two (Engine.Adder.freshView S ug)) = (fun f => f ∘ readSource S two) ∘ seedBits S := by
    funext ug q
    obtain ⟨hw, hb, hn⟩ := hS
    rcases q with ⟨l, hl⟩ | j
    · simp only [readView, readSource, Engine.Adder.freshView, Function.comp_apply, if_pos hl.2, seedBits_inl]
    · simp only [readView, readSource, Engine.Adder.freshView, Function.comp_apply]
      by_cases h1 : S.w + j.val < S.b
      · rw [dif_pos h1, if_pos ⟨by omega, h1⟩]
        simp only [maskAt, dif_pos (show S.w + j.val < S.n by omega), Function.comp_apply, seedBits_inl]
      · rw [dif_neg h1, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
        rw [seedBits_inr]
        exact bit_eq_fin ug.2 ⟨S.w + j.val - S.b, by omega⟩
  rw [h, ← PMF.map_comp, unif_map_equiv]
  exact unif_map_restrict _ (readSource_injective S two hS)
end Nunatak.Engine.Laws
