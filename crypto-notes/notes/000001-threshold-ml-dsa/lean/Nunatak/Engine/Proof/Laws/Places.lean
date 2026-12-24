import Nunatak.Engine.Proof.Laws.Frame
/-! # The view as bits at places

The dealt halves and the honest signer's halves are bits at places: a dealt bit by side, item, coordinate and slot, and a
bit of a half by opening, item and coordinate. The places that the view reads are those of the plan's items (and the dealt
slots, for a corrupt second signer); the view is zero at all others. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot Dealt)

variable {F : Field₂} {M : EtaMac}

namespace Setting
variable (S : Setting F M)

/-- The places of the dealt halves and of the halves. -/
abbrev Place := (Σ s : Side, Fin cap × Fin s.coords × Slot s.n) ⊕ (Fin S.total × Fin cap × Fin (Side.coords .commit))

/-- Dealt halves and halves as bits at places. -/
def placeEquiv : ((s : Side) → Halves s) × (Fin S.total → Opening .commit) ≃ (S.Place → Bit) where
  toFun x := Sum.elim (fun p => x.1 p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p => x.2 p.1 p.2.1 p.2.2)
  invFun g := (fun s k c l => g (.inl ⟨s, k, c, l⟩), fun o k c => g (.inr (o, k, c)))
  left_inv _ := rfl
  right_inv g := by funext p; rcases p with ⟨s, k, c, l⟩ | ⟨o, k, c⟩ <;> rfl

/-- The bits that the view reads: on each coordinate of the plan's items, what `Reads` names. -/
abbrev Index := (NonceCoord S × Reads (Side.shape .nonce) S.two) ⊕ (CommitCoord S × Reads (Side.shape .commit) S.two)

theorem nonceOpenings_of {k : ℕ} (h : k < S.rq.plan.fresh) : S.nonceOpenings = 16 := if_pos (by omega)

theorem total_le : S.nonceOpenings ≤ 16 := by unfold nonceOpenings; split_ifs <;> omega

theorem total_eq : S.total = S.nonceOpenings + 15 := rfl

/-- The place of each bit that the view reads. -/
def placeOf : S.Index → S.Place
  | .inl (kc, .inl l) => .inl ⟨.nonce, kc.1.1, kc.1.2, l.1⟩
  | .inl (kc, .inr j) => .inr (⟨j.val, by
      have h1 := S.nonceOpenings_of kc.2; have h2 := j.2
      simp only [Side.shape, Side.n] at h2; rw [total_eq]; omega⟩, kc.1.1, ⟨kc.1.2.val, by have := kc.1.2.2; simp only [Side.coords]; omega⟩)
  | .inr (ac, .inl l) => .inl ⟨.commit, ac.1.1, ac.1.2, l.1⟩
  | .inr (ac, .inr j) => .inr (⟨S.nonceOpenings + j.val, by
      have h2 := j.2
      simp only [Side.shape, Side.n] at h2; rw [total_eq]; omega⟩, ac.1.1, ac.1.2)

/-- The places that the view reads: dealt slots of the plan's items for a corrupt second signer, and the coordinates of
the plan's items for each half. -/
def Kept : S.Place → Prop
  | .inl ⟨s, k, _, l⟩ => S.i = 1 ∧ k.val < S.rq.plan.items s ∧ Dealt s.shape l
  | .inr (o, k, c) => k.val < S.rq.plan.items (if o.val < S.nonceOpenings then .nonce else .commit) ∧
      (o.val < S.nonceOpenings → c.val < Side.coords .nonce)

theorem placeOf_kept (x : S.Index) : S.Kept (S.placeOf x) := by
  rcases x with ⟨⟨⟨k, c⟩, hk⟩, ⟨l, hl⟩ | j⟩ | ⟨⟨⟨a, c⟩, ha⟩, ⟨l, hl⟩ | j⟩
  · exact ⟨by simpa [two] using hl.1, hk, hl.2⟩
  · have h1 := S.nonceOpenings_of hk; have h2 := j.2; simp only [Side.shape, Side.n] at h2
    refine ⟨?_, fun _ => c.2⟩
    simp only [placeOf]; rw [if_pos (by omega)]; exact hk
  · exact ⟨by simpa [two] using hl.1, ha, hl.2⟩
  · refine ⟨?_, fun h => absurd h (by simp [placeOf])⟩
    simp only [placeOf]; rw [if_neg (by simp)]; exact ha

theorem kept_mem_range (p : S.Place) (h : S.Kept p) : p ∈ Set.range S.placeOf := by
  rcases p with ⟨s, k, c, l⟩ | ⟨o, k, c⟩
  · obtain ⟨h1, hk, hl⟩ := h
    cases s
    · exact ⟨.inl (⟨(k, c), hk⟩, .inl ⟨l, by simp [two, h1], hl⟩), rfl⟩
    · exact ⟨.inr (⟨(k, c), hk⟩, .inl ⟨l, by simp [two, h1], hl⟩), rfl⟩
  · obtain ⟨hk, hc⟩ := h
    by_cases ho : o.val < S.nonceOpenings
    · rw [if_pos ho] at hk
      have h1 := S.nonceOpenings_of hk
      refine ⟨.inl (⟨(k, ⟨c.val, hc ho⟩), hk⟩, .inr ⟨o.val, by simp only [Side.shape, Side.n]; omega⟩), ?_⟩
      simp only [placeOf]
    · rw [if_neg ho] at hk
      have ho2 : o.val < S.nonceOpenings + 15 := o.2
      refine ⟨.inr (⟨(k, c), hk⟩, .inr ⟨o.val - S.nonceOpenings, by simp only [Side.shape, Side.n]; omega⟩), ?_⟩
      simp only [placeOf]
      congr 1
      exact Prod.ext (Fin.ext (by simp; omega)) rfl

theorem mem_range_placeOf (p : S.Place) : p ∈ Set.range S.placeOf ↔ S.Kept p :=
  ⟨fun ⟨x, hx⟩ => hx ▸ S.placeOf_kept x, S.kept_mem_range p⟩

theorem placeOf_injective : Injective S.placeOf := by
  rintro (⟨⟨⟨k, c⟩, hk⟩, ⟨l, hl⟩ | j⟩ | ⟨⟨⟨a, c⟩, ha⟩, ⟨l, hl⟩ | j⟩) (⟨⟨⟨k', c'⟩, hk'⟩, ⟨l', hl'⟩ | j'⟩ | ⟨⟨⟨a', c'⟩, ha'⟩, ⟨l', hl'⟩ | j'⟩) h <;>
    simp only [placeOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, Fin.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, false_and] at h
  · obtain ⟨rfl, h2⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; rfl
  · obtain ⟨h1, rfl, h3⟩ := h; obtain rfl := Fin.ext h1; obtain rfl := Fin.ext h3; rfl
  · exfalso; obtain ⟨h0, -, -⟩ := h
    have h1 := S.nonceOpenings_of hk; have h2 := j.2; simp only [Side.shape, Side.n] at h2; omega
  · obtain ⟨rfl, h2⟩ := h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; rfl
  · exfalso; obtain ⟨h0, -, -⟩ := h
    have h1 := S.nonceOpenings_of hk'; have h2 := j'.2; simp only [Side.shape, Side.n] at h2; omega
  · obtain ⟨h1, rfl, rfl⟩ := h; obtain rfl := Fin.ext (by omega : j.val = j'.val); rfl
end Setting
end Nunatak.Engine.Laws
