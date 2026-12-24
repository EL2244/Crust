import Nunatak.Engine.Proof.Laws.Places
/-! # The view read by places, for fixed low parts and attempt pieces

For a fixed part of the hidden values, the dealt halves and halves that the corrupt signer sees are, at the places that it
reads, the coordinates' own views (`nonceView`, `commitView`), and zero at all other places. So they are uniform on their
shapes once each coordinate is (`data_law`). -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot Dealt)

variable {F : Field₂} {M : EtaMac}

namespace Setting
variable (S : Setting F M)

theorem viewDealt_of_one (ω : Hidden M) (h : S.i = 1) : S.viewDealt ω = S.dealt ω := if_pos h

theorem viewDealt_of_ne (ω : Hidden M) (h : ¬ S.i = 1) : S.viewDealt ω = 0 := if_neg h

theorem pieceOf_ne_two (i : Signer) : pieceOf i ≠ 2 := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem hidIndex_nonce_build (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free) (r : Drawn) (k : Fin cap)
    (c : Fin 1280) : S.hidIndex (build e κ f r) .nonce k c = index 8 16 (e.symm (f.1 k c, (r.1 (k, c)).1)) := rfl

theorem hidIndex_commit_build (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free) (r : Drawn) (a : Fin cap)
    (c : Fin 1536) : S.hidIndex (build e κ f r) .commit a c = S.commitIdx e f r.1 a c (r.2 (a, c)).1 := by
  simp only [hidIndex, commitIdx, commitIndex, if_neg (pieceOf_ne_two _)]
  rw [S.noncePiece_congr (ω := build e κ f r) (ω' := build e 0 f (r.1, 0)) rfl]
  rfl

/-- **The view at the places it reads.** -/
theorem view_placeOf (hB : Facts.Bridge) (hC : Facts.Causal) (e : ZMod (8 * q) ≃ Fin q × Fin 8) (f : Free) (r : Drawn)
    (t : List (Opening .commit)) :
    S.placeEquiv (S.viewDealt (build e 0 f r : Hidden M), S.halves (build e 0 f r) t) ∘ S.placeOf =
      Sum.elim (fun i => S.nonceView e f t i.1 (r.1 i.1.val) i.2) (fun i => S.commitView e f t r.1 i.1 (r.2 i.1.val) i.2) := by
  funext x
  rcases x with ⟨⟨⟨k, c⟩, hk⟩, ⟨l, hl⟩ | j⟩ | ⟨⟨⟨a, c⟩, ha⟩, ⟨l, hl⟩ | j⟩
  · have h1 : S.i = 1 := by simpa [two] using hl.1
    have hk' : k.val < S.rq.plan.items .nonce := hk
    show S.viewDealt (build e 0 f r) .nonce k c l = S.nonceView e f t ⟨(k, c), hk⟩ (r.1 (k, c)) (.inl ⟨l, hl⟩)
    simp only [S.viewDealt_of_one _ h1, S.dealt_apply, if_pos hk', if_pos h1, nonceView, coordView, readView]
    rfl
  · have hno := S.nonceOpenings_of hk
    have hj := j.2; simp only [Side.shape, Side.n] at hj
    have hw : (Side.shape .nonce).w ≤ (Side.shape .nonce).w + j.val ∧
        (Side.shape .nonce).w + j.val < (Side.shape .nonce).n := ⟨Nat.le_add_right _ _, by simp only [Side.shape, Side.n]; omega⟩
    have hk' : k.val < S.rq.plan.items .nonce := hk
    show S.half (build e 0 f r) t j.val k ⟨c.val, _⟩ = S.nonceView e f t ⟨(k, c), hk⟩ (r.1 (k, c)) (.inr j)
    rw [S.half_eq hB hC, if_pos (show j.val < S.nonceOpenings by omega),
      dif_pos (show k.val < S.rq.plan.fresh ∧ c.val < 1280 from ⟨hk, c.2⟩)]
    simp only [nonceView, coordView, readView, if_pos hw, S.locAt_eq]
    by_cases h1 : S.i = 1
    · simp only [if_pos h1]; rfl
    · simp only [if_neg h1, S.dealt_apply, if_pos hk']; rfl
  · have h1 : S.i = 1 := by simpa [two] using hl.1
    have ha' : a.val < S.rq.plan.items .commit := ha
    show S.viewDealt (build e 0 f r) .commit a c l = S.commitView e f t r.1 ⟨(a, c), ha⟩ (r.2 (a, c)) (.inl ⟨l, hl⟩)
    simp only [S.viewDealt_of_one _ h1, S.dealt_apply, if_pos ha', if_pos h1, commitView, coordView, readView,
      hidIndex_commit_build]
    rfl
  · have hj := j.2; simp only [Side.shape, Side.n] at hj
    have hw : (Side.shape .commit).w ≤ (Side.shape .commit).w + j.val ∧
        (Side.shape .commit).w + j.val < (Side.shape .commit).n := ⟨Nat.le_add_right _ _, by simp only [Side.shape, Side.n]; omega⟩
    have ha' : a.val < S.rq.plan.items .commit := ha
    show S.half (build e 0 f r) t (S.nonceOpenings + j.val) a c = S.commitView e f t r.1 ⟨(a, c), ha⟩ (r.2 (a, c)) (.inr j)
    rw [S.half_eq hB hC, if_neg (show ¬ S.nonceOpenings + j.val < S.nonceOpenings by omega), if_pos ha,
      S.rAt_of_nonce hB hC (ω := build e 0 f r) (ω' := build e 0 f (r.1, 0)) rfl rfl,
      show 3 + (S.nonceOpenings + j.val - S.nonceOpenings) = 3 + j.val by omega]
    simp only [commitView, coordView, readView, if_pos hw, S.locAt_eq]
    by_cases h1 : S.i = 1
    · simp only [if_pos h1, hidIndex_commit_build]; rfl
    · simp only [if_neg h1, S.dealt_apply, if_pos ha', hidIndex_commit_build]; rfl

/-- **The view is zero** at the places that it does not read. -/
theorem view_zero (ω : Hidden M) (t : List (Opening .commit)) (p : S.Place) (hp : ¬ S.Kept p) :
    S.placeEquiv (S.viewDealt ω, S.halves ω t) p = 0 := by
  rcases p with ⟨s, k, c, l⟩ | ⟨o, k, c⟩
  · show S.viewDealt ω s k c l = 0
    by_cases h1 : S.i = 1
    · rw [S.viewDealt_of_one _ h1, S.dealt_apply]
      split_ifs with hk
      · have hl : ¬ Dealt s.shape l := fun hl => hp ⟨h1, hk, hl⟩
        simp [Engine.Adder.dealt, hl]
      · rfl
    · rw [S.viewDealt_of_ne _ h1]; rfl
  · exact S.half_zero ω t o.val k c hp
end Setting
end Nunatak.Engine.Laws
