import Nunatak.Engine.Keygen.Proof.Coupling.Claims
/-! # The early draw of the ideal key

The two ideal games over one table differ in one call: with the early draw, the first read of the honest pair's record also
makes the table draw the ideal key, and drops the answer. A lazily drawn value that nothing reads at that moment may be drawn
later, so the adversary's guess has one chance in both games. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} [Fintype Yb] [Nonempty Yb]
variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat) (A : Adversary G κ Yb)

/-- Programs over the table that give one result under every continuation, for every test that does not read the table. -/
abbrev Alike {α : Type} (p p' : TProg G κ Yb α) : Prop := Lazily Pt.law Pt.view (fun _ => True) p p'

theorem alike_readRec (k : ℕ) (s : Str64) : Alike (G := G) (κ := κ) (Yb := Yb) (readRec true k s) (readRec false k s) :=
  (Lazily.refl _).bind fun v => (Lazily.refl _).bind fun _ => Lazily.drop (z := Pt.key k s) trivial (pure v)

theorem alike_pStep (k : ℕ) (r : Run G κ Yb) (i : Party) (ext : Over) (inbox : Outbox G κ) :
    Alike (pStep F c expandA true k r i ext inbox) (pStep F c expandA false k r i ext inbox) := by
  unfold pStep; dsimp only
  split_ifs
  · exact Lazily.refl _
  · exact Lazily.refl _
  · unfold step₂; dsimp only; split
    · exact Lazily.refl _
    refine (Lazily.refl _).bind fun sid => (Lazily.refl _).bind fun k₁ => (Lazily.refl _).bind fun k₂ => ?_
    split_ifs
    · exact Lazily.refl _
    · exact (alike_readRec k sid).bind fun _ => Lazily.refl _
  · exact Lazily.refl _
  · exact Lazily.refl _

theorem alike_host (x : Call G κ ⊕ Ask G κ Yb) (s : List (SRun G κ Yb) × (ℕ → IRun Yb)) :
    Alike (idealHost' F c expandA true x s) (idealHost' F c expandA false x s) := by
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact Lazily.refl _
  · exact Lazily.refl _
  · simp only [idealHost']; split
    · exact Lazily.refl _
    by_cases h : i = c ∨ (Run.party (SRun.run ‹_›) i).done
    · simp only [if_pos h]; exact Lazily.refl _
    · simp only [if_neg h]
      split_ifs
      · exact (Lazily.refl _).bind fun _ => (alike_pStep F c expandA _ _ _ _ _).bind fun _ => Lazily.refl _
      · exact (Lazily.refl _).bind fun _ => (alike_pStep F c expandA _ _ _ _ _).bind fun _ => Lazily.refl _
  · exact Lazily.refl _
  · exact Lazily.refl _
  · exact Lazily.refl _

/-- **The early draw of the ideal key changes nothing.** -/
theorem early : EarlyClaim F c expandA A :=
  (Lazily.serve (alike_host F c expandA) A _).mean_eq _ fun r => ind r.1

end Nunatak.Engine.Keygen.Couple
