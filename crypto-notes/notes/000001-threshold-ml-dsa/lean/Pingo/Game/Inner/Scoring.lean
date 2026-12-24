import Pingo.Game.Inner.Scoring.Steps

/-! # Pingo: the hop from stage 12 to stage 13

At stage 12 the kept bits of honest signers and the fair bits of the coins are read by the calls coins and score alone. So the coins
and all scores of an attempt but the last are uniform, and the last score follows from a coin that is drawn at that call. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Coin Scoring
open scoped ENNReal
variable {Γ : Family} {n : ℕ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ}

theorem Scoring.runAt_eq (hn : n = 12 ∨ n = 13) (f : Facts Γ C part) (D : Outer Γ (Bytes × Sig)) : runAt n C key part D =
    mean (unif (Tapes Γ)) fun T => mean (unif (Unseen Γ)) fun a => mean (lawWith (mid C key part) D (first T a.1 a.2)) fun r =>
      among (FitsAll n C r.2) fun _ => verdict n key r := by
  refine mean_congr _ fun T _ => ?_
  let G (ω : Unseen Γ) := mean (lawWith (hostAt n C key part) D (first T ω.1 ω.2)) (verdict n key)
  let g (ω : Unseen Γ) : Hid Γ := fun c u => if Free C [] c u then default else ω.2 c u
  refine (mean_unif_prod G).symm.trans ?_
  rw [← among_true, among_split g fun _ => G, among_true]
  refine mean_congr _ fun a _ => Eq.trans ?_ (run_among (FitsAll n C) filled (Inv := fun w => Sound C w.1.1 w.1.2.2) mid_sound
    (fun z w h => step_all hn f.row f.few z w h) (verdict n key) D (t := first T a.1 a.2) ⟨.nil, by simp [first]⟩)
  congr 1
  funext ω
  refine propext ⟨fun e => ⟨fun c u h => ?_, by simp [first]⟩, fun e => ⟨trivial, funext₂ fun c u => ?_⟩⟩
  · have := congrFun₂ e.2 c u
    simp only [g, if_neg (show ¬ Free C [] c u from h)] at this; exact this
  · simp only [g]; split_ifs with h
    exacts [rfl, e.1 c u h]

theorem scoring : Scoring := Step.of_at (fun _ _ => le_rfl) fun Γ C key part D N g f _ => by
  rw [ENNReal.ofReal_zero, add_zero, runAt_eq (.inl rfl) f, runAt_eq (.inr rfl) f]
  refine mean_mono _ fun T _ => mean_mono _ fun a _ => mean_mono _ fun r _ => (among_const_le _).trans ?_
  rw [among_const ⟨(a.1, r.2.1.2.2.hid), fun _ _ _ => rfl, nofun⟩]
  simp [verdict]
end Pingo.Game
