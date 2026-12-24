import Pingo.Game.Inner.Directions.Prove

/-! # Pingo: the direction is drawn at Prove -/
noncomputable section
namespace Pingo.Game
open Classical Function
open Common Ledger Direction
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {e : Notes Γ}
  {s : St Γ} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}

theorem Direction.moves (f : Facts Γ C part) (h : Inv C l e) (x : Inner Γ) (ok : l.Allows C T pick x) :
    Moves C l x e s (stage C key part 6 l x) (stage C key part 7 l x) := by
  cases x
  case leaf => exact .leaf f h ok
  case cells => exact .cells h ok
  case score => exact .score h ok
  case prove => exact .prove h ok
  case opens => exact .opens h ok
  case respond => exact .respond h ok
  case gate => exact .pass h ok (sample (unif _))
  case reply => exact .pass h ok (sample (unif _))
  case tryLeaf | tryGate | commit | trySd | tryTurn => exact .pass h ok (pure ())
  all_goals exact .base h ok trivial

theorem directions : Directions := Step.of_at (fun _ _ => le_rfl) fun Γ C key part D _ _ f _ => by
  rw [ENNReal.ofReal_zero, add_zero]
  refine mean_mono _ fun T _ => mean_mono _ fun F _ => mean_mono _ fun H _ => le_of_eq_of_le ?_
    (run_noted (h := hostAt 6 C key part) (h' := hostAt 7 C key part) (φ := verdict 6 key)
      (fun e w => (cellsOf e w.1.2.2).map fun v => ((w.1.1, w.1.2.1, w.1.2.2.early v), w.2))
      (Inv := fun e w => Inv C w.1.1 e) ?_ ?_ D (e := fun _ => none) ⟨.nil, fun _ q => (q rfl).elim⟩)
  · simp only [cellsOf, first, St.cell, cellLaw, Option.elim_none, Subgaussian.pi_pure, PMF.pure_map, mean_pure]; rfl
  · rintro z e ⟨⟨l, foul, s⟩, t⟩ h φ ψ H
    simp only [mean_map] at H ⊢
    rcases z with y | x
    · rw [mean_hostAt_hash, mean_congr _ fun v _ => mean_hostAt_hash y ((l, foul, s.early v), t) φ]
      exact (mean_comm _ (fipsRo y t) _).trans_le (mean_mono _ fun r _ => H r.1 e ((l, foul, s), r.2) h)
    by_cases ok : l.Allows C s.tapes s.pick x
    · rw [mean_hostAt_allowed ok, mean_congr _ fun v _ => mean_hostAt_allowed (s := s.early v) ok φ]
      exact moves f h x ok t (fun r => φ (r.1.1, (⟨x, r.1.1⟩ :: l, foul, r.1.2), r.2))
        (fun r => ψ (r.1.1, (⟨x, r.1.1⟩ :: l, foul, r.1.2), r.2)) fun a e' s' t' h' => H a e' ((⟨x, a⟩ :: l, foul, s'), t') h'
    · rw [mean_hostAt_refused ok, mean_congr _ fun v _ => mean_hostAt_refused (s := s.early v) ok φ]
      exact H _ e ((l, True, s), t) h
  · rintro a e w -
    rw [mean_map]
    refine mean_le _ fun v _ => le_of_eq ?_
    simp only [verdict, le_refl, Nat.reduceLeDiff]; rfl
end Pingo.Game
