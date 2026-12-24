import RobustTables.Proof.Batches.Over.Local.MovesTouch

/-! # The drawn pieces may enter the known streams at once -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {ω : Drawn F}

theorem sides_first : Sides (Y := Y) (E := E) ω firstR firstR :=
  ⟨rfl, fun _ _ => none, rfl, ⟨rfl, nofun, rfl, rfl, rfl, nofun, nofun, nofun⟩, rfl, nofun, nofun, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
    fun h => (h rfl).elim⟩
theorem right_close (q : QuietPar) {r r' : Right Y E} (R : Sides ω r r') (x : Turn Y E) (h₁ : ∀ a b d, x ≠ .fix a b d) (h₂ : ∀ a b, x ≠ .read a b)
    (h₃ : ∀ a b, x ≠ .start a b) : Coupled (fun a b => a.1 = b.1 ∧ Sides ω a.2 b.2) 1 0 (right X N g key x r) (right X N g key x r') := by
  obtain ⟨e, as, c⟩ := R
  rw [right, right, e]
  exact Coupled.map ((move_cp q c x h₁ h₂ h₃ r.2).mono (fun _ _ d => ⟨d.1.1, d.2.symm, as, d.1.2⟩) le_rfl le_rfl)

theorem locally_of (q : QuietPar) (j : JoinPar) : Local := by
  intro p F Y C C' E X N ε _ g key ω P
  have S : MoulinCores.Sim (Sides ω) (host g.right (ahead X N g key true ω)) (host g.right (ahead X N g key false ω)) := by
    rintro (z | x) r r' R
    · exact Coupled.pure ⟨rfl, R⟩
    · show Coupled (fun a b => a.1 = b.1 ∧ Sides ω a.2 b.2) 1 0 (ahead X N g key true ω x r) (ahead X N g key false ω x r')
      have other := right_close (X := X) (N := N) (g := g) (key := key) q R x
      cases x
      case fix k marks beside => exact fix_close (N := N) (key := key) R k marks beside
      case read rid S => exact read_close (X := X) (N := N) R rid S
      case start i t => exact start_close (N := N) i t j R
      all_goals exact other (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) fun _ _ h => by cases h
  have := S.run P sides_first (fun r => last g.right key r.2.2.2.1.desk.book r.1) (fun r => last g.right key r.2.2.2.1.desk.book r.1)
    (fun r => PMF.coe_le_one ..) fun a b e => by rw [e.1, e.2.1]
  rwa [one_mul, add_zero] at this

end RobustTables.Batch.Over.Near
