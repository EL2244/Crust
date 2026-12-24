import RobustTables.Proof.Chain.Over.FirstForms
import RobustTables.Proof.Batches.Over.Local

/-! # The drawn pieces may enter the known streams at once, also beside the run -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type}
open Short Near

theorem entered : Entered := by
  intro p F Y C C' E R _ _ X code N ε J g σ sd u key ω P
  have S : MoulinCores.Sim (fun r r' : HallR E R σ => Sides ω r.1 r'.1 ∧ r'.2 = r.2) (hostBy g.right (formBy code g sd key (ahead X N g key true ω)))
      (hostBy g.right (formBy code g sd key (ahead X N g key false ω))) := by
    rintro (z | x) ⟨r, z⟩ ⟨r', _⟩ ⟨T, rfl⟩
    · exact Coupled.pure ⟨rfl, T, rfl⟩
    show Coupled (fun a b => a.1 = b.1 ∧ Sides ω a.2.1 b.2.1 ∧ b.2.2 = a.2.2) 1 0 (formBy code g sd key (ahead X N g key true ω) x _)
      (formBy code g sd key (ahead X N g key false ω) x _)
    rcases kinds x with ⟨y, rfl, hy⟩ | o
    · rw [form_batch _ hy, form_batch _ hy]
      refine Coupled.map (Coupled.mono (Rel := fun a b => a.1 = b.1 ∧ Sides ω a.2 b.2) ?_ (fun _ _ d => ⟨d.1, d.2, rfl⟩) le_rfl le_rfl)
      have other := right_close (X := X) (N := N) (g := g) (key := key) quietPar T y
      cases y
      case fix k marks beside => exact fix_close (N := N) (key := key) T k marks beside
      case read rid S => exact read_close (X := X) (N := N) T rid S
      case start i t => exact start_close (N := N) i t joinPar T
      all_goals exact other (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) fun _ _ h => by cases h
    · obtain ⟨s, w⟩ := r
      obtain ⟨s', _⟩ := r'
      obtain ⟨rfl, as, c⟩ := T
      replace c : Close ω as s s' := c
      refine (other_alike (by rw [c.same]) _ _ (by rw [c.func]; rfl) o _ _).mono ?_ le_rfl le_rfl
      rintro a b ⟨e, e₂, e₁, -, G, v, v'⟩
      refine ⟨e, ⟨e₁, as, ?_⟩, e₂⟩
      rw [v, v']
      exact c.home rfl c.runs
  have := S.run P (s := startR u) (t := startR u) ⟨sides_first, rfl⟩ (fun r => final g.right key r.2.2.broken r.2.1.2.2.1.desk.book r.1)
    (fun r => final g.right key r.2.2.broken r.2.1.2.2.1.desk.book r.1) (fun r => final_le ..) fun a b e => by rw [e.1, e.2.1.1, e.2.2]
  rwa [one_mul, add_zero] at this

end RobustTables.Chain.Onto
