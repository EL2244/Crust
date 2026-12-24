import Graupel.Keygen.Links.Witness.JoinedRows
import Graupel.Keygen.Links.Witness.JoinedCore
import Graupel.Keygen.Links.Witness.JoinedOwn
/-! # The games of all rounds reach a store -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire MoulinUnaided.Played
open Crossed (held)
theorem reached : Reached := reached_of (core rows) capped quiet
theorem reachedOwn : ReachedOwn := reachedOwn_of (coreOwn rows)
theorem reachedOnRandom : ReachedOnRandom := by
  intro T N R J E F Q n msg h hQ hn K₀ κ σ _ _ _ party G a ha ⟨w, hw, right⟩
  obtain ⟨c, q⟩ := quiet
  obtain ⟨v, U, m, all⟩ := exchanged (o := answers J c) (F₀ := OnKem.half party G) (F := J.prf) (hashed := J.flat) (w := w)
    (RM := Asking (J.face (fun _ => True) F Q) J.engine) injective_id owners ha
    (H := fun | .inl _ => fun _ _ _ => False | .inr z => gateOn (answers J c) (OnKem.half party G) J.prf J.flat w party (.inl (.inr z)))
    fun _ _ _ _ => id
  refine Walk.pos (g := answers J c) (fun z => ?_) (real_walk hw (coreOwn rows T N R J E F Q n msg h hQ hn _ _ _ _ _ _ ((U, False), ()) c
    (fun p => pairKey (OnKem.half party G) w (named J, p) (a p.1 p.2) (a p.2 p.1)) q
    ⟨fun z => .ask _ () (.call rfl) (.ret _ _), fun b x i j l root => reads_pair right b ?_ ?_ root⟩ (exchange (sideOf J) a) v
    (m.mono fun z _ _ _ => by cases z <;> exact id)))
  · rcases z with ((z | _ | _ | _) | z) | z <;> first | exact PMF.mem_support_uniformOfFintype _ | exact Set.Nonempty.some_mem _
  · simpa [sideOf, holding, held, l.le, l.not_gt] using all i j l.ne
  · simpa [sideOf, holding, held, l.le, l] using all j i l.ne'
end Graupel.Keygen.Links.Control
