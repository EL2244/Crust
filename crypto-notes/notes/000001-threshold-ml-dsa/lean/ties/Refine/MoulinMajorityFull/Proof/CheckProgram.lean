import Refine.MoulinMajorityFull.Proof.CheckParty
import Refine.MoulinMajorityFull.Proof.CheckWeigh
import Refine.MoulinMajorityFull.Proof.Program
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable {G : Setup} (P : Plan) (t : MoulinMajority.Task G) (i : Party G) (seen : List OpenedRelation) (o : PartyState G)

def Ready (prog : program.Program) : Prop := ∃ m : Prog, Prog.Is prog m ∧ m.Closed ∧ m.products = P.products ∧ (i ∈ t.dealers →
  m.follows = false ∧ m.dealt false = P.signs + P.masks ∧ ∃ v, Seen m (m.path v) (P.eval t i o) seen ∧
    ∀ n < P.signs + P.masks, m.val (m.path v) n = (P.points t i o false n).1)
variable {P t i seen o} {prog : program.Program} (h : Ready P t i seen o prog)
include h
theorem Ready.closed : program.Program.closed prog ⦃ r => r.val = P.products ⦄ :=
  let ⟨_, h, e, hp, _⟩ := h; hp ▸ Prog.closed_spec h e
theorem Ready.weighs : Weighs P t i seen o prog := by
  obtain ⟨m, h, e, hp, hd⟩ := h
  intro hi
  obtain ⟨hf, hn, v, hs, hv⟩ := hd hi
  refine ⟨spec_mono (Prog.plain_spec h) fun r hr => ?_, fun r ρ hr => ⟨_, (weighed_eq hs e ρ).2.1, fun len hl => ?_⟩⟩
  · exact (tab_of_map hr.2.2 (hn ▸ hr.1 hf v)).congr hv
  · refine spec_mono (Prog.weigh_spec h hf e r hr.1 len (by rw [hp, hl]; exact P.cover)) fun z hz => ?_
    have := hz v
    rw [hl, hr.2] at this
    exact tabs_weighed hs e (tabs_of_weigh this)
end Refine.MoulinMajorityFull.Check
