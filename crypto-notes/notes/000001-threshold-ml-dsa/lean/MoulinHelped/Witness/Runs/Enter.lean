import Common.Hops.Proof.LawVia
import MoulinHelped.Witness.Runs.Pass
open Common.Hop
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem enter_make (e : Entry G) (ρ : ℕ) (he : e.transcript.task = .keygen ρ) (s : State G) (wd : MoulinMajority.Vals)
    (hwd : wd ∈ (fixed g drawWideMask).support) (y : Response G × State G)
    (hy : y ∈ (fixed g (State.settle realHooks s.runs.length ((fun _ => none) <$> keygenFinish (.keygen ρ) e.party (e.transcript.reply 1).sid e.runNo e.keyNo)
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, e.out + Pi.single .wideMask wd), [], none, none⟩] })).support) :
    y ∈ (fixed g (State.enter realHooks e s)).support := by
  obtain ⟨seat, ⟨t, past⟩, no, of, told, out⟩ := e
  simp only at he; subst he
  simp only [State.enter]
  rw [fixed_bind, fixed_map]
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨wd, hwd, rfl⟩, hy⟩
end MoulinHelped.Witness
