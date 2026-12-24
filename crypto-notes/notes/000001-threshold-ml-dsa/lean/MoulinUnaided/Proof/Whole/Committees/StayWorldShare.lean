import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Parts.Place
noncomputable section
namespace MoulinUnaided.Whole.Committees.OneWorld
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Act)
open MoulinUnaided.Whole.DigestLayer.Lines (Shares on)
open MoulinUnaided.Whole.SeedLayer (place)
open MoulinUnaided.Whole.KeyStore (Covered)
open Common (Nothing)
open Moulin.Proof.Box (X)
variable {G : Setup}

theorem place_old (ok : G.Ok) (j : Party G) : (place (G := eng G) false j).val = G.point j - 1 := by
  have := ok.1 j
  show (G.point j - 1 + 0) % 256 = _
  omega
theorem covers : Covers := fun G ok => by
  refine ⟨fun i ρ h => ⟨_, rfl, ?_⟩, fun x ρ => ⟨fun j _ => mem_erase.2 ⟨fun e => ?_, mem_univ _⟩, nofun⟩⟩
  · obtain ⟨h, hh⟩ : ∃ h, lead (G.on ρ) = some h := by
      obtain ⟨j, hj⟩ := h
      exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 hj)))
    have m : h ∈ G.on ρ \ G.C := (mem_sort _).1 (List.mem_of_mem_head? hh)
    have p := ok.1 h
    have v : ((spot G ρ).castLE (by decide : 128 ≤ 256)).val = G.point h - 1 := by
      show (spot G ρ).val = _
      rw [spot, hh]
      show (G.point h - 1) % 128 = _
      omega
    refine ⟨fun j hj => mem_erase.2 ⟨fun e => ?_, mem_univ _⟩, fun _ j hj e => (mem_erase.1 e).1 (Fin.ext ?_)⟩
    · have a := congrArg Fin.val e
      rw [place_old ok] at a
      have b := a.trans v
      have q := ok.1 j
      have : j = h := (ok.2 ρ).1.injOn (mem_coe.2 (mem_inter.1 hj).1) (mem_coe.2 (mem_sdiff.1 m).1) (by omega)
      exact (mem_sdiff.1 m).2 (this ▸ (mem_inter.1 hj).2)
    · cases Option.some.inj (hh.symm.trans hj)
      exact (place_old ok h).trans v.symm
  · have a := congrArg Fin.val e
    have p := ok.1 j
    have b : (G.point j - 1 + 128) % 256 = x.val := a
    have := x.2
    change x.val < 128 at this
    omega

end MoulinUnaided.Whole.Committees.OneWorld
