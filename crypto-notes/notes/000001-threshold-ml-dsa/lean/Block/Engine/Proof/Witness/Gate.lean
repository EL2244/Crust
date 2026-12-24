import Block.Engine.Proof.Inner
import Block.Engine.Proof.RunLaw
import Block.Engine.Proof.Witness.Plan
import Block.Engine.Witness.Game
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (mem_support_family)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness
open Classical Finset

theorem gates (hE : Enters) (hC : Calm) (hR : Reaches) (hL : Lifts) (hO : RangedOf) : Passable := by
  intro G F H U base coins takes ρ t n v I hG ht hn hd hU hF hP ⟨z, σ, hz⟩ ⟨y, hy, hT, hc⟩
  obtain ⟨s, hs, τ, c, hD, hτ, hf, rfl, hg⟩ := hR G t (ρ.lay t) n 0 z σ hG ht hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz _ 0 (fun j => (τ j).x) hD rfl rfl hf)
  obtain ⟨a, hk, -, -, -, ha⟩ := hC G _ ⟨τ, c, 0⟩ hD (fun j _ => hO G j _ _ (hτ j)) out ho hg
  obtain ⟨e, he, go⟩ := hE G F H U base coins takes ρ s t n 0 (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) a out
    hG ht (Nat.zero_lt_of_lt hc) hn hd hU hF hP (by
      rw [hL, PMF.mem_support_bind_iff]
      refine ⟨τ, by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j _) ▸ hτ j, ?_⟩
      rw [PMF.mem_support_bind_iff]
      exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩)
    (fun j hj => if_pos hj) fun j hj => (ha j hj).1
  obtain ⟨r, hr⟩ := (distM H (U.enter v e y.2)).support_nonempty
  obtain ⟨x, l, hx⟩ := go v y.2 r.1 r.2 hc hr
  have hs' : r.1.isSome := (hU.fits v e y.2).2 (he.1 ▸ hT) r hr
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [← PMF.mem_support_iff, lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨s, (congrArg (s ∈ PMF.support ·) (lawM_string (G := G) H)).mpr hs, ?_⟩
  rw [lawM_bind, PMF.mem_support_bind_iff]
  refine ⟨((r.1, x), coins r.2 l), ?_, by simp [distM, hs']⟩
  rw [Upper.play, lawM_bind, PMF.mem_support_bind_iff]
  have e : around { U with init := I } = around U := by funext x w; cases x <;> rfl
  refine ⟨y, hy, ?_⟩
  obtain ⟨i, w⟩ := y
  dsimp only
  rw [e]
  exact hx
end MoulinBlock.Engine.Witness
