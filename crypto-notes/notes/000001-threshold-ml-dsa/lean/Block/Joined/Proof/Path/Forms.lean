import Block.Joined.Proof.Path.Signs
import Block.Joined.Proof.Names.Law
import Block.Joined.Proof.Box.Block
/-! # The form of the outputs on true values -/
open Moulin Moulin.Proof
noncomputable section
namespace Block.Joined.Path
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Block.Joined.Names Shared.Games
variable {Ω : Type} {Z : States Ω} {V : View} {ω : Ω} {G : Setup}

variable (hT : ω ∈ Aux Z V ∩ Tr Z V (Open V))
include hT
theorem made_form (hG : G.Ok) (hq : V.Squares) (hg : V.Goods ∧ V.Cubes) (hk : V.k = .keygen) {ρ} (hr : V.r = (G.cls ρ).row) :
    let φ := Z.φ V.k ω; let r := (G.cls ρ).row
    ∃ (e : Proof.Signs) (x : Moving) (tk β qm β' t₁ t₂ t₃ : _), (fun p => V.sh (.Δ p)) = MoulinUnaided.Box.whole r (keyOf e) tk - (fun p => φ (V.base (.inl p))) ∧
      moveFrom V.sh (φ ∘ V.held) = (Conversion.blank t₁).plus (Proof.modP (keyOf e)).1 x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      teeFrom V.sh (φ ∘ V.held) = (blankTee t₂ t₃).plus r (keyOf e) qm β β' := by
  intro φ r
  have := (plays_making hG subset_rfl hq hg hk hr).meets hT.1 hT.2 (image_making (φ_one Z ω) ρ V.g)
    (Q := fun o => ∃ (e : Proof.Signs) (x : Moving) (tk β qm β' t₁ t₂ t₃ : _),
      o.Δ = MoulinUnaided.Box.whole r (keyOf e) tk - (fun p => o.deal.point none (.inl p)) ∧
      o.move = (Conversion.blank t₁).plus (Proof.modP (keyOf e)).1 x.1 x.2.1 x.2.2.1 x.2.2.2 ∧
      o.tee = (blankTee t₂ t₃).plus r (keyOf e) qm β β') fun view => by
    rw [total_making]
    refine ENNReal.tsum_eq_zero.2 fun k => sum_eq_zero fun b _ => sum_eq_zero fun co _ => ite_eq_right_iff.2 fun _ => ?_
    obtain ⟨Δ, t₁, t₂, t₃, M, e⟩ := total_keyRest (G.cls ρ) view (0 + Fintype.card (Fin 6))
    refine (e k _).trans (mul_eq_zero_of_right _ ?_)
    simp only [ENNReal.tsum_eq_zero, ite_eq_right_iff, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
    exact fun e x tk β qm β' h => ⟨e, x, tk, β, qm, β', t₁, t₂, t₃, h.trans (congrArg _ (funext fun p => by simp [node])), rfl, rfl⟩
  simpa only [KeygenOut.map, Dealt.map, Names.dealt, moveFrom_map, teeFrom_map, node, Option.elim_none, zero_pow (Nat.succ_ne_zero _), zero_smul, sum_const_zero,
    add_zero] using this
theorem block_form (hq : V.Squares) (hk : V.k = .block) : let o := blockFrom V.sh (Z.φ V.k ω ∘ V.held)
    ∃ d, o = (o.map fun _ => 0).plus V.r V.pub d := by
  have := (plays_block subset_rfl hq hk).meets hT.1 hT.2 (Box.image_block (φ_one Z ω) V.r V.pub)
    (Q := fun o => ∃ d, o = (o.map fun _ => 0).plus V.r V.pub d) fun view => by
    obtain ⟨t, N, w, e⟩ := Box.total_block V.r V.pub view 0
    rw [e]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun d => if_pos ⟨d, ?_⟩)
    rw [Box.Block.plus_zero, Box.Block.map_map]
    rfl
  rwa [blockFrom_map] at this
end Block.Joined.Path
