import Block.Engine.Proof.Party
import MoulinUnaided.Proof.EngineWitness.OwnRound
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Relation.mod size_strand_le sum_strand)
export MoulinUnaided.Engine (Witness.read_Γ Witness.read_Θ Witness.strand_of_zero)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness
open Classical Finset
variable {G : Setup}

theorem answer_eq (D : Scene G) (γ : O) (z : Moulin.Engine.Part G → O) {T : ℕ} (hT : T ≤ 128)
    (hrk : ∀ i e, D.V (.z (.rk i e)) = z (.rk i e)) (hck : D.V (.z .ck) = z .ck)
    (hsk : size (z .sk) ≤ 4600 * T) (huk : size (z .uk) ≤ 4600 * T) (hub : ∀ g, size (D.err γ D.V z (.ub g)) ≤ 4600 * T)
    (hcn : ∀ g, size (z (.cn g)) ≤ 4600 * T) (hcb : ∀ g, size (D.err γ D.V z (.cb g)) ≤ 4600 * T)
    (hlk : ∀ r, size (z (.lk r)) ≤ 27 * 2 ^ 45 * T) (hko : ∀ r, size (D.err γ D.V z (.ko r)) ≤ 27 * 2 ^ 45 * T) :
    D.answer γ = z := by
  have kub (z0 : Moulin.Engine.Part G → O) (h0 : ∀ i e, z0 (.rk i e) = z (.rk i e)) (hs : z0 .sk = 0) (hu : z0 .uk = 0) (g : Fin 32) :
      rounded Θ (D.err γ D.V z0 (.ub g)) = strand 16 (g % 16) (if g.val < 16 then z .sk else z .uk) := by
    have he := hub g
    simp only [Scene.err, Scene.b, Scene.map, Scene.plain, Relation.mod, h0, hs, hu, ite_self, strand_of_zero, smul_zero,
      add_zero] at he ⊢
    rw [← sub_sub] at he
    exact read_Θ hT ((size_strand_le (by norm_num) _ _).trans (by split_ifs; exacts [hsk, huk])) he
  have kcb (z0 : Moulin.Engine.Part G → O) (hc : z0 .ck = z .ck) (g : Fin 42) (hn : z0 (.cn g) = 0) :
      rounded Θ (D.err γ D.V z0 (.cb g)) = z (.cn g) := by
    have he := hcb g
    simp only [Scene.err, Scene.b, Scene.map, Scene.plain, Relation.mod, hc, hn, smul_zero, add_zero] at he ⊢
    rw [← sub_sub] at he
    exact read_Θ hT (hcn g) he
  have kko (z1 : Moulin.Engine.Part G → O) (hs : z1 .sk = z .sk) (hu : z1 .uk = z .uk) (r : Fin 1) (hl : z1 (.lk r) = 0) :
      rounded Γ (D.err γ D.V z1 (.ko r)) = z (.lk r) := by
    have he := hko r
    simp only [Scene.err, Scene.b, Scene.map, Scene.plain, Relation.mod, hs, hu, hl, smul_zero, add_zero] at he ⊢
    rw [← sub_sub] at he
    exact read_Γ hT (hlk r) he
  have ksk (z0 : Moulin.Engine.Part G → O) (h0 : ∀ i e, z0 (.rk i e) = z (.rk i e)) (hs : z0 .sk = 0) (hu : z0 .uk = 0) :
      ∑ g ∈ range 16, Z ^ g * nth (fun g => rounded Θ (D.err γ D.V z0 (.ub g))) g = z .sk := by
    conv_rhs => rw [← sum_strand (d := 16) (by norm_num) (z .sk)]
    refine sum_congr rfl fun g hg => ?_
    have hg := mem_range.1 hg
    rw [nth, dif_pos (by omega), kub z0 h0 hs hu]
    simp only [Nat.mod_eq_of_lt hg, if_pos hg]
  have kuk (z0 : Moulin.Engine.Part G → O) (h0 : ∀ i e, z0 (.rk i e) = z (.rk i e)) (hs : z0 .sk = 0) (hu : z0 .uk = 0) :
      ∑ g ∈ range 16, Z ^ g * nth (fun g => rounded Θ (D.err γ D.V z0 (.ub g))) (16 + g) = z .uk := by
    conv_rhs => rw [← sum_strand (d := 16) (by norm_num) (z .uk)]
    refine sum_congr rfl fun g hg => ?_
    have hg := mem_range.1 hg
    rw [nth, dif_pos (by omega), kub z0 h0 hs hu]
    have h1 : (16 + g) % 16 = g := by omega
    have h2 : ¬ 16 + g < 16 := by omega
    simp only [h1, if_neg h2]
  funext p
  rcases p with (_ | _ | _ | ⟨i, e⟩ | g | r)
  · exact ksk _ hrk rfl rfl
  · exact kuk _ hrk rfl rfl
  · exact hck
  · exact hrk i e
  · exact kcb _ hck g rfl
  · refine kko _ ?_ ?_ r rfl
    · exact ksk _ hrk rfl rfl
    · exact kuk _ hrk rfl rfl
end MoulinBlock.Engine.Witness
