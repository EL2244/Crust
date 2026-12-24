import Block.Engine.Proof.FormLawSecrets
import Moulin.Proof.Engine.FormLawDrawn
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Dist.wide Hiding.eight Hiding.eightAt_inj Hiding.eightAt_surj Hiding.eight_spread Hiding.nth_at)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} (j : Party G)
attribute [local irreducible] family elt drawLoose

theorem eight_law' (l : Dist) : lawD (G := G) true (do
    let gb ← drawList 2 1 l; let e0 ← drawList 1 1 l; let e1 ← drawList 1 1 l; pure (eight gb e0 e1)) =
    lawD (G := G) true (drawList 4 1 l) := by
  have h1 : lawD (G := G) true (do
      let gb ← drawList 2 1 l; let e0 ← drawList 1 1 l; let e1 ← drawList 1 1 l; pure (eight gb e0 e1)) =
      (lawD true (family fun _ : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) => (elt 1 (draw l) : PartyProg G O))).map
        fun v => eight (v ∘ .inl) (v ∘ .inr ∘ .inl) (v ∘ .inr ∘ .inr) := by
    rw [lawD_eq, lawD_eq, lawOf_family_sum, ← lawOf_map]
    simp only [map_bind, map_pure, lawOf_bind, lawOf_pure]
    rw [lawOf_family_sum]
    simp only [lawOf_bind, lawOf_pure, PMF.bind_bind, PMF.pure_bind]
    rfl
  rw [h1, funext eight_spread, drawList, lawD_eq, lawD_eq]
  exact (family_embed (β := O) _ eightAt_inj (fun _ => (elt 1 (draw l) : PartyProg G O)) (fun _ => elt 1 (draw l)) (fun _ => rfl)
    fun i hi => absurd (eightAt_surj i) (by push Not; exact hi)).symm

theorem sec_full (n : Fin 656 → O) (gb : Fin 2 → O) (e0 e1 : Fin 1 → O) (c : Fin 44 → O) (loose : Inputs)
    (X : Fin 86 → O) (ym : Fin 3 → Fin 256 → ℤ) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O) :
    full (sec j n (eight gb e0 e1) c loose) X ym cu gm =
      ⟨(fromLists j gb c X).1, (fromLists j gb c X).2, n, e0, e1, ym, cu, gm, loose⟩ := by
  have hp : part j (eight gb e0 e1) c = part j (nth gb ·) c := by
    funext p; rcases p with _ | _ | _ | _ | _ | _ <;> simp [part, eight]
  have h0 : (fun r : Fin 1 => nth (eight gb e0 e1) (2 + r)) = e0 := by
    funext r; rw [nth_at _ (show 2 + r.val < 4 by omega)]
    simp only [eight, if_neg (show ¬ 2 + r.val < 2 by omega), if_pos (show 2 + r.val < 3 by omega),
      nth_at _ (show 2 + r.val - 2 < 1 by omega)]
    congr 1; ext; simp only; omega
  have h1 : (fun r : Fin 1 => nth (eight gb e0 e1) (3 + r)) = e1 := by
    funext r; rw [nth_at _ (show 3 + r.val < 4 by omega)]
    simp only [eight, if_neg (show ¬ 3 + r.val < 2 by omega), if_neg (show ¬ 3 + r.val < 3 by omega),
      nth_at _ (show 3 + r.val - 3 < 1 by omega)]
    congr 1; ext; simp only; omega
  simp only [full, sec, fromLists, hp, h0, h1]
theorem drawn_law' {blk : Bool} : lawD true (drawn j blk) = lawD (G := G) true (do
    let n ← drawList 656 1 (.wide 16 9062201101803); let b ← drawList 4 1 .small; let c ← drawList 44 16 .small
    let loose ← drawLoose; let X ← drawCover .small
    let ym ← drawYm blk; let cu ← drawCu; let ga ← drawGa blk; let u ← drawGm
    pure (full (sec j n b c loose) X ym cu (masks cu ga u))) := by
  have hb : lawOf (portLaw true) (drawList (G := G) 4 1 .small) = lawOf (portLaw (G := G) true) (do
      let gb ← drawList 2 1 .small; let e0 ← drawList 1 1 .small; let e1 ← drawList 1 1 .small
      pure (eight gb e0 e1)) := by rw [← lawD_eq, ← lawD_eq, eight_law']
  have hs : lawOf (portLaw true) (secrets j .small) = lawOf (portLaw (G := G) true) (do
      let gb ← drawList 2 1 .small; let gc ← drawList 44 16 .small; let gk ← drawCover .small
      pure (fromLists j gb gc gk)) := by rw [← lawD_eq, ← lawD_eq, secrets_law']; rfl
  rw [lawD_eq, lawD_eq]
  unfold drawn
  simp only [lawOf_bind, lawOf_pure]
  rw [hs, hb]
  simp only [lawOf_bind, lawOf_pure, PMF.bind_bind, PMF.pure_bind, sec_full]
  simp only [drawList, drawCover, drawYm, drawCu, drawGa, drawGm]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 656 => elt 1 (draw (.wide 16 9062201101803))))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 44 => elt 16 (draw .small)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun i : Fin 86 => elt (strides i) (draw .small)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun i : Fin 3 => family fun _ : Fin 256 =>
    draw (![projMask blk, Dist.wide 5 5778, Dist.wide 6 0] i)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 3 => family fun _ : Fin 8 => interval (9 * 2 ^ 152)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 3 => family fun _ : Fin 8 => draw (claimMask blk)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 36 => elt 128 (below Q)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) drawLoose)]
  rfl
end MoulinBlock.Engine.Hiding
