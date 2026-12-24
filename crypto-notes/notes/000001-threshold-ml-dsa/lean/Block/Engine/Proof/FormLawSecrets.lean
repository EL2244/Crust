import Block.Engine.Proof.BaseEach
import Block.Engine.Proof.FormProg
import Moulin.Proof.Engine.FormLawSecrets
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.comesFrom Hiding.drawnL Hiding.drawnP Hiding.family_embed Hiding.fromLists
  Hiding.fromLists_spread Hiding.goesTo Hiding.goesTo_comesFrom Hiding.goesTo_inj Hiding.spread lawOf_family_sum
  lawOf_pure)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} (j : Party G)
attribute [local irreducible] family elt

variable (l : Dist)
def secretDraw : Part G ⊕ Relation G → PartyProg G O := Sum.elim
  (fun x => if drawnP j x then elt x.stride (draw l) else pure 0) (fun x => if drawnL j x then elt x.stride (draw l) else pure 0)
def listDraw : Fin 2 ⊕ (Fin 44 ⊕ Fin 86) → PartyProg G O :=
  Sum.elim (fun _ => elt 1 (draw l)) (Sum.elim (fun _ => elt 16 (draw l)) fun i => elt (strides i) (draw l))
theorem secretDraw_goesTo (k : Fin 2 ⊕ (Fin 44 ⊕ Fin 86)) : secretDraw j l (goesTo j k) = listDraw l k := by
  rcases k with i | e | i
  · simp only [goesTo]; split_ifs <;> simp only [secretDraw, listDraw, Sum.elim_inl] <;>
      rw [if_pos (by simp only [drawnP])] <;> rfl
  · simp only [goesTo]; split_ifs <;> simp only [secretDraw, listDraw, Sum.elim_inl, Sum.elim_inr] <;>
      rw [if_pos (by simp only [drawnP, drawnL])] <;> rfl
  · have hs : strides i = if i.val < 2 then 1 else 128 := rfl
    simp only [goesTo, listDraw, Sum.elim_inr]
    split_ifs with h0 h1 h2
    all_goals simp only [secretDraw, Sum.elim_inl, Sum.elim_inr]
    all_goals rw [if_pos (by simp only [drawnP, drawnL]), hs]
    all_goals first | (rw [if_pos (by omega)]; rfl) | (rw [if_neg (by omega)]; rfl)
theorem secretDraw_none {x : Part G ⊕ Relation G} (h : comesFrom j x = none) : secretDraw j l x = pure 0 := by
  rcases x with (_ | _ | _ | ⟨i, e⟩ | g | r) | (⟨i, e⟩ | g | _ | g | r | c)
  · cases h
  · cases h
  · cases h
  · by_cases hi : i = j
    · subst hi; simp [comesFrom] at h
    · simp only [secretDraw, Sum.elim_inl]; exact if_neg (by simp [drawnP, hi])
  · cases h
  · simp only [secretDraw, Sum.elim_inl]; exact if_neg (by simp [drawnP])
  · by_cases hi : i = j
    · subst hi; simp [comesFrom] at h
    · simp only [secretDraw, Sum.elim_inr]; exact if_neg (by simp [drawnL, hi])
  · cases h
  · cases h
  · cases h
  · simp only [secretDraw, Sum.elim_inr]; exact if_neg (by simp [drawnL])
  · simp only [secretDraw, Sum.elim_inr]; exact if_neg (by simp [drawnL])
theorem family_secretDraw : lawD true (family (secretDraw j l)) = (lawD true (family (listDraw (G := G) l))).map (spread (goesTo j)) := by
  rw [lawD_eq, lawD_eq]
  refine family_embed _ (goesTo_inj j) _ _ (fun k => by rw [secretDraw_goesTo]) fun x hx => ?_
  have h : comesFrom j x = none := by
    cases h : comesFrom j x with
    | none => rfl
    | some k => exact absurd (goesTo_comesFrom j h) (hx k)
  rw [secretDraw_none j l h]; rfl
theorem secrets_eq : lawD true (secrets j l) = (lawD true (family (secretDraw j l))).map fun v => (v ∘ .inl, v ∘ .inr) := by
  rw [lawD_eq, lawD_eq, lawOf_family_sum, ← lawOf_map]
  simp only [map_bind, map_pure, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rfl
theorem lists_eq : lawD (G := G) true (do
    let gb ← drawList 2 1 l; let gc ← drawList 44 16 l; let gk ← drawCover l; pure (fromLists j gb gc gk)) =
    (lawD true (family (listDraw (G := G) l))).map fun v => fromLists j (v ∘ .inl) (v ∘ .inr ∘ .inl) (v ∘ .inr ∘ .inr) := by
  rw [lawD_eq, lawD_eq, lawOf_family_sum, ← lawOf_map]
  simp only [map_bind, map_pure, lawOf_bind, lawOf_pure]
  rw [lawOf_family_sum]
  simp only [lawOf_bind, lawOf_pure, PMF.bind_bind, PMF.pure_bind]
  rfl
theorem secrets_law' : lawD true (secrets j l) = lawD (G := G) true (do
    let gb ← drawList 2 1 l; let gc ← drawList 44 16 l; let gk ← drawCover l
    pure (coverW gk (part j (nth gb ·) gc), coverE gk (noise j gc))) := by
  rw [secrets_eq, family_secretDraw, PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext (fromLists_spread j))).trans (lists_eq j l).symm
end MoulinBlock.Engine.Hiding
