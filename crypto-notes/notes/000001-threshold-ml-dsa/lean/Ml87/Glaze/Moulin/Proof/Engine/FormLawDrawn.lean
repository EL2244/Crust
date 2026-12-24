import Ml87.Glaze.Moulin.Proof.Engine.FormLawSecrets
-- A copy of `Moulin.Proof.Engine.FormLawDrawn`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} (j : Party G)
attribute [local irreducible] family elt drawLoose

def eight (gb : Fin 2 → O) (e0 e1 : Fin 1 → O) (i : Fin 4) : O :=
  if i.val < 2 then nth gb i else if i.val < 3 then nth e0 (i - 2) else nth e1 (i - 3)
def eightAt : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → Fin 4
  | .inl i => ⟨i, by omega⟩ | .inr (.inl r) => ⟨2 + r, by omega⟩ | .inr (.inr r) => ⟨3 + r, by omega⟩
theorem eightAt_inj : Injective eightAt := by
  intro x y h
  rcases x with i | r | r <;> rcases y with i' | r' | r' <;> simp only [eightAt, Fin.mk.injEq] at h
  all_goals first | (congr 1; ext; omega) | (congr 2; ext; omega) | omega
theorem eightAt_surj (i : Fin 4) : ∃ k, eightAt k = i := by
  by_cases h : i.val < 2
  · exact ⟨.inl ⟨i, h⟩, Fin.ext rfl⟩
  · by_cases h' : i.val < 3
    · exact ⟨.inr (.inl ⟨i - 2, by omega⟩), Fin.ext (by simp only [eightAt]; omega)⟩
    · exact ⟨.inr (.inr ⟨i - 3, by omega⟩), Fin.ext (by simp only [eightAt]; omega)⟩
theorem eight_spread (v : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → O) :
    eight (v ∘ .inl) (v ∘ .inr ∘ .inl) (v ∘ .inr ∘ .inr) = spread eightAt v := by
  funext i
  obtain ⟨k, rfl⟩ := eightAt_surj i
  rw [spread_at eightAt_inj]
  rcases k with i | r | r
  · simp only [eight, eightAt, if_pos i.isLt, nth_at _ i.isLt, Function.comp_apply]
  · simp only [eight, eightAt, if_neg (show ¬ 2 + r.val < 2 by omega), if_pos (show 2 + r.val < 3 by omega),
      nth_at _ (show 2 + r.val - 2 < 1 by omega), Function.comp_apply]
    congr 3; ext; simp only; omega
  · simp only [eight, eightAt, if_neg (show ¬ 3 + r.val < 2 by omega), if_neg (show ¬ 3 + r.val < 3 by omega),
      nth_at _ (show 3 + r.val - 3 < 1 by omega), Function.comp_apply]
    congr 3; ext; simp only; omega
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

theorem sec_full (n : Fin 176 → O) (gb : Fin 2 → O) (e0 e1 : Fin 1 → O) (c : Fin 44 → O) (loose : Inputs)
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
theorem drawn_law' : lawD true (drawn j) = lawD (G := G) true (do
    let n ← drawList 176 1 (.wide 16 9062201101803); let b ← drawList 4 1 .small; let c ← drawList 44 16 .small
    let loose ← drawLoose; let X ← drawCover .small
    let ym ← drawYm; let cu ← drawCu; let ga ← drawGa; let u ← drawGm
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
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 176 => elt 1 (draw (.wide 16 9062201101803))))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 44 => elt 16 (draw .small)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun i : Fin 86 => elt (strides i) (draw .small)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun i : Fin 3 => family fun _ : Fin 256 =>
    draw (![Dist.wide 21 182778553957199204, Dist.wide 5 5778, Dist.wide 6 0] i)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 3 => family fun _ : Fin 8 => interval (9 * 2 ^ 152)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 3 => family fun _ : Fin 8 => draw (.wide 51 0)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) (family fun _ : Fin 36 => elt 128 (below Q)))]
  simp only [PMF.bind_comm (lawOf (portLaw (G := G) true) drawLoose)]
  rfl
end Moulin.Engine.Hiding
