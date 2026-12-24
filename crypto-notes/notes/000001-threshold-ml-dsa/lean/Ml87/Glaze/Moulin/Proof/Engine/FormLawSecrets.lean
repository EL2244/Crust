import Ml87.Glaze.Moulin.Proof.Engine.FormLawEmbed
import Ml87.Glaze.Moulin.Proof.Engine.FormProg
-- A copy of `Moulin.Proof.Engine.FormLawSecrets`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} (j : Party G)
attribute [local irreducible] family elt

def goesTo (j : Party G) : Fin 2 ⊕ (Fin 44 ⊕ Fin 86) → Part G ⊕ Relation G
  | .inl i => .inl (if i.val = 0 then .sk else .uk)
  | .inr (.inl e) => if h : e.val < 6 then .inl (.rk j ⟨e, h⟩) else if h' : e.val < 12 then .inr (.ua j ⟨e - 6, by omega⟩)
      else .inr (.ub ⟨e - 12, by omega⟩)
  | .inr (.inr i) => if i.val = 0 then .inl .ck else if i.val = 1 then .inr .ca
      else if h : i.val < 44 then .inl (.cn ⟨i - 2, by omega⟩) else .inr (.cb ⟨i - 44, by omega⟩)
def comesFrom (j : Party G) : Part G ⊕ Relation G → Option (Fin 2 ⊕ (Fin 44 ⊕ Fin 86))
  | .inl .sk => some (.inl 0) | .inl .uk => some (.inl 1) | .inl .ck => some (.inr (.inr 0))
  | .inl (.rk i e) => if i = j then some (.inr (.inl ⟨e, by omega⟩)) else none
  | .inl (.cn g) => some (.inr (.inr ⟨2 + g, by omega⟩)) | .inl (.lk _) => none
  | .inr (.ua i e) => if i = j then some (.inr (.inl ⟨6 + e, by omega⟩)) else none
  | .inr (.ub g) => some (.inr (.inl ⟨12 + g, by omega⟩)) | .inr .ca => some (.inr (.inr 1))
  | .inr (.cb g) => some (.inr (.inr ⟨44 + g, by omega⟩)) | .inr (.ko _) | .inr (.cl _) => none
theorem comesFrom_goesTo (k : Fin 2 ⊕ (Fin 44 ⊕ Fin 86)) : comesFrom j (goesTo j k) = some k := by
  rcases k with i | e | i
  · rcases i with ⟨_ | _ | _, hi⟩ <;> first | rfl | omega
  · simp only [goesTo]; split_ifs with h1 h2
    · simp [comesFrom]
    · simp only [comesFrom, if_true]; congr 3; ext; dsimp only; omega
    · simp only [comesFrom]; congr 3; ext; dsimp only; omega
  · simp only [goesTo]; split_ifs with h0 h1 h2
    · simp only [comesFrom]; congr 3; ext; simp; omega
    · simp only [comesFrom]; congr 3; ext; simp; omega
    · simp only [comesFrom]; congr 3; ext; simp; omega
    · simp only [comesFrom]; congr 3; ext; simp; omega
theorem goesTo_inj : Injective (goesTo j) := fun x y h => by
  have := comesFrom_goesTo j x; rw [h, comesFrom_goesTo] at this; exact (Option.some_injective _ this).symm
theorem goesTo_comesFrom {x : Part G ⊕ Relation G} {k : Fin 2 ⊕ (Fin 44 ⊕ Fin 86)} (h : comesFrom j x = some k) : goesTo j k = x := by
  rcases x with (_ | _ | _ | ⟨i, e⟩ | g | r) | (⟨i, e⟩ | g | _ | g | r | c)
  all_goals first
    | (by_cases hi : i = j
       · subst hi; simp only [comesFrom, if_true] at h; obtain rfl := (Option.some_injective _ h).symm
         simp only [goesTo]; split_ifs <;> first | rfl | (congr 2; ext; dsimp only; omega) | (exfalso; omega)
       · simp only [comesFrom, hi, if_false] at h; cases h)
    | (simp only [comesFrom] at h
       first
        | (cases h; rfl)
        | (obtain rfl := (Option.some_injective _ h).symm; simp only [goesTo]
           split_ifs <;> first | rfl | (congr 2; ext; dsimp only; omega) | (exfalso; omega))
        | cases h)
theorem goesTo_ne {x : Part G ⊕ Relation G} (h : comesFrom j x = none) (k : Fin 2 ⊕ (Fin 44 ⊕ Fin 86)) : goesTo j k ≠ x :=
  fun hk => by rw [← hk, comesFrom_goesTo] at h; cases h
theorem spread_goesTo {β : Type} [Zero β] (v : Fin 2 ⊕ (Fin 44 ⊕ Fin 86) → β) (x : Part G ⊕ Relation G) :
    spread (goesTo j) v x = (comesFrom j x).elim 0 v := by
  cases h : comesFrom j x with
  | none => exact spread_off v (goesTo_ne j h)
  | some k => rw [← goesTo_comesFrom j h, spread_at (goesTo_inj j)]; rfl

variable (l : Dist)
def drawnP : Part G → Prop | .lk _ => False | .rk i _ => i = j | _ => True
def drawnL : Relation G → Prop | .ko _ | .cl _ => False | .ua i _ => i = j | _ => True
def secretDraw : Part G ⊕ Relation G → PartyProg G O := Sum.elim
  (fun x => if drawnP j x then elt x.stride (draw l) else pure 0) (fun x => if drawnL j x then elt x.stride (draw l) else pure 0)
def listDraw : Fin 2 ⊕ (Fin 44 ⊕ Fin 86) → PartyProg G O :=
  Sum.elim (fun _ => elt 1 (draw l)) (Sum.elim (fun _ => elt 16 (draw l)) fun i => elt (strides i) (draw l))
theorem nth_at {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) {i : ℕ} (h : i < n) : nth v i = v ⟨i, h⟩ := dif_pos h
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
def fromLists (gb : Fin 2 → O) (gc : Fin 44 → O) (gk : Fin 86 → O) : (Part G → O) × (Relation G → O) :=
  (coverW gk (part j (nth gb ·) gc), coverE gk (noise j gc))
theorem lists_eq : lawD (G := G) true (do
    let gb ← drawList 2 1 l; let gc ← drawList 44 16 l; let gk ← drawCover l; pure (fromLists j gb gc gk)) =
    (lawD true (family (listDraw (G := G) l))).map fun v => fromLists j (v ∘ .inl) (v ∘ .inr ∘ .inl) (v ∘ .inr ∘ .inr) := by
  rw [lawD_eq, lawD_eq, lawOf_family_sum, ← lawOf_map]
  simp only [map_bind, map_pure, lawOf_bind, lawOf_pure]
  rw [lawOf_family_sum]
  simp only [lawOf_bind, lawOf_pure, PMF.bind_bind, PMF.pure_bind]
  rfl
theorem fromLists_spread (v : Fin 2 ⊕ (Fin 44 ⊕ Fin 86) → O) :
    ((spread (goesTo j) v) ∘ .inl, (spread (goesTo j) v) ∘ .inr) =
      fromLists j (v ∘ .inl) (v ∘ .inr ∘ .inl) (v ∘ .inr ∘ .inr) := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · simp only [Function.comp_apply, spread_goesTo, fromLists, coverW, part]
    rcases x with _ | _ | _ | ⟨i, e⟩ | g | r
    · rfl
    · rfl
    · rfl
    · by_cases hi : i = j
      · subst hi; simp only [comesFrom, if_true, Option.elim, nth_at _ (show e.val < 44 by omega), Function.comp_apply]
      · simp only [comesFrom, hi, if_false, Option.elim]
    · simp only [comesFrom, Option.elim, nth_at _ (show 2 + g.val < 86 by omega), Function.comp_apply]
    · rfl
  · simp only [Function.comp_apply, spread_goesTo, fromLists, coverE, noise]
    rcases x with ⟨i, e⟩ | g | _ | g | r | c
    · by_cases hi : i = j
      · subst hi; simp only [comesFrom, if_true, Option.elim, nth_at _ (show 6 + e.val < 44 by omega), Function.comp_apply]
      · simp only [comesFrom, hi, if_false, Option.elim]
    · simp only [comesFrom, Option.elim, nth_at _ (show 12 + g.val < 44 by omega), Function.comp_apply]
    · rfl
    · simp only [comesFrom, Option.elim, nth_at _ (show 44 + g.val < 86 by omega), Function.comp_apply]
    · rfl
    · rfl
theorem secrets_law' : lawD true (secrets j l) = lawD (G := G) true (do
    let gb ← drawList 2 1 l; let gc ← drawList 44 16 l; let gk ← drawCover l
    pure (coverW gk (part j (nth gb ·) gc), coverE gk (noise j gc))) := by
  rw [secrets_eq, family_secretDraw, PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext (fromLists_spread j))).trans (lists_eq j l).symm
end Moulin.Engine.Hiding
