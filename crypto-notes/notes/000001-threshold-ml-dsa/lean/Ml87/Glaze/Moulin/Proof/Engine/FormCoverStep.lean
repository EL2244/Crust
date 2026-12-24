import Ml87.Glaze.Moulin.Proof.Engine.FormCalcQuiet
import Ml87.Glaze.Moulin.Proof.Engine.FormLaw
-- A copy of `Moulin.Proof.Engine.FormCoverStep`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding.Cover
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} (j : Party G)

attribute [local irreducible] family elt hidden Scene.exchange Scene.finish opening toss

theorem lift_bind' (p : PartyProg G α) (g : α → PartyProg G β) :
    (OptionT.lift (p >>= g) : Steps G β) = OptionT.lift p >>= fun a => OptionT.lift (g a) := by
  apply OptionT.ext
  simp only [OptionT.run_bind, OptionT.run_lift, bind_assoc, pure_bind, Option.elimM, Option.elim]
theorem lift_map_bind {γ : Type} (φ : α → β) (q : PartyProg G α) (F : β → Steps G γ) :
    (OptionT.lift (φ <$> q) : Steps G β) >>= F = OptionT.lift q >>= fun a => F (φ a) := by
  apply OptionT.ext
  simp only [OptionT.run_bind, OptionT.run_lift, map_eq_pure_bind, bind_assoc, pure_bind, Option.elimM, Option.elim]
def override (A : Fin 86 → O) (x : FirstDraws G) : FirstDraws G := { x with w := coverW A x.w, e := coverE A x.e }
theorem coverW_coverW (A B : Fin 86 → O) (w : Part G → O) : coverW A (coverW B w) = coverW A w := by
  funext p; cases p <;> rfl
theorem coverE_coverE (A B : Fin 86 → O) (e : Relation G → O) : coverE A (coverE B e) = coverE A e := by
  funext l; cases l <;> rfl
theorem secrets_override (l : Dist) : lawD true (do
    let X ← drawCover l; let r ← secrets j l; pure (coverW X r.1, coverE X r.2)) = lawD (G := G) true (secrets j l) := by
  rw [secrets_law j l]
  have h1 : lawD (G := G) true (do let X ← drawCover l; let r ← secrets j l; pure (coverW X r.1, coverE X r.2)) =
      lawD (G := G) true (do
        let X ← drawCover l
        let r ← (do let gb ← drawList 2 1 l; let gc ← drawList 44 16 l; let gk ← drawCover l
                    pure (coverW gk (part j (nth gb ·) gc), coverE gk (noise j gc)))
        pure (coverW X r.1, coverE X r.2)) := by
    rw [lawD_bind, lawD_bind]; congr 1; funext X; rw [lawD_bind, lawD_bind, secrets_law]
  rw [h1]
  simp only [bind_assoc, pure_bind, coverW_coverW, coverE_coverE]
  rw [lawD_eq, lawD_eq]
  calc _ = lawOf (portLaw true) (do
        let X ← drawCover (G := G) l; let gb ← drawList 2 1 l; let gc ← drawList 44 16 l
        pure (coverW X (part j (nth gb ·) gc), coverE X (noise j gc))) := by
        refine lawOf_bind_congr _ _ fun X _ => lawOf_bind_congr _ _ fun gb _ => lawOf_bind_congr _ _ fun gc _ => ?_
        exact lawOf_drop _ _ _
    _ = lawOf (portLaw true) (do
        let gb ← drawList 2 1 l; let X ← drawCover (G := G) l; let gc ← drawList 44 16 l
        pure (coverW X (part j (nth gb ·) gc), coverE X (noise j gc))) := lawOf_comm _ _ _ _
    _ = _ := lawOf_bind_congr _ _ fun gb _ => lawOf_comm _ _ _ _
theorem drawn_override (f : FirstDraws G → Steps G β) :
    Alike (OptionT.lift (drawn j) >>= f)
      (OptionT.lift (drawCover .small) >>= fun X => OptionT.lift (drawn j) >>= fun x => f (override X x)) := by
  refine Alike.symm ?_
  have hlaw : (lawD true (do let X ← drawCover .small; let x ← drawn j; pure (X, x))).map (fun p => override p.1 p.2) =
      lawD (G := G) true (drawn j) := by
    rw [← lawD_map, drawn_law]
    have h1 : lawD (G := G) true ((fun p => override p.1 p.2) <$> do let X ← drawCover .small; let x ← drawn j; pure (X, x)) =
        lawD (G := G) true (do
          let X ← drawCover .small
          let x ← (do
            let n ← drawList 176 1 (.wide 16 9062201101803); let b ← drawList 4 1 .small; let c ← drawList 44 16 .small
            let loose ← drawLoose; let X ← drawCover .small
            let ym ← drawYm; let cu ← drawCu; let ga ← drawGa; let u ← drawGm
            pure (full (sec j n b c loose) X ym cu (masks cu ga u)))
          pure (override X x)) := by
      simp only [map_bind, map_pure]
      rw [lawD_bind, lawD_bind]; congr 1; funext X; rw [lawD_bind, lawD_bind, drawn_law]
    rw [h1]
    have hf (X X0 : Fin 86 → O) (s : FirstDraws G) ym cu gm : override X (full s X0 ym cu gm) = full s X ym cu gm := by
      simp only [override, full, coverW_coverW, coverE_coverE]
    simp only [bind_assoc, pure_bind, hf]
    rw [lawD_eq, lawD_eq]
    calc _ = lawOf (portLaw true) (do
          let X ← drawCover (G := G) .small
          let n ← drawList 176 1 (.wide 16 9062201101803); let b ← drawList 4 1 .small; let c ← drawList 44 16 .small
          let loose ← drawLoose
          let ym ← drawYm; let cu ← drawCu; let ga ← drawGa; let u ← drawGm
          pure (full (sec j n b c loose) X ym cu (masks cu ga u))) := by
          refine lawOf_bind_congr _ _ fun X _ => lawOf_bind_congr _ _ fun n _ => lawOf_bind_congr _ _ fun b _ => ?_
          refine lawOf_bind_congr _ _ fun c _ => lawOf_bind_congr _ _ fun loose _ => ?_
          exact lawOf_drop _ _ _
      _ = lawOf (portLaw true) (do
          let n ← drawList 176 1 (.wide 16 9062201101803); let X ← drawCover (G := G) .small
          let b ← drawList 4 1 .small; let c ← drawList 44 16 .small
          let loose ← drawLoose
          let ym ← drawYm; let cu ← drawCu; let ga ← drawGa; let u ← drawGm
          pure (full (sec j n b c loose) X ym cu (masks cu ga u))) := lawOf_comm _ _ _ _
      _ = lawOf (portLaw true) (do
          let n ← drawList 176 1 (.wide 16 9062201101803); let b ← drawList 4 1 .small; let X ← drawCover (G := G) .small
          let c ← drawList 44 16 .small
          let loose ← drawLoose
          let ym ← drawYm; let cu ← drawCu; let ga ← drawGa; let u ← drawGm
          pure (full (sec j n b c loose) X ym cu (masks cu ga u))) := lawOf_bind_congr _ _ fun n _ => lawOf_comm _ _ _ _
      _ = lawOf (portLaw true) (do
          let n ← drawList 176 1 (.wide 16 9062201101803); let b ← drawList 4 1 .small; let c ← drawList 44 16 .small
          let X ← drawCover (G := G) .small
          let loose ← drawLoose
          let ym ← drawYm; let cu ← drawCu; let ga ← drawGa; let u ← drawGm
          pure (full (sec j n b c loose) X ym cu (masks cu ga u))) :=
          lawOf_bind_congr _ _ fun n _ => lawOf_bind_congr _ _ fun b _ => lawOf_comm _ _ _ _
      _ = _ := lawOf_bind_congr _ _ fun n _ => lawOf_bind_congr _ _ fun b _ => lawOf_bind_congr _ _ fun c _ =>
          lawOf_comm _ _ _ _
  have h := Alike.law (G := G) (q := do let X ← drawCover .small; let x ← drawn j; pure (X, x)) (q' := drawn j)
    ((quiet_drawCover _).bind fun _ => (quiet_drawn j).bind fun _ => Quiet.pure _) (quiet_drawn j)
    (fun p => override p.1 p.2) hlaw f
  refine Alike.trans ?_ h
  rw [lift_bind', bind_assoc]
  refine Alike.bind (.refl _) fun X => ?_
  rw [lift_bind', bind_assoc]
  exact Alike.bind (.refl _) fun x => .refl _
theorem masks_override (l : Dist) (K : (Part G → O) × (Relation G → O) → Steps G β) :
    Alike (OptionT.lift (secrets j l) >>= K)
      (OptionT.lift (drawCover l) >>= fun g => OptionT.lift (secrets j l) >>= fun r => K (coverW g r.1, coverE g r.2)) := by
  refine Alike.symm ?_
  have h := Alike.law (G := G) (q := do let X ← drawCover l; let r ← secrets j l; pure (X, r)) (q' := secrets j l)
    (quiet_drawCover l |>.bind fun _ => (quiet_secrets j l).bind fun _ => Quiet.pure _)
    (quiet_secrets j l) (fun p => (coverW p.1 p.2.1, coverE p.1 p.2.2))
    (by rw [← secrets_override j l, ← lawD_map]; congr 1; simp only [map_bind, map_pure]) K
  refine Alike.trans ?_ h
  rw [lift_bind', bind_assoc]
  refine Alike.bind (.refl _) fun g => ?_
  rw [lift_bind', bind_assoc]
  refine Alike.bind (.refl _) fun r => ?_
  exact Alike.refl _
theorem back_toss (F : Front G) (x : FirstDraws G) (m : Field G → O) (mw : Part G → O) (me : Relation G → O) :
    Alike (F.back j x m mw me toss) (toss >>= fun c => F.back j x m mw me (pure c)) := by
  unfold Front.back
  refine Alike.pull quiet_toss _ fun _ => ?_
  refine Alike.pull quiet_toss _ fun cu => ?_
  refine Alike.pull quiet_toss _ fun ga => ?_
  refine Alike.pull quiet_toss _ fun r6 => ?_
  simp only [pure_bind]
  exact Alike.refl _
end Moulin.Engine.Hiding.Cover
