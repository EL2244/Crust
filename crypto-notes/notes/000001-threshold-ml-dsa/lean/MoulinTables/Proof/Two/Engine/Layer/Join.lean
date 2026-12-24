import MoulinTables.Proof.Two.Engine.Layer.Tallies
import MoulinTables.Proof.Two.Engine.Specified.Whole

/-! # Frazil on keys after a pass, in two rounds: the steps joined -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
open Opened (Build Tally ToLate Tallied)

theorem joinedOnLayers_of (late : ToLate) (calls : SpecifiedCalls) (keys : LayersToKeys) (tallies : Tallies) (wire : Wire.JoinedNumbers) : JoinedOnLayers := by
  intro p F C C' X V L N d δ P z b c q ε a J ok fit dev near cap hP
  have t := tallies p F C C' V L N P c q hP
  have a₁ := late _ V ok.setup X.profile matching z b (J.premises ok) ok.pages _ _ _ _ _ c.d c.e t.1 t.2.1 fun o =>
    (t.2.2 o).of_le (by rintro (((_ | _) | _) | _) h <;> exact h)
  have a₂ := keys p F C C' X V L N _ δ P c q near hP
  have a₃ := @Carry.late_eq p F C C' (drawsBy (drawn p.row.n d)) N V X fun w => L.unpadded (P w)
  have a₄ := @overDraws (drawsBy (drawn p.row.n d)) p F C C' X N (fun w => carried X (L.unpadded (P w))) z.k ε J
  have a₅ := wire p F.R d C C'.1 N (fun w => translate X (carried X (L.unpadded (P w)))) c.h c.h' _ ε a J.profile J.rings fit dev J.sets.2 C'.2 cap
    fun w => calls p F C C' X V _ _ { c with steps := c.steps + p.N ^ 2 } (a₂.2 w)
  rw [play_with] at a₃
  rw [game_with] at a₄
  refine ⟨a₅.1, ?_⟩
  have a₆ := a₂.1.trans (add_le_add (a₃.le.trans (a₄.trans a₅.2)) le_rfl)
  simp only [Build.error]
  exact a₁.trans ((add_le_add (add_le_add (add_le_add (add_le_add a₆ le_rfl) le_rfl) le_rfl) le_rfl).trans_eq (by simp only [Frame.relayed]; ring))
theorem deployedOnLayers_of (h : JoinedOnLayers) : DeployedOnLayers := fun p F D z ε d N ok fit dev cap C C' sub V L δ P b c q a vok near hP =>
  (h p F C C' _ V L N d δ P z b c q ε a ((deploys p F D z.k ε ok).1 C C' sub) vok fit dev near cap hP).2

end MoulinTables.Two.Run
