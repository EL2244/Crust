import MoulinTables.Proof.Engine.Digest.Three.Counts
import MoulinTables.Proof.Engine.Specified.Whole
import MoulinCores.Proof.Join.Figures

/-! # Frazil on digests in three rounds: the steps joined -/
noncomputable section
namespace MoulinTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Run.Frame
open Opened (Build Tally ToLate Tallied)
open MoulinCores (bits)

theorem joinedOnDigests_of (late : ToLate) (calls : SpecifiedCalls) (keys : LayersToKeys) (views : DigestsToViews) (wire : Wire.JoinedNumbers) : JoinedOnDigests := by
  intro p F C C' X V L G N d δ P z b c q r ε a J ok fit dev near cap hP
  have t := digestTallies N hP
  have a₁ := late _ V ok.setup X.profile matching z b (J.premises ok) ok.pages _ _ _ _ _ c.d c.e t.1 t.2.1 fun o =>
    (t.2.2 o).of_le (by rintro (((_ | _) | _) | _) a <;> exact a)
  have a₀ := views p F C C' X V L G N P c q r J.profile.sizes.1 hP
  have a₂ := keys p F C C' X V L N _ δ (fun w => G.undigested (P w)) _ _ near a₀.2
  have a₃ := @Carry.late_eq p F C C' (drawsBy (drawn 17 d)) N V X fun w => L.unpadded (G.undigested (P w))
  have a₄ := @over_draws (drawsBy (drawn 17 d)) p F C C' X N (fun w => carried X (L.unpadded (G.undigested (P w)))) z.k ε J
  have k (w) : (translate X (carried X (L.unpadded (G.undigested (P w))))).Calls c.h (c.h' + r) (F.relayed c + r) := by
    have := calls p F C C' X V _ _ _ (a₂.2 w)
    rwa [show F.relayed _ = F.relayed c + r from Nat.add_right_comm ..] at this
  have a₅ := wire p F.R d C C'.1 N (fun w => translate X (carried X (L.unpadded (G.undigested (P w))))) c.h (c.h' + r) (F.relayed c + r) ε a J.profile J.rings fit dev
    J.sets.2 C'.2 cap k
  rw [play_with] at a₃
  rw [game_with] at a₄
  refine ⟨a₅.1, ?_⟩
  have a₆ := a₀.1.trans (add_le_add (a₂.1.trans (add_le_add (a₃.le.trans (a₄.trans a₅.2)) le_rfl)) le_rfl)
  have sum (x a b u v w y : ℝ) : x + a + b + u + v + w + y = u + (v + w + y) + b + a + x := by ring
  exact a₁.trans ((add_le_add (add_le_add (add_le_add (add_le_add a₆ le_rfl) le_rfl) le_rfl) le_rfl).trans_eq (sum ..))
theorem deployedOnDigests_of (h : JoinedOnDigests) : DeployedOnDigests := fun p F D z ε d N ok fit dev cap C C' sub V L G δ P b c q r a vok near hP =>
  (h p F C C' _ V L G N d δ P z b c q r ε a ((deploys p F D z.k ε ok).1 C C' sub) vok fit dev near cap hP).2
set_option exponentiation.threshold 600 in
theorem digestNumbers : DigestNumbers := fun p F r m hD hr hm => by
  have a : (r : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hr
  have b : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  rw [Digests.cost, hD, MoulinCores.Join.bits_ofNat 223]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul]
  calc _ ≤ ((2 : ℝ) ^ 128 + 2 ^ 16 * 2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
    _ < _ := by norm_num

end MoulinTables.Run
