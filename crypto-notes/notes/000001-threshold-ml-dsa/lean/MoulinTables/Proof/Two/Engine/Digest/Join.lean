import MoulinTables.Proof.Two.Engine.Digest.Real
import MoulinTables.Proof.Engine.Layer.World
import MoulinTables.Proof.Two.Engine.Specified.Whole

/-! # Frazil on digests, in two rounds: the steps joined -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Hashing
open Opened (Build Tally ToLate Tallied)
open MoulinCores (bits)

theorem digestsToViews_of (h : Digest.Hashed) (ok : SchemeOk) (ideal : IdealIs) (weighed : Weighed) (counted : Hashing.Counted) : DigestsToViews := by
  intro p F C C' X V L G N P c q r hN hP
  refine ⟨?_, fun w => counted p F C C' V L G _ (P w) c q r (hP w)⟩
  have w := weighed p F C C' V L G N P c q r hN hP
  have := Digest.Top.hosted h (scheme G) (ok p F C C' V L G) (Layer.world V X.profile matching) _ _ w.1 w.2
  rw [← realIs, ideal] at this
  simp only [Layer.late_eq]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) this).trans_eq ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]; rfl
theorem joinedOnDigests_of (late : ToLate) (calls : SpecifiedCalls) (views : DigestsToViews) (keys : LayersToKeys) (tallies : Hashing.Tallies)
    (wire : Wire.JoinedNumbers) : JoinedOnDigests := by
  intro p F C C' X V L G N d δ P z b c q r ε a J ok fit dev near cap hP
  have t := tallies p F C C' V L G N P c q r hP
  have a₁ := late _ V ok.setup X.profile matching z b (J.premises ok) ok.pages _ _ _ _ _ c.d c.e t.1 t.2.1 fun o =>
    Prog.Calls.of_le (fun x h => by rcases x with ((y | _) | _) | _ <;> exact h) (t.2.2 o)
  have a₀ := views p F C C' X V L G N P c q r J.profile.sizes.1 hP
  have a₂ := keys p F C C' X V L N _ δ (fun w => G.undigested (P w)) { c with h' := c.h' + r, moves := c.moves + r } (q + r) near a₀.2
  have a₃ := @Carry.late_eq p F C C' (drawsBy (drawn p.row.n d)) N V X fun w => L.unpadded (G.undigested (P w))
  have a₄ := @overDraws (drawsBy (drawn p.row.n d)) p F C C' X N (fun w => carried X (L.unpadded (G.undigested (P w)))) z.k ε J
  have e : F.relayed { c with h' := c.h' + r, moves := c.moves + r, steps := c.steps + p.N ^ 2 } = F.relayed c + r := by simp only [Frame.relayed]; ring
  have k (w) : (translate X (carried X (L.unpadded (G.undigested (P w))))).Calls c.h (c.h' + r) (F.relayed c + r) := by
    have := calls p F C C' X V _ (L.unpadded (G.undigested (P w))) { c with h' := c.h' + r, moves := c.moves + r, steps := c.steps + p.N ^ 2 } (a₂.2 w)
    rwa [e] at this
  have a₅ := wire p F.R d C C'.1 N (fun w => translate X (carried X (L.unpadded (G.undigested (P w))))) c.h (c.h' + r) (F.relayed c + r) ε a J.profile J.rings
    fit dev J.sets.2 C'.2 cap k
  rw [play_with] at a₃
  rw [game_with] at a₄
  refine ⟨a₅.1, ?_⟩
  have a₆ := a₀.1.trans (add_le_add (a₂.1.trans (add_le_add (a₃.le.trans (a₄.trans a₅.2)) le_rfl)) le_rfl)
  have sum {x y t₁ t₂ t₃ t₄ u v w : ℝ} (a : x ≤ y + t₁ + t₂ + t₃ + t₄) (b : y ≤ w + v + u) : x ≤ t₁ + (t₂ + t₃ + t₄) + u + v + w := by linarith
  exact sum a₁ a₆
theorem deployedOnDigests_of (h : JoinedOnDigests) : DeployedOnDigests := fun p F D z ε d N ok fit dev cap C C' sub V L G δ P b c q r a vok near hP =>
  (h p F C C' _ V L G N d δ P z b c q r ε a ((deploys p F D z.k ε ok).1 C C' sub) vok fit dev near cap hP).2
set_option exponentiation.threshold 600 in
theorem digestNumbers : DigestNumbers := fun p F r m hD hr hm => by
  have a : ((r + 2 ^ 16 * m : ℕ) : ℝ) ≤ 2 ^ 128 + 2 ^ 144 := by
    have : r + 2 ^ 16 * m ≤ 2 ^ 128 + 2 ^ 144 := by omega
    exact_mod_cast this
  rw [Digests.cost, hD, MoulinCores.Join.bits_ofNat 223]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ ((2 : ℝ) ^ 128 + 2 ^ 144) ^ 2 / 2 ^ 512 := by gcongr
    _ < _ := by norm_num

end MoulinTables.Two.Run
