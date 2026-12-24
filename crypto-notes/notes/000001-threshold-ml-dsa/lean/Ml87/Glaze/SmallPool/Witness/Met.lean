import Ml87.Glaze.SmallPool.Statement.Met
import Ml87.Glaze.Joined.Witness.KeyTests
import Ml87.Glaze.Joined.Witness.SignsKeyed
import Ml87.Glaze.Joined.Proof.Fixed.Main
import Ml87.Glaze.Joined.Proof.Whole.Main
import Ml87.Glaze.SmallPool.Proof.Room
import Ml87.Glaze.SmallPool.Proof.Signs
import Ml87.Glaze.SmallPool.Proof.Wire.HonestMain
-- At the constants of ML-DSA-87.
/-! # Signing under a named key, and the premises together -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Finset hiding image
open Real

theorem signsKeyed : SignsKeyed := by
  intro Γ a r oneKey d Qa Qs kept J last R pos lines spec sound long fits B hl runs row Both
  have few := (Run.lines_signers _ (lines.2 J.B.row)).2.1.trans fits.1.ge
  have blocks : J.B.blocks < 2 ^ 16 := by
    have a : J.B.blocks * 2 ≤ J.B.size := Nat.mul_le_mul_left _ ((by decide +kernel : ∀ L ∈ Joined.lines, 2 ≤ L.K) _ (lines.2 _))
    have b := fits.2.1
    omega
  exact ⟨fun sv => underEach pos sound (direct lines spec sound long fits B hl fun _ => plays Γ a r _ _ _ lines runs few row blocks rfl (sv.rename row blocks rfl rfl)),
    fun Φ sv => underEach pos sound (direct lines spec sound long fits B hl fun _ => Wire.Squares.playable Γ Φ a r _ _ _ lines runs few row blocks rfl (sv.rename row blocks rfl rfl))⟩
theorem sizes_fit : ∀ L ∈ lines, L.T' ≤ L.N ∧ 0 < L.T' ∧ L.T - 1 ≤ L.N ∧ 0 < L.K ∧ L.K ≤ 1000 ∧ L.number < 256 := by decide +kernel
theorem together : Together := by
  intro L hL
  obtain ⟨-, ρ, row, at', l', ok', mem⟩ := tableFits.2.2 L hL
  let l : Listing ρ := ⟨[L.number], []⟩
  have ok : l.Checks := ⟨by simp [l], by simp [l], by simpa [l] using ok'.2.2.1 _ mem, .nil, fun _ m => nomatch m⟩
  obtain ⟨reciprocal, root, starts⟩ := Fixed.startsExist
  obtain ⟨R, sound⟩ := Check.keyTestsMet.1 ρ row l ok fun t => Heavy.sampler (lineAt ρ t) (2 ^ 19)
  obtain ⟨a, b, c, k, k', r⟩ := sizes_fit L hL
  have N : L.N = ρ.N := by rw [← at']; rfl
  have T : L.T = ρ.T := by rw [← at']; rfl
  refine ⟨ρ, row, l, ok, by simp [l], at', R, reciprocal, root, starts, ?_⟩
  intro Γ
  have on : Γ.OnLines := (listSound ρ row l ok _ _ _).1
  have line : Γ.line L.number = L := at'
  refine ⟨sound.rate, fun q qM => specified listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies row ok _ _ q qM sound.rate le_rfl le_rfl, ?_, ?_, ?_, ?_⟩
  · let Q (t : ℕ) := (Γ.line t).programs ((Γ.line t).series reciprocal root)
    refine ⟨⟨_, _, fun t => (Q t).fix, fun t => (Q t).direction, fun t => (Q t).draw, fun t => (Q t).radius, fun t => (Q t).base, fun t => (Q t).centre, fun t => (Q t).keep,
      fun t => (Q t).score, fun t => (Q t).units⟩, ⟨⟨by positivity, ?_, by positivity⟩, fun t _ => programsMeet _ (on.2 t) _ (seriesSharp _ (on.2 t) _ _ starts), testMeets⟩, rfl⟩
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  · obtain ⟨U, -, h⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T - 1) (by simp; omega)
    exact ⟨U, h⟩
  · exact fun C => ⟨{ K := Unit, Tag := Fin (2 ^ 256), W := Moulin.Engine.Piece, enc := .refl _, hash _ := 0, F _ _ := (0, 0) }, Fintype.card_fin _⟩
  · obtain ⟨S, hS, listed⟩ : ∃ S : Finset (Party ρ), #S = L.T' ∧ l.Lists S L.number := by
      obtain ⟨S, -, h⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := L.T') (by simp; omega)
      exact ⟨S, h, by simp [l], .inl rfl⟩
    obtain ⟨last, hl⟩ := card_pos.1 (hS ▸ b)
    let J : Job Γ := ⟨S, 0, ⟨1, L.number, 0, List.replicate 619072 0⟩, []⟩
    have K : J.B.K = L.K := congrArg (·.K) line
    have fits : J.Fits (2 ^ 72) (2 ^ 64) := ⟨hS.trans (congrArg (·.T') line).symm, by show 1 * J.B.K < _; omega, by show 1 * J.B.K ≤ _; omega, by show 1 ≤ _; omega, listed⟩
    have acc : (flags false false false false).Accepted (request J.B) := room.2.1 _ (on.2 _) J.B.quartets false (by show 0 < (1 * J.B.K + 3) / 4; omega) (by show 4 * ((1 * J.B.K + 3) / 4) ≤ 49152; omega)
    have sv [Cap] : Served (task (C := ∅) (flags false false false false).number J.S J.B) :=
      ((named_tasks Γ ∅ J.S J.B.bare r (by show 1 < _; norm_num) rfl fits.1).1 _ acc).1.rename r (by show 1 < _; norm_num) rfl rfl
    refine ⟨J, last, _, rfl, rfl, acc, fun oneKey d kept pos => ?_⟩
    have h := signsKeyed Γ (flags false false false false).number ρ.N oneKey d _ _ kept J last R pos on rfl sound List.length_replicate fits one_pos hl le_rfl r
    exact ⟨(h.1 sv).2, fun Φ => (h.2 Φ sv).2⟩

end Glaze.Game.Joined.OnEngine.Squares
