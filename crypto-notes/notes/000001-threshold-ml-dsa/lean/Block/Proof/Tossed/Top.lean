import Block.Proof.Tossed.Plan
import Block.Proof.Tossed.Counts
import MoulinUnaided.Proof.EngineWire.Toss
import Common.Tools.Mean
/-! # From real tosses to the trusted coin, and the composed bounds -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Moulin MoulinUnaided.EngineWire
open MoulinTracked.Signer (Kit Loss lines18)
open scoped ENNReal
set_option exponentiation.threshold 600

theorem card_piece (i : Fintype Piece) : @Fintype.card Piece i = 2 ^ 512 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
theorem card_total (i : Fintype (ZMod pieces)) : @Fintype.card (ZMod pieces) i = 2 ^ 512 :=
  (Nat.card_eq_fintype_card.symm.trans (Nat.card_zmod _)).trans (by unfold pieces; rfl)
theorem guesses_eq [Kit] (C : Finset ℕ) (q M : ℕ) :
    Tosses.guesses (plan C) (q + M * ((plan C).N + 2)) = ENNReal.ofReal (guesses q M) := by
  have e (t : ℕ) : (2 * (t : ℝ≥0∞) ^ 2 / ((2 ^ 512 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal (2 * (t : ℝ) ^ 2 / 2 ^ 512) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [Tosses.guesses, card_piece, card_total, e, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), guesses]
  refine congrArg _ ?_
  generalize (2 : ℝ) ^ 512 = u
  show 2 * ((q + M * (128 + 2) : ℕ) : ℝ) ^ 2 / u + 2 * ((q + M * (128 + 2) : ℕ) : ℝ) ^ 2 / u + 2 * ((q + M * (128 + 2) : ℕ) : ℝ) ^ 2 / u = _
  push_cast; ring
theorem guesses_nonneg (q M : ℕ) : 0 ≤ guesses q M := by unfold guesses; positivity
theorem toTrusted_of (ideal : Ideal) : ToTrusted := fun Q C A q n M h => by
  refine ⟨?_, h.reduction⟩
  have a := (Tosses.claim (plan C) _ q M (.of_le (fun x => by cases x <;> exact id) (h.hashes (capped _ Q)))
    (.of_le (fun x => by cases x <;> exact id) (h.steps (capped _ Q)))).trans (add_le_add (ideal Q C A q n M h) le_rfl)
  rw [guesses_eq] at a
  exact (toReal_le_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top a).trans_eq
    (congrArg _ (ENNReal.toReal_ofReal (guesses_nonneg q M)))
theorem secure_of (t : ToTrusted) [Kit] {N : ℕ} {l : Loss} (h : Block.Secure N l) : Secure N l :=
  fun Q C A α q n M hb ha h1 a1 a2 p cap => by
  obtain ⟨e, c, s⟩ := t Q C A q n M p
  obtain ⟨x, y⟩ := h Q C _ α n M hb ha ⟨h1, a1, a2, c, s, cap⟩
  exact ⟨e.trans (add_le_add x le_rfl), e.trans (add_le_add y le_rfl)⟩
theorem lines_of (t : ToTrusted) (h : Block.Lines) (w : WideLines) : Lines :=
  ⟨⟨@secure_of t lines18 _ _ h.1, @secure_of t lines18 _ _ h.2⟩, @secure_of t wide18 _ _ w.1, @secure_of t wide18 _ _ w.2⟩
theorem inNumbers_of (t : ToTrusted) [Kit] {N E : ℕ} {k p : ℝ} (h : Block.InNumbers N k p E) : InNumbers N k p E :=
  fun Q C A q n M hr hb ha h1 pl cap => by
  obtain ⟨e, c, s⟩ := t Q C A q n M pl
  obtain ⟨x, y⟩ := h Q C _ n M hr hb ha ⟨h1, by norm_num, by norm_num, c, s, by omega⟩ cap
  exact ⟨e.trans (add_le_add x le_rfl), e.trans (add_le_add y le_rfl)⟩
theorem figure_of (t : ToTrusted) (h : Block.Figure) : Figure :=
  ⟨⟨@inNumbers_of t lines18 _ _ _ _ h.1.1, @inNumbers_of t lines18 _ _ _ _ h.1.2⟩, @inNumbers_of t wide18 _ _ _ _ h.2.1,
    @inNumbers_of t wide18 _ _ _ _ h.2.2⟩
theorem small : Small := fun q M => ⟨fun hq hM => by
  have a : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have b : (M : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hM
  have c : guesses q M ≤ 6 * (2 ^ 180 + 130 * 2 ^ 72) ^ 2 / 2 ^ 512 := by unfold guesses; gcongr
  exact c.trans (by norm_num), fun h => by
  have a : (q : ℝ) + 130 * M ≤ 130 * 2 ^ 180 := by exact_mod_cast (show q + 130 * M ≤ 130 * 2 ^ 180 by omega)
  have c : guesses q M ≤ 6 * (130 * 2 ^ 180) ^ 2 / 2 ^ 512 := by unfold guesses; gcongr
  exact c.trans (by norm_num)⟩
end Block.Tossed
