import Stateless.Steps.Statement
import Stateless.Witness.Play
import Stateless.Proof.CanComplete
import Mathlib.FieldTheory.Finite.GaloisField
/-! # The premises can be met, the game can be won, and the figures hold

A `Setup` exists at the design's sizes (`setup_exists`), and there the loss has the closed form of its comment (`loss_at_256`). At `2^100` calls and
`2^64` requests it lies above the terms that Theorem 1 of proofs/stateless-four.md prints (`loss_above_text`), and `Witness.Mute` has a point where it lies
below them. Under a constant hash a forger that asks nothing wins (`steps_won`). The reach of
a message is tight (`reach_tight`). The counts of rounds and requests are those of the comments (`rounds_le`, `requests`). -/
noncomputable section
namespace Stateless.Steps.Witness
open Classical Common Stateless.Witness
open Nunatak.Engine (Field₂)
open Stateless.Sessions (Pieces Signs)

/-- The field with `2^256` elements. -/
abbrev GF := GaloisField 2 256
instance : Fintype GF := Fintype.ofFinite _
theorem cardGF : Fintype.card GF = 2 ^ 256 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)
/-- **A setup at the design's sizes exists.** -/
theorem setup_exists : ∃ P : Setup, Fintype.card P.F.E = 2 ^ 256 ∧ P.blocks = 1536 := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ 16 + 1) ↪ GF) :=
    Function.Embedding.nonempty_of_card_le (by rw [cardGF, Fintype.card_fin]; norm_num)
  have hT : Fintype.card Tops = 2 ^ (4 * 1536 * 64) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      pow_mul, pow_mul]
  have hB : Fintype.card (Fin 1536 → GF) = 2 ^ (256 * 1536) := by rw [Fintype.card_fun, cardGF, Fintype.card_fin, pow_mul]
  obtain ⟨w⟩ : Nonempty (Tops ↪ (Fin 1536 → GF)) := Function.Embedding.nonempty_of_card_le (by rw [hT, hB])
  exact ⟨⟨{ E := GF, nd := fun i => e i.castSucc, nd_inj := fun a b h => Fin.castSucc_injective _ (e.injective h),
            spare := ⟨e (Fin.last _), fun i h => (Fin.castSucc_lt_last i).ne' (e.injective h)⟩ }, 1536, w, w.injective⟩,
    cardGF, rfl⟩

/-- **The loss at the design's sizes.** -/
theorem loss_at_256 (P : Setup) (hE : Fintype.card P.F.E = 2 ^ 256) (hb : P.blocks = 1536) (c n : ℕ) :
    loss P c n ≤ (70 * ((c : ℝ) + 128 * n) + 1540 * n) / 2 ^ 256 + 8 * ((c : ℝ) + 128 * n) ^ 2 / 2 ^ 512 := by
  unfold loss
  simp only [hE, hb]
  have hn : (0 : ℝ) ≤ n := by positivity
  have h1 : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) + 64 / (((2 ^ 256 : ℕ) : ℝ) - 2 ^ 16) + 2 / 2 ^ 256 ≤ 70 / 2 ^ 256 := by norm_num
  have h2 : (((1536 : ℕ) : ℝ) + 1) / ((2 ^ 256 : ℕ) : ℝ) + 1 / 2 ^ 256 ≤ 1540 / 2 ^ 256 := by norm_num
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c + 128 * n)
  have := mul_le_mul_of_nonneg_left h2 hn
  have e : (70 * ((c : ℝ) + 128 * n) + 1540 * n) / 2 ^ 256 = ((c : ℝ) + 128 * n) * (70 / 2 ^ 256) + n * (1540 / 2 ^ 256) := by ring
  linarith
set_option exponentiation.threshold 600 in
/-- **The loss is above the design's printed terms**, `(2^12 n + 66 Q)/2^256 + Q²/2^512`, at `2^100` calls and `2^64` requests. -/
theorem loss_above_text (P : Setup) (hE : Fintype.card P.F.E = 2 ^ 256) (hb : P.blocks = 1536) :
    ((2 : ℝ) ^ 64 * 2 ^ 12 + 66 * (2 ^ 100 + 128 * 2 ^ 64)) / 2 ^ 256 + (2 ^ 100 + 128 * 2 ^ 64) ^ 2 / 2 ^ 512 <
      loss P (2 ^ 100) (2 ^ 64) := by
  unfold loss
  simp only [hE, hb]
  norm_num

/-- A forger that asks nothing and outputs `sig0` on the empty message. -/
def silent (P : Setup) (held : Held P) : Forger P := ⟨Unit, fun _ => pure (named0, held, ()), fun _ _ => pure ([], sig0)⟩
/-- **The real game can be won**, at the cap 0. -/
theorem steps_won (P : Setup) (held : Held P) (E : Rho → Mat) (J : Party) :
    (World.plain H0 E).Pr (game H0 E J 0 (silent P held)) = 1 :=
  pr_of_leaves_true _ _ _ fun rho s ⟨n, hd, x⟩ own κ =>
    eq_true ⟨valid0 _, Or.inl (by simp [Notes.Approved]), by simp [Sessions.settledCount]⟩

/-- **The reach is tight.** For every hash, matrix, short key and `μ` there are pieces under which attempt 15 of nonce 0 and attempt 0
of nonce 3 are within reach, and attempt 16 of nonce 0 and attempt 0 of nonce 4 are not. -/
theorem reach_tight (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) : ∃ F : Pieces,
    InReach H A s F mu (0, 15) ∧ InReach H A s F mu (3, 0) ∧ ¬ InReach H A s F mu (0, 16) ∧ ¬ InReach H A s F mu (4, 0) := by
  obtain ⟨F, hF⟩ := Sessions.canComplete H A s mu h1 h2
  have first (ν : Sessions.Index) : Sessions.NoneBefore H A s F mu (ν, 0) := fun a ha => absurd ha (Fin.not_lt_zero a)
  have least : ∀ ν < (0 : Sessions.Index), ∀ a, ¬ Signs H A s F mu (ν, a) := fun ν hν => absurd hν (Fin.not_lt_zero ν)
  refine ⟨F, ⟨⟨0, first _, by decide⟩, 0, least, by decide⟩, ⟨⟨0, first _, by decide⟩, 0, least, by decide⟩, ?_, ?_⟩
  · rintro ⟨⟨lo, hlo, hlt⟩, -⟩
    have h0 : (0 : Sessions.Index) < lo := by
      have : ((16 : Sessions.Index) : ℕ) = 16 := rfl
      exact Fin.lt_def.2 (by change ((16 : Sessions.Index) : ℕ) < _ at hlt; change 0 < (lo : ℕ); omega)
    exact hlo 0 h0 hF.2.1
  · rintro ⟨-, ν₀, hν, hlt⟩
    have h0 : (0 : Sessions.Index) < ν₀ := by
      have : ((4 : Sessions.Index) : ℕ) = 4 := rfl
      exact Fin.lt_def.2 (by change ((4 : Sessions.Index) : ℕ) < _ at hlt; change 0 < (ν₀ : ℕ); omega)
    exact hν 0 h0 0 hF

/-- A request runs at most 13 rounds, for the replies 0 to 12. -/
theorem rounds_le (s : Sess) (y : Place) : s.last y ≤ 12 := by
  obtain ⟨k, p, S⟩ := s
  have hE : (circuitOf k p).E ≤ if k = .nonces then 6 else 5 := by cases k <;> cases p <;> decide
  simp only [Sess.last, Sess.C]
  split_ifs at hE ⊢ <;> omega
/-- **Requests in one honest session on plan 1**: 22 for nonces and 27 for attempts. So `UniqueAll65` pays over `2^27` MLWE terms for the
shortest signing, and `2^64` stock signatures cover under `2^39` messages. -/
theorem requests (s : Sess) (hp : s.plan = true) : ∑ y, (s.last y + 1) = (if s.kind = .nonces then 22 else 27) ∧
    2 ^ 27 < 4 * 2 ^ 20 * (22 + 27) ∧ 2 ^ 64 / (2 ^ 20 * (22 + 27)) < 2 ^ 39 := by
  obtain ⟨k, p, S⟩ := s
  cases hp
  have hE : (circuitOf k true).E = 3 := by cases k <;> decide
  refine ⟨?_, by norm_num, by norm_num⟩
  cases k <;> simp [Fin.sum_univ_three, Sess.last, Sess.C, hE]
end Stateless.Steps.Witness
