import Flurry.Model.Bridge
import ShortLived.Proof.Draw.Near
/-! # The model's rows meet the premises of the bound -/
namespace Flurry.Model.Bridge
open Common ShortLived.Draw
variable {W : Scene}
set_option maxRecDepth 100000
theorem rowOf_mem (d : ℕ) : ∃ e ∈ rows, rowOf d = e.2 := by
  refine ⟨rowEntry d, ?_, rfl⟩
  unfold rowEntry
  cases e : rows.find? fun r => decide (d ≤ r.1) with
  | some r => exact List.mem_of_find?_eq_some e
  | none => simp [rows]
/-- What each row needs, in whole numbers. -/
abbrev Fine (r : Row) : Prop := 11 ≤ r.bits ∧ r.bits ≤ 23 ∧ Good (used r.y1) 5 ∧ Good (used r.y2) 4 ∧
  norm2 (used r.y1) = norm2 r.y1 ∧ norm2 (used r.y2) = norm2 r.y2 ∧ 100 ≤ norm2 r.y1 ∧ 100 ≤ norm2 r.y2 ∧
  r.budget * 25 * (625 * 8192) + 100 * (8192 - 625) < 4096 * norm2 r.y1 * (8192 - 625) ∧
  r.budget * 25 * (36 * 8192) + 100 * (8192 - 180) < 4096 * norm2 r.y2 * (8192 - 180)
theorem fine (d : ℕ) : Fine (rowOf d) := by
  have all : ∀ e ∈ rows, Fine e.2 := by decide +kernel
  obtain ⟨e, he, h⟩ := rowOf_mem d
  exact h ▸ all e he
theorem sq_spread (ws : List ℕ) : spread ws ^ 2 = 4096 / 25 * norm2 ws := by
  rw [spread_eq, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
theorem spread_used {ws : List ℕ} (h : norm2 (used ws) = norm2 ws) : spread (used ws) = spread ws := by
  rw [spread_eq, spread_eq, h]
theorem wide_enough {ws : List ℕ} (h : 100 ≤ norm2 ws) : 128 ≤ spread ws := by
  have : (10 : ℝ) ≤ √(norm2 ws) := Real.le_sqrt_of_sq_le (by exact_mod_cast h)
  rw [spread_eq]; linarith
theorem p1 : spread pieceWeights.1 ^ 2 = 8192 := by rw [sq_spread, show norm2 pieceWeights.1 = 50 by decide]; norm_num
theorem p2 : spread pieceWeights.2 ^ 2 = 8192 / 5 := by rw [sq_spread, show norm2 pieceWeights.2 = 10 by decide]; norm_num
theorem near {l l' : List ℕ} (a : Good (used l) 5) (b : Good (used l') 4) (c : norm2 (used l) = norm2 l)
    (e : norm2 (used l') = norm2 l') (x : Pair) :
    drawLaw l l' x ≤ .ofReal (1 + 1 / 2 ^ 77) * gauss₂ (spread l * √(1 : ℕ)) (spread l' * √(1 : ℕ)) x := by
  rw [Nat.cast_one, Real.sqrt_one, mul_one, mul_one, ← spread_used c, ← spread_used e,
    show drawLaw l l' = pair (used l) (used l') from rfl]
  exact of_good a b x
theorem fits (ok : W.Ok) : W.G.Fit (1 / 2 ^ 77) where
  few := ⟨ok.2, ok.1.2.1, ok.1.2.2.1.trans_lt (by norm_num [q])⟩
  row d := by obtain ⟨a, b, -, -, -, -, c, e, -⟩ := fine d; exact ⟨a, b, wide_enough c, wide_enough e⟩
  small := ⟨by positivity, Nat.succ_pos _⟩
  piece x := by
    have := near (l := pieceWeights.1) (l' := pieceWeights.2) (by decide) (by decide) (by decide) (by decide) x
    rw [Nat.cast_one, Real.sqrt_one, mul_one, mul_one] at this
    rwa [show W.G.piece = drawLaw pieceWeights.1 pieceWeights.2 from rfl,
      show gauss₂ W.G.π1 W.G.π2 = gauss₂ (spread pieceWeights.1) (spread pieceWeights.2) from rfl]
  nonce d x := by
    obtain ⟨-, -, a, b, c, e, -⟩ := fine d
    rw [show (W.G.row d).nonce = drawLaw (rowOf d).y1 (rowOf d).y2 from rfl, show (W.G.row d).wide 1 =
      gauss₂ (spread (rowOf d).y1 * √(1 : ℕ)) (spread (rowOf d).y2 * √(1 : ℕ)) from rfl]
    exact near a b c e x
  spread := by
    have s : 2 ≤ spread pieceWeights.1 := spread_ge (by decide)
    show 64 ≤ spread pieceWeights.1
    nlinarith [p1]
theorem left (d : ℕ) : ((rowOf d).budget : ℝ) / (spread (rowOf d).y1 ^ 2 - 4) < 1 / 25 ^ 2 - 1 / spread pieceWeights.1 ^ 2 ∧
    ((rowOf d).budget : ℝ) / (spread (rowOf d).y2 ^ 2 - 4) < 1 / 6 ^ 2 - 1 / spread pieceWeights.2 ^ 2 := by
  obtain ⟨-, -, -, -, -, -, c, e, u, v⟩ := fine d
  have c' : (100 : ℝ) ≤ norm2 (rowOf d).y1 := by exact_mod_cast c
  have e' : (100 : ℝ) ≤ norm2 (rowOf d).y2 := by exact_mod_cast e
  have u' : ((rowOf d).budget : ℝ) * 25 * (625 * 8192) + 100 * 7567 < 4096 * norm2 (rowOf d).y1 * 7567 := by exact_mod_cast u
  have v' : ((rowOf d).budget : ℝ) * 25 * (36 * 8192) + 100 * 8012 < 4096 * norm2 (rowOf d).y2 * 8012 := by exact_mod_cast v
  rw [p1, p2, sq_spread, sq_spread, div_lt_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  exact ⟨by linarith, by linarith⟩
theorem keeps : W.G.Keeps 25 6 := by
  have s1 : 2 ≤ spread pieceWeights.1 := spread_ge (by decide)
  have s2 : 2 ≤ spread pieceWeights.2 := spread_ge (by decide)
  have w (d : ℕ) : 2 < spread (rowOf d).y1 ∧ 2 < spread (rowOf d).y2 := by
    obtain ⟨-, -, -, -, -, -, c, e, -⟩ := fine d
    exact ⟨by linarith [wide_enough c], by linarith [wide_enough e]⟩
  have a : (2 : ℝ) ≤ 25 := by norm_num
  have b : (2 : ℝ) ≤ 6 := by norm_num
  have c : 4 ≤ spread pieceWeights.1 ^ 2 - 25 ^ 2 := by rw [p1]; norm_num
  have e : 4 ≤ spread pieceWeights.2 ^ 2 - 6 ^ 2 := by rw [p2]; norm_num
  exact ⟨⟨w, a, b, two_pos.trans_le s1, two_pos.trans_le s2, c, e⟩, left⟩
theorem wides : W.G.Wide := fun d => by
  have all : ∀ e ∈ rows, 25 * 9695 ^ 2 ≤ 4096 * norm2 e.2.y1 ∧ 5226 ^ 2 ≤ 4096 * norm2 e.2.y2 := by decide +kernel
  obtain ⟨e, he, h⟩ := rowOf_mem d
  obtain ⟨a, b⟩ := h ▸ all e he
  have a' : (25 * 9695 ^ 2 : ℝ) ≤ 4096 * norm2 (rowOf d).y1 := by exact_mod_cast a
  have b' : (5226 ^ 2 : ℝ) ≤ 4096 * norm2 (rowOf d).y2 := by exact_mod_cast b
  have pos (ws : List ℕ) : 0 ≤ spread ws := by rw [spread_eq]; positivity
  exact ⟨abs_le_of_sq_le_sq' (by rw [sq_spread]; linarith) (pos _) |>.2, abs_le_of_sq_le_sq' (by rw [sq_spread]; linarith) (pos _) |>.2⟩
theorem met (ok : W.Ok) : Met W := ⟨fits ok, keeps, wides⟩
end Flurry.Model.Bridge
