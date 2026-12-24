import LowerBounds.Rounds.Statement.BalanceGood
import LowerBounds.Rounds.Proof.BalanceCount
/-! # Good tables: the proofs -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Finset Real Common Fips204 LowerBounds.Oracle
attribute [local irreducible] challenges
set_option exponentiation.threshold 1100

/-- From 300 bytes on, a stream runs out with chance at most $2^{-531}$. -/
theorem ball_300_49 : misses 256 (255 - ·) 292 (256 - 49) 49 * 2 ^ 531 ≤ 256 ^ 292 := by
  rw [Count.misses_fast]; decide +kernel

theorem miss_le300 {b : Bound} {n : ℕ} (h1 : 300 ≤ b.ball) (h2 : b.ball ≤ n) : miss b n ≤ 1 / 2 ^ 531 := by
  have e := (Count.ballExact ml65 (Or.inr (Or.inl rfl)) b n [] (by omega) h2).1
  have r := Count.missRate_le (a := 256) (r := (255 - ·)) (by norm_num) (fun k => by omega) ball_300_49
    (show 292 ≤ b.ball - 8 by omega)
  have : ballOn ml65 b n [] none ≤ 1 / 2 ^ 531 := e ▸ r
  have := ENNReal.toReal_mono (by simp) this
  simpa [miss] using this

/-- From 256 bytes on, a stream runs out with chance at most $2^{-425}$. -/
theorem ball_256_49 : misses 256 (255 - ·) 248 (256 - 49) 49 * 2 ^ 425 ≤ 256 ^ 248 := by
  rw [Count.misses_fast]; decide +kernel

theorem miss_le256 {b : Bound} {n : ℕ} (h1 : 256 ≤ b.ball) (h2 : b.ball ≤ n) : miss b n ≤ 1 / 2 ^ 425 := by
  have e := (Count.ballExact ml65 (Or.inr (Or.inl rfl)) b n [] (by omega) h2).1
  have r := Count.missRate_le (a := 256) (r := (255 - ·)) (by norm_num) (fun k => by omega) ball_256_49
    (show 248 ≤ b.ball - 8 by omega)
  have : ballOn ml65 b n [] none ≤ 1 / 2 ^ 425 := e ▸ r
  have := ENNReal.toReal_mono (by simp) this
  simpa [miss] using this

/-- Balance is a matter of the challenges alone, which do not depend on the key. -/
theorem balanced_chal (X : Xof) (b : Bound) (c₀ : Chal) (pk : Bytes) (lo hi : ℝ) :
    (ballFmt X b c₀ pk).Balanced lo hi ↔ ∀ c, lo ≤ pr (fun y => chalOf X b c₀ y = c) ∧ pr (fun y => chalOf X b c₀ y = c) ≤ hi :=
  Iff.rfl

/-- A union over the hash values: if a stream runs out with chance at most `ε`, tables are good but for $2^{384} ε$ and the
failure of balance. -/
theorem good_of_miss (X : Xof) (b : Bound) (n : ℕ) (c₀ : Chal) (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ n) {ε : ℝ}
    (hε : miss b n ≤ ε) :
    1 - (1 / 2 ^ 1000 + 2 ^ 384 * ε) ≤ pr fun G : Str 48 → Fin n → Fin 256 => GoodTable X b c₀ G := by
  have hbal := balance_proof X b n c₀ [] (by omega) h2
  have nb := pr_not fun G : Str 48 → Fin n → Fin 256 =>
    (ballFmt (withStream X G) b c₀ []).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49)
  have run : pr (fun G : Str 48 → Fin n → Fin 256 => ∃ y ∈ (univ : Finset (Str 48)), sampleInBall ml65 (withStream X G) b y.1 = none) ≤
      2 ^ 384 * ε := by
    refine (pr_exists_le univ _).trans ?_
    have each (y : Str 48) : pr (fun G : Str 48 → Fin n → Fin 256 => sampleInBall ml65 (withStream X G) b y.1 = none) ≤
        ε := by
      simp_rw [sib_withStream]
      rw [pr_row (fun o => ballOf b o = none) y, pr_none]
      exact hε
    refine (sum_le_sum fun y _ => each y).trans ?_
    rw [sum_const, card_univ, card_str48, nsmul_eq_mul]
    norm_num
  have sub : ∀ G : Str 48 → Fin n → Fin 256, ¬ GoodTable X b c₀ G →
      ¬ (ballFmt (withStream X G) b c₀ []).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49) ∨
        ∃ y ∈ (univ : Finset (Str 48)), sampleInBall ml65 (withStream X G) b y.1 = none := by
    intro G h
    by_cases hb : (ballFmt (withStream X G) b c₀ []).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49)
    · right
      by_contra k
      refine h ⟨fun pk => (balanced_chal _ b c₀ pk _ _).2 ((balanced_chal _ b c₀ [] _ _).1 hb), fun y hy => k ?_⟩
      exact ⟨y, by simp only [Finset.mem_univ], hy⟩
    · exact Or.inl hb
  have := (pr_mono sub).trans (pr_or_le _ _)
  have := pr_not (GoodTable X b c₀ (n := n))
  linarith

theorem good_tables_proof : GoodTables := fun X b n c₀ h1 h2 =>
  le_trans (by norm_num) (good_of_miss X b n c₀ (by omega) h2 (miss_le300 h1 h2))

theorem good_at_cap_proof : GoodAtCap := fun X b n c₀ h1 h2 =>
  le_trans (by norm_num) (good_of_miss X b n c₀ (by omega) h2 (miss_le256 h1 h2))

theorem good_ties_proof : GoodTies := by
  intro X b n c₀ G hG pk
  have lands (R : Str (w1Len ml65) → Str 48) (o : Option (Str 48 × Bytes)) (w : Str (w1Len ml65)) :
      (stockFin ml65 (withStream X G) b pk).Lands R o w ↔ (ballFmt (withStream X G) b c₀ pk).Lands R o w :=
    ⟨(lands_ties_proof _ b c₀ pk R o w).1, fun h => (lands_ties_proof _ b c₀ pk R o w).2 h (hG.2 _)⟩
  refine ⟨fun rest H mu ct => ⟨(ball_ties_proof X b n G c₀ pk rest H mu ct).1,
    fun h => (ball_ties_proof X b n G c₀ pk rest H mu ct).2 h (hG.2 ct)⟩, fun R o => ⟨?_, lands R o⟩⟩
  exact ⟨fun ⟨w, h⟩ => ⟨w, (lands R o w).1 h⟩, fun ⟨w, h⟩ => ⟨w, (lands R o w).2 h⟩⟩

end LowerBounds.Rounds
