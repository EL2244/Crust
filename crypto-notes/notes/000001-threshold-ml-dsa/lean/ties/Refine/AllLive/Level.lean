import AllLive.Level
import Refine.AllLive.Heads
/-! # The number on the code, for each level of the advantages -/
noncomputable section
namespace AllLive.Tie
open Classical Function Aeneas Aeneas.Std Rust all_live
open Common hiding fixed
open AllLive (rows stock3of5 advCpa advKey advTarget)

/-- **The factor 21 of NumbersHeads holds at each level 2^-k from 1 down to 2^-128.** -/
def LevelHeads : Prop := ∀ φ C qc qs, let Y : Setup := ⟨φ, stock3of5, C, qc, qs⟩
  ∀ (K : Calls Y) (B : HeadedAsker Y) (S : Finset stock3of5.Party) (n q M k : ℕ), (∀ i, Law.Calls Sum.isLeft (B i) n) → n ≤ 2 ^ 96 →
    C.card < 3 → Disjoint S C → S.card = 3 → 1 ≤ qs → qs ≤ 2 ^ 64 → qc ≤ 2 ^ 68 → (∀ d, (B.on d).Counted q M) → qc ≤ M →
    q + 8 * M + 1740 * (M + 2) ≤ 2 ^ 96 → k ≤ 128 → (∀ j ∉ C, advCpa (toModel B.plain.alone) j ≤ 1 / 2 ^ k) →
    φ.kem.fails ≤ 1 / 2 ^ k → advKey S (toModel B.plain.alone) ≤ 1 / 2 ^ k → advTarget S (toModel B.plain.alone) ≤ 1 / 2 ^ k →
    above (playedHeads K B.on) ≤ 21 / 2 ^ k + 1 / 2 ^ 416

theorem levelHeads : LevelHeads := by
  intro φ C qc qs Y K B S n q M k hn n96 few apart hid h1 h2 hqc cnt hM hQ hk cpa fails key tgt
  have row : Y.r ∈ rows := by simp [Y, rows]
  have e : playedHeads K B.on = played K B.plain.on := funext fun g =>
    ((unheaded _ K row).1 B.on g).trans (congrArg (played K · g) (funext fun d => (Heads.plain_on B d).symm))
  have calls (i) : Law.Calls Sum.isLeft (B.plain i) n := by
    refine Hop.calls_add (m := 0) (calls_serve (fun x t => ?_) _ _ _ (hn i)) fun _ => trivial
    rcases x with z | y
    · exact ⟨le_rfl, fun _ => trivial⟩
    · refine Heads.silent (fun _ => ?_) _
      exact ⟨le_rfl, fun _ => trivial⟩
  obtain ⟨-, h, c⟩ := asked _ K B.plain n row calls
  obtain ⟨-, e', c'⟩ := carried Y K B.plain.alone row
  have hQ' : q + 3 * M + 5 * M + stock3of5.work * (M + 2) ≤ 2 ^ 96 := by
    rw [add_assoc q, ← add_mul]; exact hQ
  have w := AllLive.atLevel φ.kem C qc qs S (toModel B.plain.alone) (2 ^ 96) k ⟨few, apart, hid, ⟨h1, h2⟩, q + 3 * M + 5 * M, M,
    c' _ M (c _ M fun d => Heads.plain_on B d ▸ Heads.counted (cnt d)), hM, hQ'⟩ hqc le_rfl hk cpa fails key tgt
  have : (n : ℝ) / 2 ^ 512 ≤ 1 / 2 ^ 416 := by
    have : (n : ℝ) ≤ 2 ^ 96 := by exact_mod_cast n96
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n : ℝ) * 2 ^ 416 ≤ 2 ^ 96 * 2 ^ 416 := by gcongr
      _ = 1 * 2 ^ 512 := by rw [← pow_add, one_mul]
  rw [e]
  rw [e'] at h
  linarith
end AllLive.Tie
