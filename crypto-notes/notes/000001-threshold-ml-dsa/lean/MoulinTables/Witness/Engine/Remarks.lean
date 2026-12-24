import MoulinTables.Statement.Engine.Deployed

/-! # The arithmetic behind the remarks on sizes

These theorems check numbers alone, but for `third_ring` and `first_ring`. That the numbers count guesses, steps and pages of the written programs is by reading. -/
noncomputable section
namespace MoulinTables.Run.Remarks
open Common Finset Function Classical SeedEngine SeedEngine.Setting
set_option exponentiation.threshold 600

/-- The counted calls of the hash by the key-only forger, in three rounds and in two, for `m` calls of the game on messages and `2^128` calls of the hash. -/
def calls (two : Bool) (m : ℕ) : ℕ := if two then 2 ^ 128 + 1088 * m + 544 * (49 * m) else 2 ^ 128 + 544 * m + 544 * (33 * m)
/-- The calls of the game on messages at the caps of `TopNumbers`. -/
def top (two : Bool) : ℕ := 2 ^ 127 + (if two then 128 * (4 * 2 ^ 100 + 2 * 2 ^ 128) else 512 * (6 * 2 ^ 100 + 3 * 2 ^ 128)) + 2 ^ 127
/-- The chance of `h / 3` guesses among `2^226` values, to first order. -/
def guess (h : ℕ) : ℝ := h / 3 / 2 ^ 226

set_option maxRecDepth 100000 in
/-- The vectors of 256 entries in `{-1, 0, 1}` with at most 49 signs number under `2^226`. -/
theorem challenges : ∑ k ∈ range 50, Nat.choose 256 k * 2 ^ k < 2 ^ 226 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
/-- **Guesses of the challenge,** at three calls each. At `2^128` calls and a key that passes with chance 0.66 they give over `2^-101`. At the counted calls of the forger they give over
`2^-76` in three rounds and `2^-78` in two at the caps of `TopNumbers`, and over `2^-91` at those of `EngineNumbers`. -/
theorem guesses : 1 / 2 ^ 101 < 0.66 * guess (2 ^ 128) ∧ 1 / 2 ^ 76 < guess (calls false (top false)) ∧ 1 / 2 ^ 78 < guess (calls true (top true)) ∧
    1 / 2 ^ 91 < guess (calls false (7 * 2 ^ 120)) ∧ 1 / 2 ^ 91 < guess (calls true (5 * 2 ^ 120)) := by
  simp only [guess, calls, top]; norm_num
/-- **Calls and steps of the forger** at the caps of `TopNumbers`. The counted calls lie between `2^152` and `2^153`, or `2^150` and `2^151`, and under `2^143` without the
calls that make or hold items. A look at a name reads 480 values, or 992 in two rounds, for each index and each of the 1,081,574 known seeds at 17 of 25. At `2^128` looks this is just under `2^166`
values at batches of 512, and just under `2^165` in two rounds at batches of 128. As many streams of `2^32` pages hold over `2^167` words of eight bytes. -/
theorem forger_sizes : (2 ^ 152 < calls false (top false) ∧ calls false (top false) < 2 ^ 153) ∧ (2 ^ 150 < calls true (top true) ∧ calls true (top true) < 2 ^ 151) ∧
    (∀ two, calls two (2 ^ 128) < 2 ^ 143) ∧ Nat.choose 25 8 = 1081574 + 1 ∧
    (let s := 2 ^ 128 * (512 * 1081574 * (256 + 22 + 200 + 2)); 96 * 2 ^ 166 < 100 * s ∧ s < 2 ^ 166) ∧
    (let s := 2 ^ 128 * (128 * 1081574 * (2 * (256 + 128 + 1) + 22 + 200)); 99 * 2 ^ 165 < 100 * s ∧ s < 2 ^ 165) ∧ 2 ^ 167 < 2 ^ 128 * 2 ^ 32 * (1088 / 8) := by
  refine ⟨?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_⟩ <;> norm_num [calls, top]
/-- **Pages that a solver of the set-up reads,** at `2^99` steps that each read the 735,471 seeds of a holder, with `2^20` or `2^32` pages under a seed. A search with this work for keys of
256 bits gives over `2^-49` or `2^-37` on `2^69` terms. On the 1,250 terms of one set-up among 25 it gives `2^-108` to `2^-107`, or `2^-96` to `2^-95`, and at work
`2^128` it gives `2^-118` to `2^-117`. -/
theorem solver_pages : let w (b : ℕ) : ℕ := 2 ^ 99 * 735471 * b; let s (terms work : ℕ) : ℝ := terms * work / 2 ^ 256
    Nat.choose 24 8 = 735471 ∧ 2 ^ 138 < w (2 ^ 20) ∧ 2 ^ 150 < w (2 ^ 32) ∧ 1 / 2 ^ 49 < s (2 ^ 69) (w (2 ^ 20)) ∧ 1 / 2 ^ 37 < s (2 ^ 69) (w (2 ^ 32)) ∧
    s 1250 (w (2 ^ 20)) ∈ Set.Ioo (1 / 2 ^ 108) (1 / 2 ^ 107) ∧ s 1250 (w (2 ^ 32)) ∈ Set.Ioo (1 / 2 ^ 96) (1 / 2 ^ 95) ∧
    s 1250 (2 ^ 128) ∈ Set.Ioo (1 / 2 ^ 118) (1 / 2 ^ 117) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

variable {p : Profile} (F : Frame p)
/-- The engine's error with no term for the second ring of words. -/
def twoRings (k h m : ℕ) : ℝ := let calls : ℕ := h + (2 + (p.N + 1) * parts 0) * m
  3 * ((p.N + 3) * calls + m : ℕ) ^ 2 / Fintype.card F.Dg + m * (1 / Fintype.card F.Mac + 1 / k) +
    calls * (14 * (1 / Fintype.card F.R.K + 1 / residues F.words.check.Λ))
/-- **The price of the third ring.** With 25 holders and the sizes of `EngineNumbers`, it raises the engine's error by a factor between 1.49 and 1.5 at the caps there, which is 0.58 bit. At
`2^128` for each count the error passes `2^-121`, where two rings give under `0.68 · 2^-121`. -/
theorem third_ring (hN : p.N = 25) (hD : Fintype.card F.Dg = 2 ^ 512) (hM : Fintype.card F.Mac = 2 ^ 256) (hK : Fintype.card F.R.K = 2 ^ 256)
    (hL : residues F.words.check.Λ = 2 ^ 256) (hS : residues F.small.check.Λ = 2 ^ 256) :
    F.error (2 ^ 256) (2 ^ 128) (2 ^ 120) ∈ Set.Ioo (1.49 * twoRings F (2 ^ 256) (2 ^ 128) (2 ^ 120)) (1.5 * twoRings F (2 ^ 256) (2 ^ 128) (2 ^ 120)) ∧
    1 / 2 ^ 121 < F.error (2 ^ 256) (2 ^ 128) (2 ^ 128) ∧ twoRings F (2 ^ 256) (2 ^ 128) (2 ^ 128) < 0.68 / 2 ^ 121 := by
  have p0 : parts 0 = 0 := by decide
  simp only [Frame.error, twoRings, hN, hD, hM, hK, hL, hS, p0]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
/-- **The second ring narrows nothing.** A layout that takes the first ring, reads its coins from the tuple and has no level in the second ring meets the three premises on coins and rings. -/
theorem first_ring (C : Finset p.Party) (C' : Sets p.Party p.f) (o : F.Order) (L : F.Layout C C') (s : L.small = false) (c : L.coins = fun _ => Prod.fst)
    (b : L.blocks (.more true) = []) : (o.program L).Fair ∧ (∀ x : F.Spot, (o.program L).Checks x.sort) ∧ ¬ (o.program L).Folds (.more !L.small) := by
  refine ⟨Program.fair_first c rfl, fun x => ?_, by rw [s]; exact fun h => h b⟩
  have ring (n) : (o.program L).Checks (Frame.Sort'.ring n) := ⟨.more false, by simp [Frame.Order.program, s]⟩
  have bit : (o.program L).Checks Frame.Sort'.bit := ⟨.two, rfl⟩
  cases x <;> first | exact ring _ | exact bit
/-- **A search for keys of the set-up in the range of `DigestsInWork`.** At work `W` it gives `W 2^-187` on the `2^69` terms of one kind, which is 45 bits over the term `W 2^-232` and reaches 1 at `2^187`.
On the 1,250 terms of both kinds in one set-up among 25 it gives at most `W 2^-245`. Below the pages of `solver_pages` the work of a solver is more than the adversary's calls. -/
theorem search_range (W : ℕ) : let s (terms work : ℕ) : ℝ := terms * work / 2 ^ 256
    s (2 ^ 69) W = W / 2 ^ 187 ∧ s (2 ^ 69) W = 2 ^ 45 * (W / 2 ^ 232) ∧ s (2 ^ 69) (2 ^ 187) = 1 ∧ s 1250 W ≤ W / 2 ^ 245 := by
  have w : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> norm_num <;> linarith

end MoulinTables.Run.Remarks
