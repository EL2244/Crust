import Rime.Mldsa87.Proof.Bound.Num
import Rime.Mldsa87.Proof.BoxWitSpec
import Rime.Mldsa87.Proof.Commitments.RowA
import Rime.Mldsa87.Stamped.Statement.Wit
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Stamped
theorem lead_some {G : Setting} (C' : PieceSet G) (h : ∃ i, i ∉ C'.1) : ∃ ld, dealer C' = some ld := by
  obtain ⟨i, hi⟩ := h
  exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i, List.mem_finRange i, decide_eq_true hi⟩)
theorem level_start : Mark.level (1 / 2 ^ 43) ≤ 44 := by
  have := Real.log_two_lt_d9
  rw [Mark.level, one_div_one_div, Real.log_pow]; push_cast; linarith
theorem chosen_of (op : Box.Wit.Openers) : Chosen := by
  intro e he gad δ s h0 hs
  obtain ⟨f, -, -, hi, -, -, -, -, b₁, b₂⟩ := Num.numbers e he
  have row : ∀ e ∈ Num.table, (7000000 ≤ e.row.V ∧ e.row.lam < 2 ^ 19 ∧ e.row.K ≤ 256 ∧ e.row.m ≤ 256) ∧ e.row.eb = 12 := by
    decide +kernel
  obtain ⟨w, w₁, w₂⟩ := Tok.given e.row e.one e.two b₁ b₂ (row e he).1
  obtain ⟨n, O, g, p, -, l, f₁, f₂⟩ := op e.row gad 0 δ f le_rfl one_pos h0
  have sh : O.share = 1 / 2 ^ 12 := by rw [Opener.share, p, (row e he).2]; norm_num
  have c := Nat.le_ceil (16 * s ^ 2)
  have := level_start
  exact ⟨n, ⟨e.high, 2 ^ 18, O, w, s, 1 / 2 ^ 43, ⌈16 * s ^ 2⌉₊⟩, ⟨Nat.ofNat_le_cast.2 hi, by norm_num, by norm_num,
    ⟨p.ge, p.trans_lt one_pos, by rw [sh]; norm_num⟩, by linarith, by norm_num, le_rfl, by dsimp only; nlinarith,
    by dsimp only; linarith⟩, rfl, w₁, w₂, rfl, g, by rw [sh]; norm_num, f₁, f₂, l⟩
end Rime.Mldsa87.Bound
