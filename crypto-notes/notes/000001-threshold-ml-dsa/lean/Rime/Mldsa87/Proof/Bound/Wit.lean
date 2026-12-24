import Rime.Mldsa87.Proof.Bound.SmallIdle
import Rime.Mldsa87.Proof.Lemmas.OpenerC
import Rime.Mldsa87.Proof.ViaZero
import Rime.Mldsa87.Witness.Live.Win
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Stamped
open Rime.Mldsa87.Live (toyWorld toyF rowToy rowToy_fit metBy_zero pieceWidth toy_verifies use_piece use_id)
theorem passes : Passes := fun e he W => Live.passes e he W
theorem met_at (op : Box.Wit.Openers) {e : Num.Sheet} (he : e ∈ Num.table.take 2) (t2 : e.row.t = 2) (C D : Finset (Fin e.row.n))
    (h : Fin e.row.n) (cd : C ⊆ D) (d1 : #D = 1) (hD : h ∉ D) :
    let F := toyF (pieceWidth e.row) (fun _ => pieceWidth e.row) fun _ _ => 0
    ∃ (C' : PieceSet (setting e.row (toyWorld e.row.n C h F))) (ld : Fin e.row.n) (n : ℕ) (x : Choice e.row (Fin (n + 1)))
      (A : Foe (signer e.row (toyWorld e.row.n C h F))) (k N : ℕ), Fit C' ld ∧ x.Ok ∧ A.Caps Call.isOra 1 1 1 k ∧
      (∀ i, Law.Calls Call.isOra (A.shadow i) (k + 1)) ∧ Sends Call.isOra A.shadow N ∧
      growth (toyWorld e.row.n C h F) (.counted (k + 1)) N ≤ 8 * x.s ^ 2 ∧
      growth (toyWorld e.row.n C h F) (.looks 1 1 k) N ≤ 8 * x.s ^ 2 ∧
      0 < (four e.row (toyWorld e.row.n C h F)).chance A.shadow ∧ 0 < (zero e.row (toyWorld e.row.n C h F)).chance A.shadow := by
  intro F
  have hy := rowToy_fit e he C h F (fun K lab => use_piece _ _ _ K lab) fun K c lab => use_id _ _ _ K lab c
  obtain ⟨A, k, N, caps, calls, sends, win⟩ := metBy_zero hy
  let W := toyWorld e.row.n C h F
  let C' : PieceSet (setting e.row W) := ⟨D, by show #D = e.row.t - 1; rw [d1, t2]⟩
  obtain ⟨ld, l⟩ := lead_some C' ⟨h, hD⟩
  set g₁ := growth W (.counted (k + 1)) N
  set g₂ := growth W (.looks 1 1 k) N
  obtain ⟨n, x, ok, -, -, -, s, -⟩ := chosen_of op e (List.mem_of_mem_take he) (fun _ => 0) 1 (10 + |g₁| + |g₂|) one_pos
    (by linarith [abs_nonneg g₁, abs_nonneg g₂])
  have big : ∀ y : ℝ, |y| ≤ x.s → y ≤ 8 * x.s ^ 2 := fun y hy => by
    have : 1 ≤ x.s := by rw [s]; linarith [abs_nonneg g₁, abs_nonneg g₂]
    nlinarith [le_abs_self y]
  refine ⟨C', ld, n, x, A, k, N, ⟨fun m => hD (cd m), cd, l, by norm_num [W], by norm_num [W], toy_verifies⟩, ok, caps, calls,
    sends, big _ (by rw [s]; linarith [abs_nonneg g₂]), big _ (by rw [s]; linarith [abs_nonneg g₁]),
    win.trans_le (order e.row W A.shadow), win⟩
theorem met (op : Box.Wit.Openers) : Met := by
  intro z hz
  have L : 2 ≤ Num.table.length := by decide +kernel
  have sz : ((Num.table.take 2)[0]'(by simp only [List.length_take]; omega)).row.t = 2 ∧ ((Num.table.take 2)[0]'(by simp only [List.length_take]; omega)).row.n = 2 ∧
      ((Num.table.take 2)[1]'(by simp only [List.length_take]; omega)).row.t = 2 ∧ ((Num.table.take 2)[1]'(by simp only [List.length_take]; omega)).row.n = 3 := by
    decide +kernel +revert
  have mem : ∀ (j : ℕ) (hj : j < 2), (Num.table.take 2)[j]'(by simp only [List.length_take]; omega) ∈ Num.table.take 2 :=
    fun j hj => List.getElem_mem _
  have go : ∀ (e : Num.Sheet) (he : e ∈ Num.table.take 2) (l : ℕ) (C D : Finset (Fin e.row.n)) (h : Fin e.row.n), e.row.t = 2 →
      C ⊆ D → #D = 1 → h ∉ D → #C = l →
      ∃ e' ∈ Num.table, e'.row.t = 2 ∧ e'.row.n = e.row.n ∧
      ∃ (W : World e'.row.n) (C' : PieceSet (setting e'.row W)) (ld : Fin e'.row.n) (n : ℕ) (x : Choice e'.row (Fin (n + 1)))
        (A : Foe (signer e'.row W)) (h N : ℕ), #W.C = l ∧ 1 ≤ W.qG ∧ 1 ≤ W.qS ∧ Fit C' ld ∧ x.Ok ∧ A.Caps Call.isOra 1 1 1 h ∧
        (∀ i, Law.Calls Call.isOra (A.shadow i) (h + 1)) ∧ Sends Call.isOra A.shadow N ∧
        growth W (.counted (h + 1)) N ≤ 8 * x.s ^ 2 ∧ growth W (.looks 1 1 h) N ≤ 8 * x.s ^ 2 ∧
        0 < (four e'.row W).chance A.shadow ∧ 0 < (zero e'.row W).chance A.shadow := by
    intro e he l C D h t2 cd d1 hD cl
    obtain ⟨C', ld, n, x, A, k, N, r⟩ := met_at op he t2 C D h cd d1 hD
    exact ⟨e, List.mem_of_mem_take he, t2, rfl, _, C', ld, n, x, A, k, N, cl, by norm_num [toyWorld], by norm_num [toyWorld], r⟩
  simp only [Rime.Live.sizes, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · set e := (Num.table.take 2)[1]'(by simp only [List.length_take]; omega)
    have n3 : e.row.n = 3 := sz.2.2.2
    have one : ({⟨1, by omega⟩} : Finset (Fin e.row.n)).card = 1 := card_singleton _
    obtain ⟨e', he', t, n, r⟩ := go e (mem 1 one_lt_two) 1 {⟨1, by omega⟩} {⟨1, by omega⟩} ⟨0, by omega⟩ sz.2.2.1 subset_rfl one
      (by simp [Fin.ext_iff]) one
    exact ⟨e', he', t, n.trans n3, r⟩
  · set e := (Num.table.take 2)[0]'(by simp only [List.length_take]; omega)
    have n2 : e.row.n = 2 := sz.2.1
    have one : ({⟨1, by omega⟩} : Finset (Fin e.row.n)).card = 1 := card_singleton _
    obtain ⟨e', he', t, n, r⟩ := go e (mem 0 two_pos) 1 {⟨1, by omega⟩} {⟨1, by omega⟩} ⟨0, by omega⟩ sz.1 subset_rfl one
      (by simp [Fin.ext_iff]) one
    exact ⟨e', he', t, n.trans n2, r⟩
  · set e := (Num.table.take 2)[0]'(by simp only [List.length_take]; omega)
    have n2 : e.row.n = 2 := sz.2.1
    obtain ⟨e', he', t, n, r⟩ := go e (mem 0 two_pos) 0 ∅ {⟨1, by omega⟩} ⟨0, by omega⟩ sz.1 (empty_subset _) (card_singleton _)
      (by simp [Fin.ext_iff]) rfl
    exact ⟨e', he', t, n.trans n2, r⟩
theorem witnesses_of (op : Box.Wit.Openers) : Witnesses := ⟨passes, chosen_of op, met op⟩
theorem witnesses : Witnesses := witnesses_of Box.Wit.openers
theorem idle : Idle := idle_of Box.Wit.openers
end Rime.Mldsa87.Bound
