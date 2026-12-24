import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Witness.PackedControls.GameCoverHub
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Ablation.Walk (hon)
open MoulinMajority.Ablation.Game (fixDith DrewSeat)

theorem names_rc : Walk.Names tc rc := fun j => by simp only [rc, if_pos (le_refl 1)]
theorem quiet_rc : Walk.Quiet rc := ⟨by simp only [rc, if_pos (Nat.zero_le 1), if_pos (le_refl 1)], rfl, rfl⟩
theorem tcf : tc.f = 1 := rfl
theorem hu_tc : ∀ j, j ∈ tc.parties := fun j => by simp [tc, Task.parties]
theorem kc_swap : ∀ i j, Kc i j = (Kc j i).swap := fun _ _ => rfl
theorem cap_tc : 0 < tc.cap.2 := by decide
theorem rc3 : #(rc 3).audited = tc.audits ∧ (rc 3).audited ⊆ range tc.candidates := by
  have e : (rc 3).audited = range tc.audits := by simp [rc]
  rw [e, card_range]
  exact ⟨rfl, fun x hx => by simp only [mem_range] at hx ⊢; simp only [Task.candidates]; omega⟩

theorem mem_take_finRange {i : Party Gc} {m : ℕ} (h : i.val < m) : i ∈ ((univ : Finset (Party Gc)).sort (· ≤ ·)).take m := by
  rw [Fin.sort_univ]
  exact List.mem_iff_getElem.2 ⟨i.val, by rw [List.length_take, List.length_finRange]; exact Nat.lt_min.2 ⟨h, i.isLt⟩, by simp⟩
theorem not_mem_take_finRange {i : Party Gc} {m : ℕ} (h : m ≤ i.val) : i ∉ ((univ : Finset (Party Gc)).sort (· ≤ ·)).take m := by
  rw [Fin.sort_univ]
  intro hm
  obtain ⟨e, he, hx⟩ := List.mem_iff_getElem.1 hm
  simp at he hx
  subst hx
  simp at h
  omega
theorem bad_not_round : bad ∉ tc.rounders := by
  show bad ∉ ((tc.parties.sort (· ≤ ·)).take (2 * tc.f + 1)).toFinset
  rw [List.mem_toFinset, show tc.parties = univ from rfl]
  exact not_mem_take_finRange (by decide)
theorem round_lt {j : Party Gc} (h : j ∈ tc.rounders) : j.val < 3 := by
  by_contra hc
  have : j ∉ ((tc.parties.sort (· ≤ ·)).take (2 * tc.f + 1)).toFinset := by
    rw [List.mem_toFinset, show tc.parties = univ from rfl]
    exact not_mem_take_finRange (by rw [tcf]; omega)
  exact this h
theorem mem_honest {j : Party Gc} : j ∈ honest ↔ j.val < 4 := by
  revert j
  show ∀ j : Fin 5, j ∈ (List.finRange 5).take 4 ↔ j.val < 4
  decide

variable {μ : Mode Gc (Laws Uc)} {T : Table Gc} {δ : Party Gc → ℕ → Pair}
theorem foldl_dith (l : List (Party Gc)) (μ : Mode Gc (Laws Uc)) (w : World Gc) (a : PrepRun Gc) :
    (l.foldl (fun μ j => fixDith μ j (δ j)) μ).dither w a =
      if a.party ∈ l ∧ ¬ DrewSeat a.party w then pure (δ a.party) else μ.dither w a := by
  induction l generalizing μ with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    simp only [fixDith, List.mem_cons]
    by_cases h1 : a.party ∈ l <;> by_cases h2 : a.party = x <;> by_cases h3 : DrewSeat a.party w <;> simp_all
theorem foldl_other (l : List (Party Gc)) (μ : Mode Gc (Laws Uc)) :
    (l.foldl (fun μ j => fixDith μ j (δ j)) μ).table = μ.table ∧ (l.foldl (fun μ j => fixDith μ j (δ j)) μ).takes = μ.takes ∧
      (l.foldl (fun μ j => fixDith μ j (δ j)) μ).firstCommit = μ.firstCommit ∧ (l.foldl (fun μ j => fixDith μ j (δ j)) μ).enter = μ.enter ∧
      (l.foldl (fun μ j => fixDith μ j (δ j)) μ).online = μ.online := by
  induction l generalizing μ with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons x l ih => rw [List.foldl_cons]; exact ih _

theorem fixedC_table (w : World Gc) (hw : w.tables = []) : (fixedC μ T δ).table w = pure T := by
  rw [fixedC, (foldl_other _ _).1]
  simp [Mode.fixT, hw]
theorem fixedC_dith (w : World Gc) (a : PrepRun Gc) (hr : a.party ∈ tc.rounders) (hd : ¬ DrewSeat a.party w) :
    (fixedC μ T δ).dither w a = pure (dRound δ a.party) := by
  rw [fixedC, foldl_dith, if_pos ⟨mem_honest.2 (by have := round_lt hr; omega), hd⟩, dRound, if_pos hr]
theorem fixedC_takes (μ : Mode Gc (Laws Uc)) (T : Table Gc) (δ : Party Gc → ℕ → Pair) : (fixedC μ T δ).takes = μ.takes := by
  rw [fixedC, (foldl_other _ _).2.1]; rfl
theorem fixedC_first (μ : Mode Gc (Laws Uc)) (T : Table Gc) (δ : Party Gc → ℕ → Pair) : (fixedC μ T δ).firstCommit = μ.firstCommit := by
  rw [fixedC, (foldl_other _ _).2.2.1]; rfl
theorem fixedC_enter (μ : Mode Gc (Laws Uc)) (T : Table Gc) (δ : Party Gc → ℕ → Pair) : (fixedC μ T δ).enter = μ.enter := by
  rw [fixedC, (foldl_other _ _).2.2.2.1]; rfl
end MoulinMajority.Packed.Ablation.Game.Cover
