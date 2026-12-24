import Refine.MoulinMajority.Proof.Packed.State
open MoulinMajority MoulinMajority.Packed
/-! # The claims of rounds 5 to 11 of a packed batch, and how they land -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open Refine.Moulin.Eng (RelationsIs Writing Pending PsAre)
variable {G : Setup} {t : MoulinMajority.Task G} {γ : ℕ → Broadcast G}

theorem prog_next {n : ℕ} {c rest} (h : Unrolls (prog t n) c rest) : prog t (n + 1) = rest (outsAt t (n + 4) c.length) := by
  obtain ⟨k, e, hk⟩ := h
  rw [Frame.prog_succ e]; exact hk _ (by simp)
theorem claims_of {n : ℕ} {c rest} (h : Unrolls (prog t n) c rest) : claimsAt t (n + 4) = c := by
  obtain ⟨k, e, -⟩ := h
  rw [claimsAt, Nat.add_sub_cancel, e]
theorem prog_one : prog t 1 = noiseAndMasks (attemptGroups t) (coinBit t) := rfl
/-- The lengths of the comparisons after step s. -/
theorem coins_lengths : ∀ s, (coinsAt t s).1.map List.length =
    (List.range (15 * attemptGroups t)).map fun n => (fun x => x - x / 2)^[s] (if n % 15 < 13 then 23 else 22)
  | 0 => by simp only [coinsAt, List.map_map]; exact List.map_congr_left fun n _ => testOf_length ..
  | s + 1 => by
    have := congrArg (List.map fun x => x - x / 2) (coins_lengths s)
    simp only [List.map_map] at this
    simp only [coinsAt, joinAll_lengths, Function.iterate_succ_apply']
    exact this
theorem coins_count (s : ℕ) : (coinsAt t s).1.length = 15 * attemptGroups t := by simpa using congrArg List.length (coins_lengths (t := t) s)
theorem coins_long {s : ℕ} (hs : s ≤ 5) : ∀ l ∈ (coinsAt t s).1, (if s = 5 then 1 else 2) ≤ l.length := fun l hl => by
  have : l.length ∈ (coinsAt t s).1.map List.length := List.mem_map_of_mem hl
  rw [coins_lengths, List.mem_map] at this
  obtain ⟨n, -, e⟩ := this
  have key : ∀ s ≤ 5, ∀ m ∈ [22, 23], (if s = 5 then 1 else 2) ≤ (fun x => x - x / 2)^[s] m := by decide
  rw [← e]; exact key s hs _ (by split <;> simp)
variable (hT : 0 < attemptGroups t)
include hT
theorem mid_unrolls {s : ℕ} (hs : s ≤ 4) : Unrolls (coinMid (attemptGroups t) (coinBit t) (s + 1) (coinsAt t s).1 (coinsAt t s).2)
    (midClaims (attemptGroups t) (s + 1) (coinsAt t s).1 (coinsAt t s).2) fun r => let first := ((coinsAt t s).1.flatMap roundClaims).length
      coinMid (attemptGroups t) (coinBit t) (s + 1 + 1) (joinAll (coinsAt t s).1 ((r.take first).map (·.2))) (setsAfter (s + 1) first (coinsAt t s).2 r) :=
  opens_mid _ hT (by omega) (by omega) (List.ne_nil_of_length_pos (by rw [coins_count]; omega))
    (fun l hl => by simpa [show s ≠ 5 by omega] using coins_long (by omega) l hl) _
theorem prog_mid : ∀ s ≤ 5, prog t (s + 2) = coinMid (attemptGroups t) (coinBit t) (s + 1) (coinsAt t s).1 (coinsAt t s).2
  | 0, _ => by rw [prog_next (n := 1) (prog_one ▸ opens_coins' _ hT), coinPairClaims_length]; rfl
  | s + 1, h => by rw [prog_next (n := s + 2) (prog_mid s (by omega) ▸ mid_unrolls hT (by omega))]; rfl
theorem claims_five : claimsAt t 5 = coinPairClaims (attemptGroups t) (coinBit t) := claims_of (n := 1) (prog_one ▸ opens_coins' _ hT)
theorem claims_mid {s : ℕ} (hs : s ≤ 4) : claimsAt t (s + 6) = midClaims (attemptGroups t) (s + 1) (coinsAt t s).1 (coinsAt t s).2 :=
  claims_of (n := s + 2) (prog_mid hT s (by omega) ▸ mid_unrolls hT hs)
/-- The results of the comparisons, and the bits of the cells. -/
def lessAt (t : MoulinMajority.Task G) (n : ℕ) : Affine := ((coinsAt t 5).1.map lessOf).getD n 0
def hotAt (t : MoulinMajority.Task G) (k : ℕ) : ℕ → Affine := if k < 2 * attemptGroups t then oneHot ((coinsAt t 5).2 k) else 0
theorem prog_seven : prog t 7 = coinEnd (attemptGroups t) (coinBit t) (lessAt t) (hotAt t) := (prog_mid hT 5 le_rfl).trans (mid_six ..)
theorem claims_last : claimsAt t 11 = endClaims (coinBit t) (attemptGroups t) (lessAt t) (hotAt t) :=
  claims_of (n := 7) (prog_seven hT ▸ opens_end _ hT _ _)
omit hT

theorem leading_length (r : Broadcast G) (n : ℕ) : (leading t r n).length = Packed.ahead t n := by simp [leading]
theorem leading_l (r : Broadcast G) (n : ℕ) : ∀ x ∈ leading t r n, x.l = 0 := fun x hx => by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  dsimp only; split <;> rfl
theorem claims_length (S : Packed.Shaped t γ) {n : ℕ} (h4 : 4 ≤ n) (h10 : n ≤ 10) : (claimsAt t n).length = zeroed t n := by
  have := S.lengths.1 n (mem_Icc.2 ⟨by omega, by omega⟩)
  rw [showsAt, if_neg (by omega), if_pos (by omega), less, List.length_append, leading_length, openedIn, if_neg (by omega)] at this
  simpa using this
theorem seenTo_succ {n : ℕ} (h : 2 ≤ n) : seenTo t γ (n + 1) = seenTo t γ n ++ (checkedAt t γ (n + 1)).map landed := by
  rw [seenTo, show n + 1 - 2 = n - 2 + 1 by omega, List.range'_concat, List.flatMap_append, List.flatMap_singleton, List.map_append,
    show 3 + 1 * (n - 2) = n + 1 by omega, seenTo]

/-- The relations read of a claim that has landed its products, and its value less its linear part. -/
theorem seen_congr {r pts} {seen seen' : List OpenedRelation} {wait cur sent} (h : Writing r pts seen wait cur sent)
    (e : seen.map (fun s => (s.1.1, s.2 - s.1.2 pts)) = seen'.map fun s => (s.1.1, s.2 - s.1.2 pts)) : Writing r pts seen' wait cur sent := by
  have e1 : seen.map (·.1.1) = seen'.map (·.1.1) := by simpa [Function.comp_def] using congrArg (List.map Prod.fst) e
  have e2 : seen.map (fun s => s.2 - s.1.2 pts) = seen'.map fun s => s.2 - s.1.2 pts := by simpa [Function.comp_def] using congrArg (List.map Prod.snd) e
  have e3 : Eng.pairsOf seen wait = Eng.pairsOf seen' wait := by simp only [Eng.pairsOf, List.flatMap_def, e1]
  have e4 : seen.map (·.1.1.length) = seen'.map (·.1.1.length) := by simpa [Function.comp_def] using congrArg (List.map List.length) e1
  have e5 : seen.length = seen'.length := by simpa using congrArg List.length e1
  exact ⟨e3 ▸ h.x, e3 ▸ h.y, e4 ▸ h.products, e2 ▸ h.rest, h.waiting, h.masks, h.sum, h.count, h.short, e3 ▸ e5 ▸ h.room⟩

/-- The claims seen leave room for those of a round. -/
def Roomy (seen : List OpenedRelation) : Prop := (seen.flatMap (·.1.1)).length + seen.length ≤ 2 ^ 30
theorem Roomy.nil : Roomy [] := by simp [Roomy]
theorem Roomy.room {seen} (h : Roomy seen) {wait : List Pending} (hw : ∀ x ∈ wait, x.pairs.length ≤ 16) (hl : wait.length ≤ 2 ^ 24)
    {cur : List (Affine × Affine)} (hc : cur.length ≤ 16) : (Eng.pairsOf seen wait ++ cur).length + seen.length + wait.length + 1 < 2 ^ 32 := by
  have : (wait.flatMap (·.pairs)).length ≤ wait.length * 16 := by
    rw [List.length_flatMap]; simpa using List.sum_le_card_nsmul (wait.map (·.pairs.length)) 16 (by simpa using hw)
  unfold Roomy at h
  simp only [Eng.pairsOf, List.length_append]; omega
theorem roomy_seen (ok : Ok t) (S : Packed.Shaped t γ) {n : ℕ} (h : n ≤ 11) : Roomy (seenTo t γ n) := by
  have sub : ((List.range' 3 (n - 2)).flatMap (checkedAt t γ)).Sublist (checked t γ) := by
    rw [checked, show 9 = n - 2 + (9 - (n - 2)) by omega, ← List.range'_append_1, List.flatMap_append]; exact List.sublist_append_left ..
  have l1 := sub.length_le
  have l2 := (sub.map (·.pairs.length)).sum_le_sum fun _ _ => Nat.zero_le _
  have p := ok.facts.products.2
  have z := (sized ok).claims
  have l3 : (checked t γ).length = 2 * roots t + ∑ n ∈ Icc 4 11, openedIn t n := by
    have l (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 11) := S.lengths.2.2.1 n (mem_Icc.2 ⟨h1, h2⟩)
    rw [show Icc 4 11 = ({4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) from rfl]
    simp [checked, List.range', S.lengths.2.1, l]
  rw [S.products.1] at l2
  have : 82 * polysPerVector t + 3457 * attemptGroups t ≤ (plan t).products := (Nat.le_add_right _ (polysPerUnit t + 1)).trans (le_max_left _ _)
  simp only [Roomy, seenTo, List.flatMap_map, landed, List.length_flatMap, List.length_map] at l1 l2 ⊢
  omega
end Refine.Moulin.Packed
