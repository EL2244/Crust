import MoulinMajority.Counted.Kept.Proof.PadGame
import MoulinMajority.Counted.Kept.Proof.Pick
import MoulinMajority.Counted.Kept.Proof.Set
import MoulinMajority.Counted.Kept.Proof.Shelf
import MoulinMajority.Counted.Kept.Proof.StubFacts
import MoulinMajority.Counted.Kept.Proof.Tie
open Cost Cost.Circuit MoulinMajority.Counted.Programs
noncomputable section
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Forgery
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.Counted.Programs (Shelf)
set_option maxRecDepth 8000

def linkAt (t e : List (List ℕ)) (i : ℕ) : ℕ :=
  if i < 128 then 0 else if i < 144 then (t.getD ((i - 128) / 2) []).getD ((i - 128) % 2) 0
  else (e.getD ((i - 144) / 16) []).getD ((i - 144) % 16) 0
def kemRows : ℕ → ℕ := linkAt [[7, 1], [], [7, 1], [13, 1], [7, 1]]
  [[6521, 1, 0, 0, 0, 1, 1, 19, 0, 0, 0, 0, 2879, 0, 1],
    [26973, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 25920, 0, 2],
    [4793, 1, 0, 0, 0, 1, 1, 22, 0, 0, 0, 0, 0, 0, 0],
    [12449, 0, 1, 0, 0, 1, 1, 42, 0, 0, 0, 0, 3927, 0, 1],
    [6574, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]]
def keyRows : ℕ → ℕ := past <| linkAt [[7, 1], [], [7, 1], [1717, 2], [7, 1]]
  [[11162, 0, 1, 0, 0, 1, 1, 18, 129, 1731, 2, 1, 3839, 960, 1],
    [154637, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 66240, 0, 2],
    [4793, 1, 0, 0, 0, 1, 1, 22, 0, 0, 0, 0, 0, 0, 0],
    [19273, 0, 7, 525, 3, 1, 1, 899, 1274, 1731, 2, 2, 4882, 1088, 1],
    [6574, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]]
def sisRows : ℕ → ℕ := past <| linkAt [[11, 2], [], [7, 1], [1717, 2], [7, 1]]
  [[11141, 0, 1, 0, 0, 1, 1, 2, 129, 1731, 2, 1, 3842, 960, 1],
    [154637, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 66240, 0, 2],
    [4793, 1, 0, 0, 0, 1, 1, 22, 0, 0, 0, 0, 0, 0, 0],
    [19273, 0, 7, 525, 3, 1, 1, 899, 1274, 1731, 2, 2, 4882, 1088, 1],
    [6574, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]]
def five (C₀ C₁ C₂ C₃ C₄ : Chain) : ℕ → Chain | 0 => C₀ | 1 => C₁ | 2 => C₂ | 3 => C₃ | _ => C₄
theorem text_five (C₀ C₁ C₂ C₃ C₄ : Chain) : text (five C₀ C₁ C₂ C₃ C₄) = C₀.size + C₁.size + C₂.size + C₃.size + C₄.size := by
  simp only [text, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]; rfl
theorem text_viewed (C₀ C₁ C₂ C₃ C₄ : Chain) :
    text (fun j => (five C₀ C₁ C₂ C₃ C₄ j).viewed j) ≤ C₀.size + C₁.size + C₂.size + C₃.size + C₄.size + 60 := by
  rw [← text_five]
  exact (Finset.sum_le_sum fun j _ => size_viewed (five C₀ C₁ C₂ C₃ C₄ j) j).trans (Finset.sum_add_distrib.trans (by simp [text, Chain.size])).le

theorem kem_links : ∃ C : ℕ → Chain, text C ≤ 2 ^ 14 ∧ kemCode.size ≤ 2 ^ 14 ∧ Cost.Plain (fun _ => false) kemCode 2 ∧
    ∀ (G : Setup) (Q' : Type) [Data Q'] (R' : Q' → Type) [∀ x, Data (R' x)] E (y : Prices) [Throws E] [Tolls E y.g] b v,
    Answers (G := G) (R' := R') E y kemNums b kemAt kemOf kemAns kemCode false nought' v ∧
      ∀ t, ∀ j < 5, Serves G E kemRows b false j (C j) (.comp kemCode toView') (beside' nought') (pair t v) := by
  refine ⟨five chainOwnH chainOwnA chainHash chainGenK chainPrf, (text_five ..).trans_le ?_, kem_facts.1, kem_facts.2.1,
    fun G Q' _ R' _ E y _ _ b v => ⟨kem_facts.2.2 G Q' R' E y b v, fun t j hj => Serves.blind (by decide +kernel) ?_⟩⟩
  · have := size_ownH; have := size_ownA; have := size_hash; have := size_genK; have := size_prf; omega
  interval_cases j
  exacts [serves_ownH (by unfold Row; decide),
      serves_ownA (t := []) (by unfold Row; decide),
      serves_hash (by unfold Row; decide),
      serves_genK (by unfold Row; decide),
      serves_prf (by unfold Row; decide)]
theorem key_links : ∃ C : ℕ → Chain, text C ≤ 2 ^ 14 ∧ keyCode.size ≤ 2 ^ 14 ∧ Cost.Plain (fun _ => false) keyCode 2 ∧
    ∀ (G : Setup) E (y : Prices) [Throws E] [Tolls E y.g] b (shelf : Programs.Shelf G) rho A set v, 1 ≤ b → b ≤ 300 → Reads shelf rho A set b v →
    Answers (R' := Nothing) E y keyNums b keyAt keyRead
      (upAns (fun y => call (R := Two Nothing (Two UpV fun _ : Bytes => Out)) (.inr (.inr y))) shelf rho A set) keyCode false (upForm b) v ∧
      ∀ t, ∀ j < 5, Serves G E keyRows b false j (C j) (.comp keyCode toView') (beside' (upForm b)) (pair t v) := by
  refine ⟨fun j => (five chainKeyH chainPlantA chainHash chainS chainPrf j).viewed j, (text_viewed ..).trans ?_, key_facts.1, key_facts.2.1,
    fun G E y _ _ b shelf rho A set v hb hb' h => ⟨key_facts.2.2 G E y b shelf rho A set v hb hb' h, fun t j hj => Serves.viewed hj ?_⟩⟩
  · have := size_keyH; have := size_plantA; have := size_hash; have := size_chainS; have := size_prf; omega
  obtain ⟨i, i', l, t₁, t₂, t₃, h₁, h₂, h₃, e⟩ := id h
  subst e
  interval_cases j
  exacts [serves_keyH (by unfold Row; decide),
      serves_plantA (t := []) (by unfold Row; decide),
      serves_hash (by unfold Row; decide),
      serves_genS hb hb' h (by unfold Row; decide),
      serves_prf (by unfold Row; decide)]
theorem sis_links : ∃ C : ℕ → Chain, text C ≤ 2 ^ 14 ∧ sisCode.size ≤ 2 ^ 14 ∧ Cost.Plain anyCall sisCode 2 ∧
    ∀ (G : Setup) E (y : Prices) [Throws E] [Tolls E y.g] b (shelf : Programs.Shelf G) rho A set v, 1 ≤ b → b ≤ 300 → Reads shelf rho A set b v →
    Answers (R' := fun _ : Bytes => Out) E y sisNums b sisAt sisOf
      (upAns (fun y => call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) shelf rho A set) sisCode true (upForm b) v ∧
      ∀ t, ∀ j < 5, Serves G E sisRows b true j (C j) (.comp sisCode toView') (beside' (upForm b)) (pair t v) := by
  refine ⟨fun j => (five chainSisH chainPlantA chainHash chainS chainPrf j).viewed j, (text_viewed ..).trans ?_, sis_facts.1, sis_facts.2.1,
    fun G E y _ _ b shelf rho A set v hb hb' h => ⟨sis_facts.2.2 G E y b shelf rho A set v hb hb' h, fun t j hj => Serves.viewed hj ?_⟩⟩
  · have := size_sisH; have := size_plantA; have := size_hash; have := size_chainS; have := size_prf; omega
  obtain ⟨i, i', l, t₁, t₂, t₃, h₁, h₂, h₃, e⟩ := id h
  subst e
  interval_cases j
  exacts [serves_sisH (by unfold Row; decide),
      serves_plantA (t := []) (by unfold Row; decide),
      serves_hash (by unfold Row; decide),
      serves_genS hb hb' h (by unfold Row; decide),
      serves_prf (by unfold Row; decide)]
end MoulinMajority.Counted.Kept
