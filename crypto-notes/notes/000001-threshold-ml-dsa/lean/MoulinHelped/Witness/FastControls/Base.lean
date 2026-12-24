import MoulinHelped.Witness.Specs.CtlSpec
noncomputable section
namespace MoulinHelped.Fast.Ablation
open Finset
open Moulin.Engine (nth)

abbrev base_G : Setup := ⟨4, 1, 1, 1, 1, 1, {2}, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
abbrev base_t : Task base_G := .batch univ ⟨0, 0, 0, default, 0⟩ ⟨4, 0, 0, {3, 4}⟩

theorem base_on (ρ : ℕ) : base_G.members ρ = if ρ = 0 then univ else ∅ := by
  ext j; by_cases h : ρ = 0 <;> simp [Setup.members, h, eq_comm]

theorem base_ok : base_G.Ok := by
  refine ⟨fun j => ⟨by simp, by simp; omega⟩, fun ρ => ⟨fun a _ b _ h => by simpa using h, ?_, ?_⟩⟩
  · exact (card_le_card inter_subset_right).trans (by simp)
  · rw [base_on]; by_cases h : ρ = 0
    · right; simp [h, Setup.minBatch]
    · left; simp [h]

theorem base_keepers : base_t.signers = {2, 3} := by decide
theorem base_holders : base_t.holders = univ := rfl
theorem base_dealers : base_t.dealers.toFinset = {0, 1, 2} := by
  rw [show base_t.dealers = (base_t.holders.sort (· ≤ ·)).take 3 from rfl, base_holders, Fin.sort_univ]; decide

theorem base_tok : base_t.Ok := by
  refine ⟨by simp [Task.parties, Task.committee, base_on], by simp [Task.parties], ?_, ?_⟩
  · refine ⟨by simp [Setup.minBatch], by decide, ?_⟩
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact mem_image.2 ⟨2, by simp, rfl⟩
    · exact mem_image.2 ⟨3, by simp, rfl⟩
  · simp

theorem base_side (b : Bool) (i : Party base_G) : sideF b base_t i = if b then {0, 1, 2} else univ := by
  cases b <;> simp [sideF, Task.receivers, base_dealers, base_holders]

theorem base_pads (s : Finset (Party base_G)) (hs : (s \ base_G.corrupt) \ base_t.signers = {0, 1}) (T : Table base_G) :
    helperPads base_t s T = padOver 0 s (fun j => (T 0 j, T j 0)) .online + padOver 1 s (fun j => (T 1 j, T j 1)) .online := by
  rw [helperPads, hs, sum_pair (by decide)]

theorem base_known : Known base_t {0, 1, 2} := by
  intro T T' h
  have h02 := h 0 2 (Or.inr (by simp)); have h12 := h 1 2 (Or.inr (by simp))
  rw [base_pads _ (by rw [base_keepers]; decide), base_pads _ (by rw [base_keepers]; decide)]
  simp only [padOver, show ({0, 1, 2} : Finset (Party base_G)).erase 0 = {1, 2} from by decide,
    show ({0, 1, 2} : Finset (Party base_G)).erase 1 = {0, 2} from by decide]
  simp [h02, h12]; abel

def base_T : Table base_G := fun i j => if i = 0 ∧ j = 3 then fun _ _ => ((1, 0) : MoulinMajority.Twin) else 0

theorem base_unknown : ¬ Known base_t univ := by
  intro hk
  have h := congrFun (hk 0 base_T fun i j hij => by
    simp only [base_T]; rw [if_neg]; · rfl
    rintro ⟨rfl, rfl⟩; simp at hij) 0
  rw [base_pads _ (by rw [base_keepers]; decide), base_pads _ (by rw [base_keepers]; decide)] at h
  simp only [padOver, show (univ : Finset (Party base_G)).erase 0 = {1, 2, 3} from by decide,
    show (univ : Finset (Party base_G)).erase 1 = {0, 2, 3} from by decide] at h
  simp [sum_insert, base_T, nth, Prod.ext_iff] at h

theorem baseOnly : BaseOnly := by
  refine ⟨fun G t i => by simp [sideF, Task.padSet], base_G, base_t, base_ok, base_tok, rfl, ?_, ?_, fun i => ?_⟩
  · rw [base_dealers, base_keepers]; exact ⟨0, by decide⟩
  · rw [base_dealers, base_keepers]; decide
  · rw [base_side, base_side]; exact ⟨base_known, base_unknown⟩
end MoulinHelped.Fast.Ablation
