import LargeTables.Proof.Join.Sim.DeskFirm

/-! # A message reads the memory on the items of its label only -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical Over SeedEngine
open LargeTables.Wire
open MoulinTables (Name Item)
variable {p : Profile} {R : Wire.Rings p} {X : Type} {Y : X → Type} {m m' : Mine R} (C : Finset p.Party) (j : p.Party)

theorem position_mem {v : View p} {i : ℕ} (h : i < v.list.positions.length) :
    Item.attempt (position v i).attempt ∈ Listing.all v.list ∧ Item.kit (position v i).kit ∈ Listing.all v.list := by
  have : position v i ∈ v.list.positions := by rw [position, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  constructor <;> exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, this, by simp⟩)
theorem shares_eq {a} (h : SameAt m m' (.attempt a)) : m.shares j a = m'.shares j a := by simp only [Mine.shares, h.1, h.2]
theorem numbers_eq {v : View p} (k : m.key = m'.key) (h : ∀ y ∈ Listing.all v.list, SameAt m m' y) (chals) : m.numbers chals v = m'.numbers chals v := by
  funext i; simp only [Mine.numbers]
  split_ifs with hi
  · have a := h _ (position_mem hi).1; have b := h _ (position_mem hi).2
    simp only [Mine.masked, a.1, a.2, b.1, b.2, k]
  · rfl
theorem send_eq {chals A y} {l : Label p} (h₁ : ∀ K : Finset p.Party → l.Msg R, l.gather j (fun O => m.term j A y l O + K O) = l.gather j fun O => m'.term j A y l O + K O)
    (h₂ : (m.shut C j chals l : With R X Y _) = m'.shut C j chals l) : (m.send C j chals A y l : With R X Y _) = m'.send C j chals A y l := by
  simp only [Mine.send, add_assoc, h₁, h₂]
theorem send_commit {a chals A y} (h : SameAt m m' (.attempt a)) : (m.send C j chals A y (.commit a) : With R X Y _) = m'.send C j chals A y (.commit a) :=
  send_eq C j (fun K => by simp only [Mine.term, h.1]) rfl
theorem send_list {l chals A y} (h : SameAt m m' (.coin l.coin)) : (m.send C j chals A y (.list l) : With R X Y _) = m'.send C j chals A y (.list l) :=
  send_eq C j (fun K => by have : m.coin l.coin = m'.coin l.coin := h; simp only [Mine.term, this]) rfl
theorem send_number {v : View p} {chals A y} (k : m.key = m'.key) (hp : v.list.positions ≠ []) (h : ∀ y ∈ Listing.all v.list, SameAt m m' y) :
    (m.send C j chals A y (.number v) : With R X Y _) = m'.send C j chals A y (.number v) := by
  have a := h _ (position_mem (List.length_pos_iff.2 hp)).1
  have c : m.coin v.list.coin = m'.coin v.list.coin := h (.coin _) List.mem_cons_self
  exact send_eq C j (fun K => by simp only [Mine.term, a.1, c]) (by simp only [Mine.shut, numbers_eq k h])
theorem send_release {v : View p} {chals A y} (k : m.key = m'.key) (hs : v.sent ≤ v.list.positions.length) (h : ∀ y ∈ Listing.all v.list, SameAt m m' y) :
    (m.send C j chals A y (.release v) : With R X Y _) = m'.send C j chals A y (.release v) := by
  have e (i : ℕ) (hi : Released v i) := position_mem (hi.2.trans_le hs)
  refine send_eq C j (fun K => ?_) ?_
  · funext i
    by_cases hi : Released v i
    · have a := h _ (e i hi).1; have b := h _ (e i hi).2
      simp only [Label.gather, Pi.add_apply, Mine.term, a.1, b.1]
    · simp only [Label.gather, hi, false_and, if_false]
  · simp only [Mine.shut]
    congr 1; funext i
    split_ifs with hi
    · simp only [Mine.response, (h _ (e i hi).1).1, k]
    · rfl

end LargeTables.Run.Sim
