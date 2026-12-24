import Refine.GlazeNamed.Proof.Game.Base
/-! # Lists over the members of a set -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

namespace Late
variable {G : Game} {α β : Type} {S : Finset (Party G.ρ)}

/-- The members in order. -/
def members (S : Finset (Party G.ρ)) : List (Party G.ρ) := (List.finRange _).filter (· ∈ S)
theorem across_eq (f : Party G.ρ → α) : across S f = (members S).map f := rfl
theorem mem_members {j} : j ∈ members S ↔ j ∈ S := by simp [members]
theorem members_nodup : (members S).Nodup := (List.nodup_finRange _).filter _
theorem members_toFinset : (members S).toFinset = S := by ext; simp [mem_members]
theorem members_length : (members S).length = S.card := by rw [← List.toFinset_card_of_nodup members_nodup, members_toFinset]
theorem across_length (f : Party G.ρ → α) : (across S f).length = S.card := by rw [across_eq, List.length_map, members_length]
theorem across_congr {f g : Party G.ρ → α} (h : ∀ j ∈ S, f j = g j) : across S f = across S g :=
  List.map_congr_left fun j hj => h j (mem_members.1 hj)
theorem across_sum [AddCommMonoid α] (f : Party G.ρ → α) : (across S f).sum = ∑ j ∈ S, f j := by
  rw [across_eq, ← List.sum_toFinset _ members_nodup, members_toFinset]
/-- Place l of each list belongs to one member. -/
theorem across_place {l : ℕ} (hl : l < S.card) : ∃ j ∈ S, ∀ {α : Type} [Inhabited α] (f : Party G.ρ → α), (across S f)[l]! = f j := by
  have : l < (members S).length := members_length (S := S) ▸ hl
  exact ⟨(members S)[l], mem_members.1 (List.getElem_mem _), fun f => by simp [across_eq, this]⟩
/-- The place of a member. -/
def placeOf (S : Finset (Party G.ρ)) (j : Party G.ρ) : ℕ := (members S).idxOf j
theorem placeOf_lt {j} (hj : j ∈ S) : placeOf S j < S.card := by
  rw [← across_length id, across_eq, List.length_map]; exact List.idxOf_lt_length_iff.2 (mem_members.2 hj)
theorem across_placeOf [Inhabited α] {j} (hj : j ∈ S) (f : Party G.ρ → α) : (across S f)[placeOf S j]! = f j := by
  have : placeOf S j < (members S).length := List.idxOf_lt_length_iff.2 (mem_members.2 hj)
  simp only [across_eq, placeOf] at this ⊢
  rw [getElem!_pos _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
theorem placeOf_eq {l : ℕ} {j} (hl : l < S.card) (h : (across S (·.val))[l]! = j.val) : j ∈ S ∧ placeOf S j = l := by
  have hl' : l < (members S).length := members_length (S := S) ▸ hl
  have e : (members S)[l] = j := Fin.ext (by simpa [across_eq, hl'] using h)
  exact ⟨mem_members.1 (e ▸ List.getElem_mem _), e ▸ List.Nodup.idxOf_getElem members_nodup l hl'⟩
/-- A list of the right length is the list of its entries at the places of the members. -/
theorem across_get [Inhabited α] {x : List α} (h : x.length = S.card) : across S (fun j => x[placeOf S j]!) = x := by
  refine List.ext_getElem (by rw [across_length, h]) fun l h1 h2 => ?_
  obtain ⟨j, hj, e⟩ := across_place (h ▸ h2 : l < S.card)
  rw [← getElem!_pos _ l h1, e, (placeOf_eq (h ▸ h2) (e (·.val))).2, getElem!_pos _ l h2]
/-- Sums over places are sums over members. -/
theorem sum_places [AddCommMonoid α] (f : ℕ → α) : ∑ l ∈ Finset.range S.card, f l = ∑ j ∈ S, f (placeOf S j) :=
  (Finset.sum_bij (fun j _ => placeOf S j) (fun _ hj => Finset.mem_range.2 (placeOf_lt hj))
    (fun a ha b hb e => Fin.ext (by rw [← across_placeOf ha (·.val), ← across_placeOf hb (·.val)]; exact congrArg _ e))
    (fun l hl => let ⟨j, hj, e⟩ := across_place (Finset.mem_range.1 hl); ⟨j, hj, (placeOf_eq (Finset.mem_range.1 hl) (e _)).2⟩)
    fun _ _ => rfl).symm
end Late
end Refine.Glaze.Play
