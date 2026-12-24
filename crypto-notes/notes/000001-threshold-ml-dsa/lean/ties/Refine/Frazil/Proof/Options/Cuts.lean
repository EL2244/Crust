import Refine.Frazil.Statement.Options
import Refine.Frazil.Proof.Honest.Shown
/-! # Cut terms add up near their sum -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.Frazil.Proof.Commit
open frazil.profile (Profile)
open Common (Bytes)

namespace Cuts
theorem lookup_map (φ : ℕ → ℕ) (i : ℕ) : ∀ l v : List ℕ, (l.zip (v.map φ)).lookup i = ((l.zip v).lookup i).map φ
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, y :: v => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, lookup_map φ i l v]
    cases i == a <;> rfl
theorem sentAt_map {φ : ℕ → ℕ} (h : φ 0 = 0) (p : Profile) (a x j : ℕ) (v : List ℕ) (i : ℕ) :
    sentAt p a x j (v.map φ) i = φ (sentAt p a x j v i) := by
  rw [sentAt, sentAt, lookup_map]
  cases ((sentPlaces p a x j).zip v).lookup i <;> simp [h]
/-- One panel holds all holders that send a place. -/
theorem one_panel {p : Profile} (hp : Tabled p) {a i : ℕ} (hi : i < places a) (x : ℕ) :
    ∃ k, ∀ j, i ∈ sentPlaces p a x j → (panel p a x k).testBit j := by
  obtain ⟨c0, cn, mono⟩ := cut_le hp (places a)
  have ex : ∃ m, i < cut p (places a) m := ⟨_, cn.symm ▸ hi⟩
  refine ⟨Nat.find ex - 1, fun j hj => ?_⟩
  obtain ⟨k, hk, hi⟩ := List.mem_flatMap.1 hj
  have at' := List.mem_range'_1.1 hi
  have up : Nat.find ex ≤ k + 1 := Nat.find_min' ex (by omega)
  have low : k < Nat.find ex := lt_of_not_ge fun c => by have := mono _ _ c; have := Nat.find_spec ex; omega
  rw [show Nat.find ex - 1 = k by omega]
  simpa using (List.mem_filter.1 hk).2
theorem sum_panel {p : Profile} (hp : Loose p) {a x k i : ℕ} (h : ∀ j, i ∈ sentPlaces p a x j → (panel p a x k).testBit j)
    (φ : ℕ → ℕ) (h0 : φ 0 = 0) (d : ℕ → List ℕ) :
    ∑ j ∈ Finset.range p.n.val, φ (sentAt p a x j (d j) i) = ∑ j ∈ members (panel p a x k), φ (sentAt p a x j (d j) i) := by
  have := hp.sizes
  refine (Finset.sum_subset (fun j hj => Finset.mem_range.2 (member_lt (panel_lt hp ..) hj)) fun j hj out => ?_).symm
  rw [sentAt, lookup_none fun c => out (mem_members.2 ⟨by have := Finset.mem_range.1 hj; omega, h j c⟩), Option.getD_none, h0]
end Cuts
open Cuts

theorem cuts_hold : Cuts := by
  intro g a d v parts e w p hp cut H add i
  have reads := Commit.mapM_range (fun j => readParts p a j parts[j]!) (fun j => ((d j).map (2 ^ 8 * · / q), v j)) (l := List.range p.n.val)
    fun j hj => (H j (List.mem_range.1 hj)).2
  unfold addParts at add
  simp only [] at add
  rw [reads] at add
  have e0 := congrFun (Prod.mk.inj (Except.ok.inj add)).1 i
  obtain ⟨k, hk⟩ := one_panel hp.toTabled (a := 0) (i := i.val) i.isLt a
  obtain ⟨ε, small, near⟩ := Shown.top_digits (members (panel p 0 a k)) (fun j => sentAt p 0 a j (d j) i.val) 8
  rw [← rising_length, length_panel hp (by omega)] at small near
  refine ⟨ε, small, ?_⟩
  have got : ∑ j ∈ Finset.range p.n.val, sentAt p 0 a j ((List.range p.n.val).map fun j => ((d j).map (2 ^ 8 * · / q), v j))[j]!.1 i.val =
      ∑ j ∈ members (panel p 0 a k), 2 ^ 8 * sentAt p 0 a j (d j) i.val / q := by
    rw [← sum_panel hp hk (2 ^ 8 * · / q) (by simp)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range, sentAt_map (by simp)]
  rw [← e0, if_pos cut, got, near, ← Nat.cast_sum, sum_panel hp hk (fun x => x) rfl]

end Refine.Frazil.Honest
