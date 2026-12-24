import Refine.RimeWider.Proof.Honest.Records
/-! # Parties that load from one list of seeds -/
noncomputable section
namespace Refine.RimeWider.Honest
open Classical Rust
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (first unpackAt)
open Rime (xorBytes)

theorem plain : Plain := by
  intro φ ρ _ h0 hc
  refine ⟨fun U hU => ?_, fun G hG => ?_⟩
  · rw [Row.holders, if_pos h0] at hU; exact (mem_allSets.1 hU).1
  · unfold Row.groups at hG
    split at hG
    · rename_i c e; exact absurd (hc _ e) (by omega)
    · exact (mem_allSets.1 hG).1
/-- Strings of one length, one after the other, each at its place. -/
theorem part_flatMap {n : ℕ} (f : ℕ → Bytes) (h : ∀ m, (f m).length = n) :
    ∀ (l : List ℕ) {m : ℕ}, m ∈ l → part (l.flatMap f) (n * l.idxOf m) n = f m
  | a :: l, m, hm => by
    by_cases e : a = m
    · subst e; rw [List.idxOf_cons_self, List.flatMap_cons, mul_zero, part, List.drop_zero, List.take_left' (h a)]
    · have hm' : m ∈ l := (List.mem_cons.1 hm).resolve_left (Ne.symm e)
      rw [List.idxOf_cons_ne _ e, List.flatMap_cons, Nat.succ_eq_add_one, mul_add, mul_one, add_comm, part, ← List.drop_drop,
        List.drop_left' (h a)]
      exact part_flatMap f h l hm'
theorem keyOf_congr (φ : Fns) (ρ : Row) {i : ℕ} {G : Parties} (hi : i ∈ G) {s s' : ℕ → Bytes} (h : ∀ m ∈ ρ.held φ i, s m = s' m) :
    keyOf φ ρ s G = keyOf φ ρ s' G := by
  unfold keyOf
  rw [List.flatMap_congr fun m hm => h m ?_]
  have ⟨a, b⟩ := mem_holding.1 hm
  exact mem_holding.2 ⟨a, Finset.singleton_subset_iff.2 (b hi)⟩
theorem agree : Agree := by
  intro φ g seed i a hs h
  have e : ∀ m ∈ g.ρ.held φ i, part ((g.ρ.held φ i).flatMap seed) (32 * (g.ρ.held φ i).idxOf m) 32 = seed m :=
    fun m hm => part_flatMap seed hs _ hm
  simp only [assemble, expanded, bind_assoc, pure_bind] at h
  obtain ⟨x, hx, h⟩ := must_bind.1 h
  obtain ⟨y, hy, h⟩ := must_bind.1 h
  obtain ⟨-, h⟩ := need_bind.1 h
  cases h
  refine ⟨rfl, rfl, fun m hm => ?_, fun n hn => ?_, fun j hj => ?_⟩
  · rw [← e m hm]; exact every_some hx m hm
  · have := every_some hy n hn
    unfold noise at this ⊢
    rwa [keyOf_congr φ g.ρ (Finset.singleton_subset_iff.1 (mem_holding.1 hn).2) e] at this
  · exact (if_neg hj).trans (keyOf_congr φ g.ρ (by simp) e)
end Refine.RimeWider.Honest
