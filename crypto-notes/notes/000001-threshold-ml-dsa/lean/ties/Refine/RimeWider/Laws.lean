import Refine.RimeWider.Statement.Bodies
import Refine.RimeWider.Proof.Bodies.Sets
import Refine.RimeWider.Proof.Honest.Agree
import Fips204.Proof.Permutes
import Fips204.Witness.Keccak
/-! # The streams of SHAKE256 fill the sets of each family

The output of SHAKE256 repeats, so a stream whose first block names g parties names them again after each place. The kernel reads the
first block of each of the four streams. -/
noncomputable section
namespace Refine.RimeWider.Laws
open Finset Fips204 Body

theorem filled {x : AllLive.Tie.Stream} {P N g : ℕ} (p : 0 < P) (h : Function.Periodic x P) (b : g ≤ #(named x N 0 136)) (m) :
    ∀ S ∈ drawSets x N g m, #S = g := by
  have ends (a) : #(named x N a (sInf {b | g ≤ #(named x N a b)})) = g := by
    have some : g ≤ #(named x N a (136 + a * P)) := b.trans <| card_le_card fun i hi => by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hi
      rw [mem_filter, mem_Ico] at hq
      have e : x (q + a * P) = x q := h.nat_mul a q
      have := Nat.le_mul_of_pos_right a p
      exact mem_image.2 ⟨q + a * P, mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, e ▸ hq.2⟩, by rw [e]⟩
    refine le_antisymm ?_ (Nat.sInf_mem (s := {b | g ≤ #(named x N a b)}) ⟨_, some⟩)
    rcases e : sInf {b | g ≤ #(named x N a b)} with _ | c
    · simp [named]
    have less : ¬ g ≤ #(named x N a c) := Nat.notMem_of_lt_sInf (s := {b | g ≤ #(named x N a b)}) (by omega)
    by_cases l : a ≤ c
    · rw [named_succ x N a l]
      split_ifs
      · exact (card_insert_le ..).trans (by omega)
      · omega
    · simp [named, Ico_eq_empty_of_le (show c + 1 ≤ a by omega)]
  intro S hS
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hS
  exact ends _
/-- The first block of SHAKE256 on `head` names `g` of `N` parties. -/
def Names (head : Common.Bytes) (N g : ℕ) : Bool := Twin.now (Twin.stream 136 0x1F head 1) fun s =>
  g ≤ #(((Ico 0 136).filter fun p => s / 256 ^ p % 256 < 256 - 256 % N).image fun p => s / 256 ^ p % 256 % N + 1)
theorem drawn {head N g} (h : Names head N g = true) (m) : ∀ S ∈ drawSets (Keccak.shake256 head) N g m, #S = g := by
  obtain ⟨P, p, r⟩ := Keccak.sponge_periodic 136 0x1F head (by omega)
  have e (i) (hi : i ∈ Ico 0 136) : (Keccak.sponge 136 0x1F head i).val = _ :=
    Twin.sponge_eq 136 (by omega) _ (by decide) head 1 i (by simpa using hi)
  rewrite [Keccak.shake256_form]
  refine filled p r ((of_decide_eq_true ((Twin.now_eq ..).symm.trans h)).trans_eq (congrArg _ ?_)) m
  rw [named, filter_congr fun i hi => by rw [← e i hi]]
  exact image_congr fun i hi => by rw [e i (mem_filter.1 hi).1]

/-- At SHAKE256 the sets of each of the nine rows, with the mark or without, have their sizes. -/
theorem fills (φ : Fns) (h : φ.shake = Keccak.shake256) : (∀ ρ ∈ rows, Fills φ ρ) ∧ ∀ b, Served φ b := by
  have some (ρ) (m : ρ ∈ nine) : Fills φ ρ := by
    have plain := Honest.plain φ ρ (List.mem_append_left _ m)
    simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at m
    have all (N k) (S) (m : S ∈ allSets N k) : #S = k := (mem_allSets.1 m).1
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 4 exact plain rfl nofun
    · exact ⟨by rw [Row.holders, if_neg (by decide), h]; exact drawn (by decide +kernel) _, all _ _⟩
    · exact ⟨all _ _, all _ _⟩
    all_goals exact ⟨all _ _, by unfold Row.groups; rw [h]; exact drawn (by decide +kernel) _⟩
  refine ⟨fun ρ m => (List.mem_append.1 m).elim (some ρ) fun m => ?_, fun b ρ m => some ρ (List.mem_of_find?_eq_some m)⟩
  obtain ⟨σ, m', rfl⟩ := List.mem_map.1 m
  exact some σ m'
end Refine.RimeWider.Laws
