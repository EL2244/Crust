import Block.Statement.Tossed
import MoulinUnaided.Proof.EngineWire.TossBase
/-! # What a call of the ideal toss changes -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open MoulinUnaided.EngineWire
set_option linter.unusedSectionVars false
open Tosses
variable {P : Plan} {z : State P} {s : P.S} {j : P.Id} {k : P.κ}

theorem hash_keeps {x : Hash P} {y} (hy : y ∈ (Tosses.hash x z).support) : y.2.vowed = z.vowed ∧ y.2.done = z.done := by
  cases x <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy <;> exact ⟨rfl, rfl⟩
theorem commit_new (h : z.vowed (s, j) = none) {y} (hy : y ∈ (host false (.commit s j) z).support) :
    y.2.done = z.done ∧ (∀ x, x ≠ (s, j) → y.2.vowed x = z.vowed x) ∧ ∃ o, y.2.vowed (s, j) = some (y.1, o) ∧ (o = none ↔ j ∈ P.late s) := by
  simp only [host, h] at hy
  by_cases c : j ∈ P.late s
  swap
  · rw [if_pos (.inr c)] at hy
    obtain ⟨x, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨r, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨(hash_keeps hw).2, fun x e => update_of_ne e .., some r, update_self .., by simpa using c⟩
  · rw [if_neg (by simpa using c)] at hy
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨rfl, fun x e => update_of_ne e .., none, update_self .., by simpa using c⟩
theorem reveal_again {c r} (h : z.vowed (s, j) = some (c, some r)) : host false (.reveal s j k) z = .pure (r, z) := by
  simp only [host, h]
theorem reveal_late {c} (h : z.vowed (s, j) = some (c, none)) :
    host false (.reveal s j k) z = P.μ.bind fun v => P.ν.bind fun u => opening s j k c v u z := by
  simp only [host, h]
theorem opening_facts {c v u y} (hy : y ∈ (opening s j k c v u z).support) (one : ∀ i ∈ P.late s, i = j) (own : P.list s k j = c) :
    (∀ x, x ≠ (s, j) → y.2.vowed x = z.vowed x) ∧ (∀ x, x ≠ s → y.2.done x = z.done x) ∧ ∃ w, y.2.done s = some (k, v, w) := by
  rw [opening_eq] at hy
  obtain ⟨r, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨pad, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have last : Last (z.opens s j k c r pad) s k := fun i hi => by
    obtain rfl := one i hi
    exact ⟨update_self .., by rw [own, show (z.opens s i k c r pad).vowed (s, i) = some (c, some r) from update_self ..]; rfl⟩
  simp only [if_pos last]
  exact ⟨fun x e => update_of_ne e .., fun x e => update_of_ne e .., _, update_self ..⟩
theorem read_facts {r y} (hy : y ∈ (host false (.read s k r) z).support) :
    y.2.vowed = z.vowed ∧ y.2.done = z.done ∧ ∀ v w, z.done s = some (k, v) → y.1 = some w → w = v := by
  simp only [host] at hy
  obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  have e := (mem_total ha).1
  have e1 : a.2.vowed = z.vowed := by rw [e]
  have e2 : a.2.done = z.done := by rw [e]
  have ex {m y} (hy : y ∈ (expand s m a.2).support) : y.2.vowed = z.vowed ∧ y.2.done = z.done := by
    have := (mem_expand hy).1
    exact ⟨by rw [this]; exact e1, by rw [this]; exact e2⟩
  split at hy
  · cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨e1, e2, nofun⟩
  · rename_i d
    split_ifs at hy with c
    · cases (PMF.mem_support_pure_iff ..).1 hy
      refine ⟨e1, e2, fun v w h h' => ?_⟩
      rw [e2, h] at d; cases d; cases h'; rfl
    · refine ⟨(ex hy).1, (ex hy).2, fun v w h _ => ?_⟩
      rw [e2, h] at d; cases d; exact absurd rfl c
  · rename_i d
    refine ⟨(ex hy).1, (ex hy).2, fun v w h _ => ?_⟩
    rw [e2, h] at d; cases d
end Block.Tossed
