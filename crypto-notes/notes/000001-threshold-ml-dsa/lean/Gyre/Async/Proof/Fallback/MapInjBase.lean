import Gyre.Async.Proof.Fallback.Veil
import Gyre.Async.Proof.Signing.Run
open Common
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]

section View
variable {p : Setup L} {σ σ₂ : State ℕ (V L)}
theorem mem_view {x : Proc ℕ (V L)} : x ∈ (p.blank₂ σ).procs ↔
    ∃ z ∈ σ.procs, x = { z with mem := z.mem.map fun y => bare (p.veilFact z y) } := by
  simp only [Setup.blank₂, blank, List.map_map, List.mem_map, Function.comp_def]
  exact exists_congr fun z => and_congr_right fun _ => eq_comm
theorem had_view {y : Fact ℕ (V L)} : (p.blank₂ σ).Had y ↔ ∃ x ∈ σ.procs, ∃ z ∈ x.mem, bare (p.veilFact x z) = y := by
  constructor
  · rintro ⟨w, hw, hy⟩
    obtain ⟨x, hx, rfl⟩ := mem_view.1 hw
    exact ⟨x, hx, List.mem_map.1 hy⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨_, mem_view.2 ⟨x, hx, rfl⟩, List.mem_map.2 hz⟩
def Shown : Fact ℕ (V L) → Prop
  | .held _ | .used .. | .digestHeld _ | .dealt .. => True
  | _ => False
theorem view_shown {x : Proc ℕ (V L)} {y z : Fact ℕ (V L)} (h : Shown y) : bare (p.veilFact x z) = y ↔ z = y := by
  constructor
  · rintro rfl
    cases z <;> first | rfl | exact h.elim
  · rintro rfl
    cases z <;> first | rfl | exact h.elim
theorem had_shown {y : Fact ℕ (V L)} (h : Shown y) : (p.blank₂ σ).Had y ↔ σ.Had y := by
  simp only [had_view, view_shown h, exists_eq_right]
  rfl
theorem had_proved {s st r j pf} : (p.blank₂ σ).Had (.proved s st r j pf) ↔
    ∃ pf', σ.Had (.proved s st r j pf') ∧ pf = p.veil s j pf' := by
  rw [had_view]
  constructor
  · rintro ⟨x, hx, z, hz, e⟩
    cases z <;> simp only [Setup.veilFact, bare, reduceCtorEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Fact.proved.inj e
    exact ⟨_, ⟨x, hx, hz⟩, rfl⟩
  · rintro ⟨pf', ⟨x, hx, hz⟩, rfl⟩
    exact ⟨x, hx, _, hz, rfl⟩
theorem had_held {s st r j pf} : (p.blank₂ σ).Had (.proofHeld s st r j pf) ↔
    ∃ pf', σ.Had (.proofHeld s st r j pf') ∧ pf = p.veil s j pf' := by
  rw [had_view]
  constructor
  · rintro ⟨x, hx, z, hz, e⟩
    cases z <;> simp only [Setup.veilFact, bare, reduceCtorEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Fact.proofHeld.inj e
    exact ⟨_, ⟨x, hx, hz⟩, rfl⟩
  · rintro ⟨pf', ⟨x, hx, hz⟩, rfl⟩
    exact ⟨x, hx, _, hz, rfl⟩
theorem dealtBy_view {s i ks H} : DealtBy (p.blank₂ σ) s i ks H ↔ DealtBy σ s i ks H := by
  constructor
  · rintro ⟨w, hw, ⟨sh, hj⟩, hd⟩
    obtain ⟨x, hx, rfl⟩ := mem_view.1 hw
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hj
    obtain ⟨z', hz', e'⟩ := List.mem_map.1 hd
    refine ⟨x, hx, ?_, (view_shown (y := .dealt s ks H) trivial).1 e' ▸ hz'⟩
    cases z <;> simp only [Setup.veilFact, bare, reduceCtorEq] at e
    obtain ⟨rfl, rfl, -⟩ := Fact.joined.inj e
    exact ⟨_, hz⟩
  · rintro ⟨x, hx, ⟨sh, hj⟩, hd⟩
    exact ⟨_, mem_view.2 ⟨x, hx, rfl⟩, ⟨[], List.mem_map.2 ⟨_, hj, rfl⟩⟩, List.mem_map.2 ⟨_, hd, rfl⟩⟩
def NoHashes (σ : State ℕ (V L)) : Prop :=
  ∀ s st j pf, σ.Had (.proved s st 1 j pf) ∨ σ.Had (.proofHeld s st 1 j pf) → pf.hashes = []
theorem veil_bare {s j} {pf : Proof ℕ (V L)} (h : pf.hashes = []) : p.veil s j pf = pf := by
  obtain ⟨dg, hs, ts, ms⟩ := pf
  obtain rfl : hs = [] := h
  rfl
theorem NoHashes.view (h : NoHashes σ) {s st j pf} :
    ((p.blank₂ σ).Had (.proved s st 1 j pf) ∨ (p.blank₂ σ).Had (.proofHeld s st 1 j pf)) ↔
      (σ.Had (.proved s st 1 j pf) ∨ σ.Had (.proofHeld s st 1 j pf)) := by
  rw [had_proved, had_held]
  constructor
  · rintro (⟨pf', k, rfl⟩ | ⟨pf', k, rfl⟩)
    · rw [veil_bare (h _ _ _ _ (.inl k))]; exact .inl k
    · rw [veil_bare (h _ _ _ _ (.inr k))]; exact .inr k
  · rintro (k | k)
    · exact .inl ⟨pf, k, (veil_bare (h _ _ _ _ (.inl k))).symm⟩
    · exact .inr ⟨pf, k, (veil_bare (h _ _ _ _ (.inr k))).symm⟩
end View

end Gyre.Async.Fallback
