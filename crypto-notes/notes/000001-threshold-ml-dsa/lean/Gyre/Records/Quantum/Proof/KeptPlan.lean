import Gyre.Records.Quantum.Proof.Walk
import Gyre.Reshare.Proof.Program
import Gyre.Engine.Proof.Safe
/-! # Where a process stands in its program, and what a newcomer reads -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_mono leaves_bind_all)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- Only a key generation stores a share at the end of its program. -/
theorem store_keygen {x : Proc p π} {v note k o rho t s1} (h : (place Γ H E x).1 = .show v note k) (hs : k o = .store rho t s1) :
    ∃ n, x.duty.job = .keygen n := by
  unfold place at h
  split at h
  · rename_i V b _ _
    unfold Proc.plan at h
    generalize x.duty.rows b.M * _ = n at h
    generalize tape _ _ _ = τ at h
    have no (s : (program Γ H E n x.s1 τ x.duty.kind).Safe (fun _ => False) false) : False := by
      have := s.run V.rest
      rw [h] at this
      exact (this o).1 ⟨_, _, _, hs⟩
    rcases hj : x.duty.job with _ | ⟨name, w, B⟩ | name
    · exact ⟨_, rfl⟩
    · refine (no ?_).elim
      simp only [hj, Duty.kind, program]
      split
      · exact Engine.safe_sign (S := Fq) ..
      · trivial
    · refine (no ?_).elim
      simp only [hj, Duty.kind, program]
      split <;> trivial
  · cases h
/-- A resharing sends its last vector once. -/
theorem tell_once {x : Proc p π} {a n v k} (hj : x.duty.job = .reshare a n) (h : (place Γ H E x).1 = .tell v k) : ¬ Told x := by
  rintro ⟨W, hW, t⟩
  unfold place at h
  split at h
  · rename_i V b hV _
    cases hV.symm.trans hW
    simp only [Proc.plan, Duty.kind, hj, Reshare.program_reshare] at h
    split at h
    · rcases Reshare.moveRest_run (S := Fq) _ W.rest with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, e⟩
      · rw [e] at t; cases t
      · rw [e] at t; simp at t
      · rw [e] at t; simp at t
      · rw [e] at h; cases h
    · rw [Plan.stop_run] at h; cases h
  · cases h
/-- A pick that succeeds in a fit committee has an honest giver. -/
theorem pick_giver {c : Committee p} (fit : c.Fit) {J : Finset (Party p)} (hJ : J ⊆ c.members) {v x} (h : pick c J v = some x) :
    ∃ i ∈ J, i ∉ p.C := by
  by_contra no
  push Not at no
  have := (card_le_card fun i hi => mem_inter.2 ⟨no i hi, hJ hi⟩).trans fit
  obtain ⟨G, hG, -⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨a, b⟩ := mem_powersetCard.1 (mem_filter.1 (mem_toList.1 (List.mem_of_head? hG))).1
  have := card_le_card a
  omega
theorem byNumber_member {β : Type} [Zero β] {c : Committee p} (ok : c.Ok) (v : Party p → β) {l} (hl : l ∈ c.members) :
    byNumber c v (num c l) = v l := by
  unfold byNumber
  rcases e : (List.finRange p.N).find? fun i => i ∈ c.members ∧ num c i = num c l with _ | i
  · simpa [hl] using List.find?_eq_none.1 e l (List.mem_finRange _)
  · have : i ∈ c.members ∧ num c i = num c l := by simpa using List.find?_some e
    rw [ok.2.2.2.2.1 this.1 hl (ZMod.val_injective _ this.2)]; rfl
end Gyre.Records.Typed.Lifted
