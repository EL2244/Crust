import Aggregate.Flat.Proof.Bool
import Aggregate.Flat.Proof.Frame
import Aggregate.Flat.Proof.Link
import Aggregate.Flat.Proof.Ring
import Aggregate.Flat.Proof.Slot
import Aggregate.Main

/-! # Flat Moraine with no digest: the theorems -/

set_option exponentiation.threshold 300

noncomputable section
namespace Aggregate.Flat
open Aggregate.Iop.Fields (K)
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Reader Aggregate.Form

theorem Proof.shaped : Shaped := fun P h => by
  refine ⟨follows_ring P, Link.follows_link h, follows_boolean P, ?_, ?_⟩
  · rw [Pub.steps, List.append_assoc, List.append_assoc]
    exact follows_bind (fun o => follows_bind (fun l => follows_bind (follows_switch P) (follows_boolean P l))
      (Link.follows_link h o)) (follows_ring P)
  · obtain ⟨n, r, s, A, t, mu⟩ := P
    have : ∀ x ∈ [(6, 5), (8, 6), (10, 7), (10, 6)], (⟨x.1, x.2, 0, 0, 0, 0⟩ : Pub).grinds.length =
      rounds (⟨x.1, x.2, 0, 0, 0, 0⟩ : Pub).steps := by decide +kernel
    exact this _ h.1
theorem Proof.frontSound : FrontSound := front_sound ring_sound Link.link_sound booleanSound

theorem Proof.decoded : Decoded := fun x hx l hl => (radius x hx l hl).2

theorem Proof.extracts : Extracts := by
  have h := bounds shaped frontSound meaning
  refine ⟨fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [error, nums]; ring)), ?_⟩
  intro i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell (Outer.Named Srt (Fin 8 → Word)))) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@h.2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [quantumError, nums, div_eq_mul_inv]

theorem faithful (b) : (form b).Faithful := by
  intro T s lists (x : Claim) sig e _ (hr : x.Holds sig) he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have := Nat.sInf_mem (s := {j | j ∈ x.signers ∧ (x.key j, x.message j) = (x.key i, x.message i)})
    ⟨i, (mem_sort _).1 hi, rfl⟩
  refine ⟨mem_singleton_self _, le_rfl, fun _ => _, rfl, ?_⟩
  have h := hr _ this.1
  rw [(Prod.mk.inj this.2).1, (Prod.mk.inj this.2).2] at h
  exact h

theorem Proof.bound : ClassicalBound := fun b U A n hA =>
  (flat _ U _ A.machine (faithful b)).trans (add_le_add_left (extraction _ _ _ _ U A n error extracts.1 hA) _)
theorem Proof.quantumBound : QuantumBound := fun b _ i g _ _ _ A q d n a e ha he hA =>
  Quantum.flat_claim A _ _ q d n (faithful b) (@extracts.2 i g a e ha he) hA

end Aggregate.Flat
