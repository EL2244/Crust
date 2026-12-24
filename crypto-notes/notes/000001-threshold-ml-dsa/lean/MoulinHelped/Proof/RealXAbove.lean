import MoulinHelped.Proof.RealXSteps
noncomputable section
namespace MoulinHelped.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Byte MoulinHelped.Linking MoulinHelped.Linking.Count
open Common (Layer Game Nothing onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}
variable (k : Kit G) (last : α → State G → X Bool)

abbrev lowC := (vault (G := G) false (Party G → Bytes) α).comp (core last)

theorem core_moves (y : StepCall G ⊕ SecretCall G) (t : (core last).σ) :
    Law.Calls (onBelow fun m => !Sec.isOra m) ((core last).host y t) 1 := by
  rcases y with b | x
  · exact Law.calls_mono (Linking.Count.calls_side _ _) (Nat.zero_le _)
  · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem lowC_moves (y : Vault G) (t : (lowC last).σ) :
    Law.Calls (onBelow fun m => !Sec.isOra m) ((lowC last).host y t) (Count.weight y) := by
  refine Law.calls_map.2 (Law.calls_iff.2 (spends_serve_inner (core last) _ (fun _ => 1) (core_moves last) t.2 (P := fun _ => True) ?_))
  have h := wspends_of_calls 1 (vault_calls (c := fun _ => true) false y)
  rw [Nat.one_mul] at h
  exact wspends_map _ (wspends_via (fun _ => 1) h)
theorem above_moves (hk : k.Ok) :
    (above k last).Steps isOra (onBelow fun m => !Sec.isOra m) (fun s => Count.Inv s.1) (2 ^ 30) := by
  refine ⟨fun i => ?_, fun x s o i => Law.spends_map.2 ?_, fun a s _ => ?_⟩
  · exact fun _ m => nomatch m
  · refine spends_serve_inner (lowC last) _ Count.weight (lowC_moves last) s.2
      (wspends_via Count.weight ((answer_costs hk.1 x o s.1 i).weigh _ 1 1 (2 ^ 16) (fun v o => ?_) (fun v _ e => ?_)
        (fun v l e h => ?_) (by norm_num)))
    · cases v <;> first | exact le_rfl | cases o
    · cases v <;> first | exact le_rfl | cases e
    · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
      cases v <;> cases e <;> simp only [Count.weight, List.length_append] at h1 ⊢ <;> omega
  · exact Law.calls_mono (calls_right (calls_right (Linking.Count.calls_side _ _))) (Nat.zero_le _)
end MoulinHelped.ByteMove
