import Common.Threshold.Refused.Lists.Statement
import Common.Threshold.Refused.Proof.Marks
import Common.Threshold.Witness.Main
import Common.Threshold.Witness.Abort
/-! # Lists and votes meet the condition on refused commands -/
noncomputable section
namespace Common.Threshold.Refused.Lists.Proof
open Common Common.Threshold.Witness
theorem list : ListUnforgeable := fun Q R N Γ _ code C A i d =>
  have never : (Witness.list (Γ := Γ) code).NeverReshares none := fun _ _ _ _ _ _ _ => rfl
  ⟨⟨never, plain_foretold never (fun _ _ _ _ => id) (fun _ _ => id) C⟩,
    fun g => (plain_exact never (fun _ _ _ _ => id) (fun _ _ => id) ..).trans_le (list_meets_highest_level Q R N Γ code g C _ i d),
    fun _ ν => (plain_exact never (fun _ _ _ _ => id) (fun _ _ => id) ..).trans_le
      (list_meets_highest_level_random Q R N Γ code ν C _ i d)⟩
theorem votes : VotesUnforgeable := fun Q R N Γ _ code π C A i d rule a =>
  have never : (Witness.votes code π).NeverReshares none := fun _ _ _ _ _ _ _ => rfl
  have h := (votes_meet_level_one Q R N Γ code π C (((ruled rule).sieve { no := none } C).run A) i d).2 rule
  ⟨⟨never, plain_foretold never a (fun _ _ => id) C⟩,
    fun g => (plain_exact (M := ruled rule) never a (fun _ _ => id) ..).trans_le (h.1 g),
    fun c ν => (plain_exact (M := ruled rule) never a (fun _ _ => id) ..).trans_le (h.2 c ν)⟩
section
open Classical Finset Function Common.Threshold.Refused.Proof
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (W : Wire S) (w : Log S)
theorem sent_voided : W.sent w.voided = W.sent w := by
  funext i r; simp only [Wire.sent, Log.voided, List.flatMap_map]; congr 1; funext e; cases e <;> rfl
theorem got_voided : w.voided.got = w.got := by
  funext i r; simp only [Log.got, Log.voided, List.filterMap_map]; congr 1; funext e
  rcases e with ⟨j, n, (_ | _ | _ | _ | _) | _, o, l⟩ | j <;> rfl
theorem started_any (i r) : (∃ t, w.voided.Started i r t) ↔ ∃ t, w.Started i r t := by
  have := unstarted_voided (w := w) (i := i) (run := r)
  rw [← not_iff_not]; simpa only [not_exists] using this
theorem relays_voided (i r y) : W.Relays w.voided i r y ↔ W.Relays w i r y := by
  simp only [Wire.Relays, started_any, sent_voided, got_voided, corrupt_voided, Log.Clean, party_voided]
variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Ballot N → Bytes) (π : Policy N Γ)
/-- The swap serves the votes on the relay. -/
theorem vote_deaf : (voteModel code π).Deaf where
  step i run x := by rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
  allows w i run x := by
    refine and_congr ?_ ?_
    · rcases x with (_ | _ | _ | _ | _) | _ <;> simp [voteRules, voided]
    · rcases x with (_ | _ | _ | _ | _) | _ <;> simp [voided, relays_voided]
  corruptible _ _ := Iff.rfl
end
theorem relay : VotesOnRelay := fun Q R N Γ _ code π C A i d =>
  have h := (votes_meet_level_one Q R N Γ code π C ((Witness.votes code π).swap.run A) i d).2 (voteModel code π).allows
  ⟨vote_deaf code π, fun g => (swap_exact _ _ _ _ _ _ (vote_deaf code π) ..).trans_le (h.1 g),
    fun c ν => (swap_exact _ _ _ _ _ _ (vote_deaf code π) ..).trans_le (h.2 c ν)⟩
end Common.Threshold.Refused.Lists.Proof
