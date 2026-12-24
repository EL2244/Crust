-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPass`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassHand
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassMake
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {s : State G} {Γ : Ghost G} {w : World G} {ds : List (Due G)}

theorem based_of_rec (hG : G.Ok) (good : Good s Γ g w ds) {x} (hx : x ∈ s.stored) : (drew s x.2.1.keyNo 0).isSome := by
  obtain ⟨-, C, hC, made, y, -, d, h⟩ := anchor hG good.well _ x hx rfl
  have ok := (crowd_facts good.well.tidy hC).1
  have lt : C.lag 5 < C.at d := by rw [h.last, lag_succ (k := 5) (by decide)]; exact Nat.lt_succ_self _
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (honest_testers hG ok h.plain))
  obtain ⟨τ, hτ, -, e⟩ := h.reached.vouched _ lt j (echo_lag ok h.plain (k := 5) (by decide) ▸ hj)
  have := good.noted.based C hC h.plain (good.noted.sent C hC h.plain τ hτ 5 (by decide) ⟨e ▸ h.reached.under.upto _, e ▸ Crowd.at_upto lt.le⟩)
  obtain ⟨ρ, m⟩ := made.make
  rwa [Crowd.keyNo, m, made.of] at this
theorem passes (firsts : Firsts) (kept : Kept') : Passes := by
  intro G g aim s Γ w₀ w ds a κ I Φ Φ' c hG aims good ps same hn sd ds' add h
  refine passes_at firsts kept hG good ps same hn sd ?_ h
  obtain ⟨pays, rid, -, -, fit⟩ := pass_facts firsts hG good ps hn
  have ok : a.transcript.task.Ok := pays.ok
  have nz := good.length same ▸ good.unnoted
  rcases ht : a.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · rw [aims.1 w a κ (by rw [ht]; exact Bool.false_ne_true)]
    exact couples_make hG ok ht nz (fit sd (by rw [ht]; rfl))
  · exact couples_batch ht _
  · rw [aims.1 w a κ (by rw [ht]; exact Bool.false_ne_true)]
    refine couples_hand hG ok ht nz (rid.trans ps.run.2.2.symm) ?_
    have W := (pass_ready kept hG good ps same hn sd 0 0).well
    have ct : (fresh w (w.due a κ s) (w.added a κ 0 0)).t = .reshare S key ρ := by rw [fresh_t, ht]; rfl
    obtain ⟨i, hi⟩ := honest_nonempty hG (ct.symm ▸ ht ▸ ok : (fresh w (w.due a κ s) (w.added a κ 0 0)).t.Ok)
    obtain ⟨y, hy, -⟩ := (holds_key W (good.fresh_mem same) (.inr ⟨ρ, ct⟩)).2.2 i hi
    exact based_of_rec hG good hy
end MoulinHelped.Adaptive.Tags
