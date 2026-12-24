import MoulinMajority.Witness.Bytes.RunLayer
open Common.Hop
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Shared.Games Common MoulinMajority.Approvals
open Common (Game)
open Common.Hop (Seen)
variable {G : Setup} (k : Kit G)

theorem wk_first_gated {L : ℕ} (g : Gt k L) {pk : Party G → Bytes} {z : (game k L).σ}
    (h : (pk, z) ∈ (fixed (fun w => (g (.inr w) : (game k L).V w)) (raise ((game k L).first ()))).support) :
    (pk, (({ pk := pk } : Hosts G), z)) ∈ (fixed g (raise ((flagOr k L).first ()))).support := by
  have e : (flagOr k L).first () = right ((game k L).first ()) >>= fun y =>
      (fun r : ((Party G → Bytes) × Hosts G) × (game k L).σ => (r.1.1, r.1.2, r.2)) <$>
        ((gt k).first y.1).serve ((game k L).inner (gt k).V) y.2 := rfl
  have h₂ : (pk, (({ pk := pk } : Hosts G), z)) ∈ (fixed g (raise (right ((game k L).first ()) >>= fun y =>
      (fun r : ((Party G → Bytes) × Hosts G) × (game k L).σ => (r.1.1, r.1.2, r.2)) <$>
        ((gt k).first y.1).serve ((game k L).inner (gt k).V) y.2))).support := by
    rw [raise_bind, fixed_bind, PMF.mem_support_bind_iff]
    exact ⟨(pk, z), by rw [wk_right]; exact h, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  rw [e]
  exact h₂
theorem whole_first_eq {L : ℕ} : (whole k L).first () = lower ((fun r => (r.1.1, r.1.2, r.2)) <$>
    (raise ((flagOr k L).first ())).serve (logger fun _ => true) []) := rfl
theorem wk_first {L : ℕ} {g : (z : (whole k L).Z) → (whole k L).V z} {pk : Party G → Bytes} {z : (game k L).σ}
    (h : (pk, z) ∈ (fixed (fun w => (g (.inr w) : (game k L).V w)) (raise ((game k L).first ()))).support) :
    ∃ l, (pk, ((({ pk := pk } : Hosts G), z), l)) ∈ (fixed g (raise ((whole k L).first ()))).support ∧
      Tabled g [] l := by
  have h₁ : (pk, (({ pk := pk } : Hosts G), z)) ∈ (fixed g (raise ((flagOr k L).first ()))).support :=
    wk_first_gated k g h
  obtain ⟨l, hl, t⟩ := wk_logged g (fun _ => true) _ _ h₁ []
  refine ⟨l, ?_, t⟩
  rw [whole_first_eq]
  erw [raise_lower, fixed_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hl, rfl⟩
end MoulinMajority.OnBytes.Witness
