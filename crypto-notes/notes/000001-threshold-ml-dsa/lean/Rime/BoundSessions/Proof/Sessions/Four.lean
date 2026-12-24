import Rime.BoundSessions.Proof.Sessions.Fit
import Rime.Proof.Recorded.Zero
open Common.Hop
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Recorded
variable {ρ : Row} {W : World ρ.n}
namespace Masked
theorem no_H (x : Point ρ W) : Law.Calls askF (H x) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem no_own (u : Use) : Law.Calls askF (own (ρ := ρ) (W := W) u) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem no_pair (j : Fin ρ.n) (u : Use) : Law.Calls askF (pair (ρ := ρ) (W := W) j u) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem one_f (y : Bytes) : Law.Calls askF (fips (ρ := ρ) (W := W) y) 1 := calls_one _
theorem no_offer : Law.Calls askF (offer (ρ := ρ) (W := W)) 0 := no_then (calls_sample _) fun _ => no_H _
theorem no_values (g a u salt) : Law.Calls askF (values (ρ := ρ) (W := W) g a u salt) 0 :=
  no_then (no_H _) fun _ => no_then (no_each fun _ => no_then (no_H _) fun _ => Law.calls_map.2 (no_own _)) fun _ =>
    no_then (no_own _) fun _ => no_then (no_H _) fun _ => calls_pure _
theorem no_share (a S v X k ch) : Law.Calls askF (share (ρ := ρ) (W := W) a S v X k ch) 0 := by
  unfold share
  refine no_then (no_H _) fun _ => no_then (no_own _) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · exact calls_pure _
  refine no_then (no_H _) fun _ => no_then ?_ fun _ => calls_pure _
  exact no_then (no_each fun _ => calls_ite (Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩) (calls_pure _)) fun _ => calls_pure _
theorem no_tags (i : Fin ρ.n) (S : SignerSet (setting ρ W)) (f : Fin ρ.n → ℕ) (lab : Dig) :
    Law.Calls askF (tags (pair (ρ := ρ) (W := W)) i S f lab) 0 := by
  simpa using calls_tags (k := 0) (F := pair) (i := i) (S := S) (fun _ _ _ _ => no_pair _ _) f lab
theorem calls_four (g a room x l) : Law.Calls askF (step (ρ := ρ) (W := W) g a room x l) (16 * ρ.K + 12) := by
  cases x with
  | offer => rw [step]; exact calls_ite (no_then no_offer fun _ => calls_pure _) (calls_pure _)
  | commit u salt S hds =>
    rw [step]
    exact calls_ite (no_then (calls_sample _) fun _ => no_then (no_values ..) fun _ => calls_ite (no_then (no_H _) fun _ => calls_pure _)
      (calls_pure _)) (calls_pure _)
  | reveal u S cms sealed ctx M =>
    rw [step]
    split
    · exact calls_ite (calls_ite (step_le (calls_digest one_f ..) (by omega) fun _ => no_then (no_H _) fun _ =>
        calls_ite (no_then (no_tags ..) fun _ => no_then (no_tags ..) fun _ => calls_pure _) (calls_pure _)) (calls_pure _)) (calls_pure _)
    · exact calls_pure _
  | sign u sd t =>
    rw [step]
    split
    · refine no_then (no_each fun _ => calls_ite (no_H _) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)
      refine no_then (no_tags ..) fun _ => calls_ite ?_ (calls_pure _)
      refine step_le (calls_each fun _ => calls_steer one_f ..) (by omega) fun p => calls_ite ?_ (calls_pure _)
      refine no_then (no_H _) fun _ => no_then (no_each fun m => ?_) fun _ => calls_pure _
      cases p m
      exacts [calls_pure _, no_share ..]
    · exact calls_pure _
end Masked
theorem join_cut {m : ℕ} (hm : m ≤ 56) (b : Block) : Masked.join (b.cut m 80) (b.cut 0 m) = b.cut 0 80 := by
  funext i
  simp only [Masked.join, Block.cut, Nat.zero_add]
  split_ifs with h
  · rfl
  · congr 2; omega
theorem tags : Bound.Tags := fun Q R F K c lab => by
  simp only [Masked.tag, pure_bind, map_pure, Prf.use]
  split_ifs with h h'
  · subst h; exact congrArg _ (join_cut (by omega) _)
  · subst h'; exact congrArg _ (join_cut (by omega) _)
  · rfl
end Rime.BoundSessions
