import Aggregate.Outer.Proof.Reader.WitLevels

namespace Aggregate.Reader.Mod.Wit
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Reader.Wit
open Aggregate.Iop.Fields (K E2 E4)

def ly16 : Layout := ⟨20, 6, 0, 136, 1, 14, 8, 360448⟩

def words16 : ℕ := 1 + (4 + (20 + (words3 ly16 + (words6 ly16 + 1674))))

theorem ends16 (S : Sys K E2 E4) (h1 : S.ly = ly16) (h2 : S.gm = 401) :
    Ends (nonceBits ly16 kd17) (Ref.afterStatement S kd17 42) words16 (nonceBits ly16 kd17) := by
  unfold Ref.afterStatement
  rw [h1]
  refine Ends.bind _ _ (z_recv _) (fun _ _ => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ _ (z_recv _) (fun root hr => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ _ z_points (fun pt _ => ?_) (Nat.zero_add _).symm (Nat.zero_add _).symm
  refine Ends.bind _ _ (z_recv _) (fun hv hh => ?_) rfl (Nat.zero_add _).symm
  refine Ends.bind _ (nonceBits ly16 kd17 - bits3 ly16) (z_step3 ly16 (by decide +kernel) (by decide +kernel))
    (fun o ho => ?_) rfl (by decide +kernel)
  rw [show o.2 = 0 from ho]
  have h6 := z_steps456 S o.1 (by rw [h1]; decide +kernel) (by rw [h1]; decide) (by rw [h2]; decide)
    (by rw [h1]; decide) (by rw [h1]; decide)
  rw [h1, h2] at h6
  refine Ends.bind 1674 (nonceBits ly16 kd17 - bits3 ly16 - bits6 ly16 401) h6 (fun c hc => ?_) rfl (by decide +kernel)
  rw [hr, hh, points_zero]
  refine Ends.bind (P := fun _ => True) 0 0 ?_ (fun _ _ => ends_finish _) (Nat.add_zero _).symm
    (Nat.add_zero _).symm
  exact Z.bind _ _ (z_nextLevel 42 0 20 ⟨6, 11, 411, 21, 772707, 538⟩ _ (by unfold Fine; decide) hc rfl)
    (fun x hx => hx.1 ▸ z_lastLevel 42 c.2 1 14 ⟨5, 15, 86, 16, 93175, 63839⟩ x.2 (by unfold Fine; decide)
      hx.2.1 hx.2.2) (by decide +kernel) (by decide +kernel)

end Aggregate.Reader.Mod.Wit
