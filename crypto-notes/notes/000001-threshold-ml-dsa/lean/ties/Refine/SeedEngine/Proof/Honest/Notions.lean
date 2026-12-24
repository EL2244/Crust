import Refine.SeedEngine.Proof.Honest.Curve
/-! # Stores are typed, and curves are the sharings of the model -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit

theorem _root_.Refine.SeedEngine.Batch.IsVec.fills {m planes count : ℕ} {ring : Ring} {d v} (h : IsVec m planes ring count d v)
    (hr : PlainRing ring) (t : v.There) : v.Fills m planes ring count := by
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨a, -, e, p⟩ := h.bit t
    rw [e]
    refine ⟨p.length, .inr ⟨rfl, fun y hy => ?_⟩⟩
    rw [p.2.2] at hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨_, Nat.ofBits_lt_two_pow _, (sum_inE m planes _).symm⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.residue t; exact ⟨by simpa using e, rfl⟩
  · obtain ⟨a, -, rfl, e⟩ := h.k t; exact ⟨by simpa [elsK] using e, .inl rfl⟩
  · obtain ⟨a, -, rfl, e, -⟩ := h.f t; exact ⟨by simpa [elsF] using e, rfl⟩

theorem _root_.Refine.SeedEngine.Batch.Stands.typed {P s x} (h : Stands P s x) (F : OnFields P) : Typed P x :=
  ⟨fun _ hw => (h.point hw).fills (F.node_ring hw), fun _ hw => (h.value hw).fills (F.node_ring hw),
    fun _ hp => (h.publics.at hp (F.no_picks hp)).fills (F.publicsF _ hp).1, fun _ hp => (h.hand hp).fills (F.step_ring hp)⟩

theorem notions_holds : Notions := by
  refine ⟨fun _ _ _ F h => h.typed F, fun n hn R _ π x hx a S hS d y v => ?_⟩
  refine exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · rw [hx]
    exact h j (mem_members.2 ⟨by omega, by simpa [among] using hj⟩)
  · have := h ⟨j, lt_of_member hS hj⟩ (by simpa [among] using (mem_members.1 hj).2)
    rwa [hx] at this

end Refine.SeedEngine.Batch.Proof
