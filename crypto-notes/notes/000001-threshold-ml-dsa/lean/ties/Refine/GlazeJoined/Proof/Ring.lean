import Refine.GlazeJoined.Statement.Ring
import Glaze.Proof.Ring
/-! # The places whose proofs a signer tests: the proof -/
namespace Refine.GlazeJoined

theorem covers : Covers := by
  intro n T _ h1 h2
  have val (i : ZMod n) (s : ℕ) (hs : s ≤ n) : (i - s).val = (i.val + n - s) % n := by
    rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have same (i j : ZMod n) : j.val ∈ verified i.val n T ↔ j ∈ _root_.Glaze.before (T - 1) i := by
    simp only [verified, _root_.Glaze.before, List.mem_map, List.mem_range'_1, Finset.mem_image, Finset.mem_Icc]
    refine exists_congr fun s => ⟨fun ⟨a, b⟩ => ⟨by omega, ZMod.val_injective n ?_⟩, fun ⟨a, b⟩ => ⟨by omega, ?_⟩⟩
    · rw [val i s (by omega), b]
    · rw [← b, val i s (by omega)]
  have ring := _root_.Glaze.Proof.ring n (T - 1) (by omega)
  refine ⟨same, fun i => ⟨by simp [verified], fun h => (ring.1 i).2 ((same i i).1 h)⟩, fun C hC j hj => ?_⟩
  by_contra c
  exact ring.2 C (by omega) j ⟨hj, fun i hi => by_contra fun n => c ⟨i, n, (same i j).2 hi⟩⟩

end Refine.GlazeJoined
