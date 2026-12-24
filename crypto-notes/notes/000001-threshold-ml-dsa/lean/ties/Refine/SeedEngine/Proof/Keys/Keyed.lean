import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Statement.Keyed
/-! # Keys that serve draws and bundles -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine.Proof

theorem covers_le (t : keys.Terms) (h : t.n.val ≤ 31) : (covers t).length ≤ 2 ^ 31 :=
  (List.length_filter_le ..).trans (by rw [List.length_range]; exact Nat.pow_le_pow_right (by norm_num) h)
theorem Fit.keyed {k : keys.Keys} (h : Fit k) : Keyed k :=
  ⟨h.valid, h.me, h.seeds, ⟨by rw [← nats_length, h.sets, sets_length _ _ _ h.valid.2.2.1 h.me]; exact h.valid.2.2.2.1,
    fun U hU => (mem_sets.1 (h.sets ▸ hU)).1⟩, h.covers,
    by rw [← nats_length, h.crews]; exact (List.length_filter_le ..).trans (covers_le _ h.valid.2.2.1)⟩
instance {k : keys.Keys} : Coe (Fit k) (Keyed k) := ⟨Fit.keyed⟩
theorem Either.keyed {k : keys.Keys} (h : Either k) : Keyed k := { h.fit.keyed with }
instance {k : keys.Keys} : Coe (Either k) (Keyed k) := ⟨Either.keyed⟩
theorem Proof.keysServe_holds : KeysServe := ⟨fun _ => Either.keyed, fun F k h hF => by
  obtain ⟨v, n, -⟩ := h.serves
  refine ⟨v, h.me, h.seeds, ⟨?_, fun U hU => ?_⟩, h.covers, ?_⟩
  · rw [← nats_length, h.sets]
    exact (List.length_filter_le ..).trans (by simpa [Kin.setsOn] using hF)
  · rw [h.sets] at hU
    rw [n]
    exact ((h.kin F rfl).rising.2 U (List.mem_of_mem_filter hU)).1
  · rw [← nats_length, h.crews]
    refine (List.length_filter_le ..).trans ?_
    simp only [Kin.crewsOn]
    split
    · exact covers_le _ v.2.2.1
    · simp⟩

end Refine.SeedEngine
