import Refine.Seed.Witness
import Refine.Seed.Proof.SessionTop

/-! # The premise of the session's game can be met

With the code's ML-KEM and ML-DSA, and lasting keys from lasting_pair expanded by lasting_key (one fixed pair where key
generation fails), the premise Ok of Refine.Seed.Statement.SessionTop holds. The game puts its oracles in place of the
hashes. -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Rust varve Classical Refine.Seed.Session Refine.Seed.Session.Proof
open Refine.Seed.SessionTop (Given Ok)

theorem ok_met (kem : varve_keys.Ext) (hk : @KemReturns kem.toExt) (hs : Streams) (ha : Apart) (big : 2 ^ 63 ≤ Usize.max)
    (st : setup.Setup) (hst : SetupOk st) (Pr : Type) (pt : Pr → F) (hp : ∀ π, pt π ∈ (model st).committee ()) :
    ∃ H : Setup.Calls, @Setup.CallsAre (running kem).toExt H ∧ ∃ G : Given Pr, G.base = H.toSession ∧ G.point = pt ∧
      (∀ s, ∀ y ∈ H.lastingPair s, ∃ v ∈ H.lastingKey y.2, G.lasting s = (y.1, v)) ∧ Ok st G := by
  obtain ⟨⟨H, hc, hl, hC, -⟩, -⟩ := bodies_meet kem hk hs ha
  letI X := (running kem).toExt
  obtain ⟨seed, r, e0, hr⟩ := (pair_some .MlDsa65).imp fun _ h => spec_imp_exists h
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hr
  obtain ⟨y0, hy0⟩ : ∃ y, y ∈ H.lastingPair (key seed) := ⟨(a.1, nats a.2.val), by rw [← post (hc.2.2.2.2.1 seed) e0]; rfl⟩
  obtain ⟨v0, hv0, -⟩ := hC.1 _ _ hy0
  obtain ⟨ext, he⟩ := SessionTop.Proof.ext_exists (running kem).toExt H.toSession hc.1
  refine ⟨H, hc, ⟨H.toSession, fun s => ((H.lastingPair s).bind fun y => (H.lastingKey y.2).map (y.1, ·)).getD (y0.1, v0),
    pt, fun _ _ => 0, fun _ => 0, ext⟩, rfl, rfl, fun s y hy => ?_, big, hst, hl.1, hp, he, fun s => ?_⟩
  · obtain ⟨v, hv, -⟩ := hC.1 _ _ hy
    refine ⟨v, hv, ?_⟩
    simp only [Option.mem_def] at hy hv
    simp [hy, hv]
  · dsimp only
    rcases e : H.lastingPair s with _ | y
    · exact ⟨hl.2.2.2 _ _ hy0, (hl.2.2.1 _ _ hv0).2⟩
    · obtain ⟨v, hv, -⟩ := hC.1 _ _ e
      simp only [Option.mem_def] at hv
      simp only [Option.bind_some, hv, Option.map_some, Option.getD_some]
      exact ⟨hl.2.2.2 _ _ e, (hl.2.2.1 _ _ hv).2⟩

end Refine.Seed.Witness
