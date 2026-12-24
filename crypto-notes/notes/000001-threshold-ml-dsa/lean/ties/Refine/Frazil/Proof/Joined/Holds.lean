import Refine.Frazil.Proof.Joined.Engine
import Refine.SeedEngine.Proof.Name
import Refine.SeedEngine.Proof.Program
import Refine.SeedEngine.Proof.Program.Closed.Passes
import Refine.SeedEngine.Proof.Relay
import Refine.SeedEngine.Proof.Safe
import Refine.SeedEngine.Proof.Sealed.Process
/-! # The engine keeps what the joined claims take from it -/
namespace Refine.Frazil.Joined
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe

theorem engine : Engine where
  salts := SeedEngine.Proof.salts_holds
  sealedSalts := SeedEngine.Proof.Sealed.salts_holds
  guards := Build.guards_holds
  packs := Build.packs_holds
  requests := SeedEngine.Proof.requests_holds
  calls := Build.calls_holds
  grows := Build.grows_holds
  closes := Build.closes_holds
  joins := joins_holds
  takes := takesReplies_holds
  sends := sendsMessages_holds
  finishes := finishes_holds
  safe := safe_holds
  relays := relays_holds
  rules W _ _ h := reached_rules W h
  points W _ _ h s s' p _ a b o r := reached_points W h s s' p a b (o.imp_left fun ⟨G, i, e⟩ => ⟨G, i, .inl e⟩) r
  values W _ _ h s s' _ a b d k := reached_values W h s s' a b d k
  publics W _ _ h s s' p a b m := (good_lasts W (reached_good W h) s s').publics p a b fun c =>
    m.elim (fun t => by simp [t] at c) fun t => t.elim (· c.1) fun t => by simp [t] at c
  passes _ _ h a b d e f g i j k := Build.finish_passes h a b d e f g i j k

end Refine.Frazil.Joined
