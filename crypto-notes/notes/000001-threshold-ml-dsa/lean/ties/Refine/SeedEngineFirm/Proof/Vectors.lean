import Refine.SeedEngineFirm.Proof.Vectors.Term
import Refine.SeedEngineFirm.Proof.Vectors.Covers
import Refine.SeedEngineFirm.Proof.Vectors.OpenAll
/-! # The calls on the vectors of a round -/
namespace Refine.SeedEngineFirm
open Proof.Vectors

theorem vectors : Vectors := fun W _ h _ h1 h2 =>
  ⟨fun _ _ hl ha hi => ⟨fun _ _ j hs hj kind read => term_carried W h h1 h2 hl ha hi j hs hj kind read, cover_carried W h h1 h2 hl ha,
    put_spec W h.framed.terms ha (pointed h h1 h2 hl hi), take_spec W h.framed.terms ha (pointed h h1 h2 hl hi),
    open_spec W h h1 h2 hl ha hi⟩, wide_covers_carried W h h1 h2⟩

end Refine.SeedEngineFirm
