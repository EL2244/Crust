import Refine.MoulinUnaided.Statement.Met
/-! # The premises on the calls and on the engine can be met together -/
namespace Refine.MoulinUnaided.Engine
open Aeneas Aeneas.Std Common _root_.Moulin moulin_unaided moulin_mpc
open _root_.MoulinUnaided.Layout (Kind)
open _root_.Moulin.Engine (Setup Scene)

/-- One choice of the calls answers as a KEM and expands each seed to a matrix. Under it, each placement
of the crate for FIPS 204 keys (key generation, resharing and batches of 4 to 32 attempts) has two signers in place, a reference string that the code expanded
for them, and a reply to each step. -/
def Met : Prop := Wire.Wide → ∃ (_ : Ext) (K : Wire.Kem), Wire.Encapsulates K ∧ (∀ rho, ∃ A, Expands rho A) ∧
  ∀ k : Kind, k.Valid → ∃ pl, Met.Placed pl k ∧ ∃ (G : Setup) (P : Signer G) (D : Scene G) (c : crs.Crs),
    P.s.layout = pl.layout ∧ D.T = 2 ∧ InPlace P D ∧ (∃ c₀, Expanded Wire.calls c₀ ∧
      c₀.expand_for P.s.seed P.s.parties.deref P.s.layout = .ok c) ∧ CrsIs P D c ∧ 0 < D.L.pairs.length ∧
    ∀ e, ∃ L a l, Came P D e L a l
end Refine.MoulinUnaided.Engine
