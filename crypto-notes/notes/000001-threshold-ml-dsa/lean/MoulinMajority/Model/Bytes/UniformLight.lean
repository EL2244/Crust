import MoulinMajority.Model.Bytes.UniformRelay
import MoulinMajority.Model.LightSimulator
/-! # The solvers on bytes over the light simulator -/
open MoulinMajority.Clean MoulinMajority.LightSimulator
noncomputable section
namespace MoulinMajority.UniformRelay
open Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open Moulin.Proof.Chain (Written)
/-- The forger, the finder of keys and the two lattice solvers on bytes have the distributions of layers whose private
oracles are uniform and whose simulator draws streams for the pairs of parties of a run alone. An abort that discloses
keys still draws two tables of streams, 2^33.3 bits, for each party outside the run. -/
def OverLightSimulator : Prop := ∀ (G : Setup) (k : Kit G) κ, k.Ok → let C := G.caps; let w := 2 ^ 40 + (2 ^ 30 + 1) * 4522
  (∀ all, Shape ((reducer k Win).comp (forging G all κ)) (fun _ => true)
      (fun A => KeyOnly.forger C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
    Shape ((reducer k Win).comp (finding G all κ)) (fun _ => true)
      (fun A => KeyOnly.finder C (KeyOnly.inner G all κ (reduced (k := k) A)))
      (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w) ∧
  Shape ((reducer k Win).comp (deciding G κ)) (fun _ => false) (fun A => (toMLWE C).run (Clean.inner G κ (reduced (k := k) A)))
    (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w ∧
  Shape ((reducer k Win).comp (solving G κ)) (fun _ => true) (fun A => (toSelfTarget C).run (Clean.inner G κ (reduced (k := k) A)))
    (fun s => ((ByteMove.storeData s.1.2.2.1, s.1.2.2.2), (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set)) (Written C ·.2.2.2.2) w
end MoulinMajority.UniformRelay
