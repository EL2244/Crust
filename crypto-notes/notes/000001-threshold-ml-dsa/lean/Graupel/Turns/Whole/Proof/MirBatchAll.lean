import Graupel.Turns.Whole.Proof.MirBatchCoin
import Graupel.Turns.Whole.Proof.MirBatchStart
/-! Graupel with tokens: the steps that prepare a batch keep the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
namespace Ground
variable (G : Ground F Z C) {s : State E} {r : ℕ}
theorem keeps_start (h : s.run r = .idle) (t : Task) : G.Keeps s r (.start t) := G.batch_start h t
theorem keeps_commitments {t st tid o c} (h : s.run r = .coinCommitted t st tid o c) (L) : G.Keeps s r (.coinCommitments L) :=
  G.batch_commitments h L
theorem keeps_coin {t st tid o L} (h : s.run r = .coinOpened t st tid o L) (x) : G.Keeps s r (.coinOpeners x) := G.batch_coin h x
theorem keeps_bodies {rid} (h : s.run r = .bound rid) (x) : G.Keeps s r (.bodies x) := G.batch_bodies h x
end Ground
end Graupel.Turns.Whole.Mirror
