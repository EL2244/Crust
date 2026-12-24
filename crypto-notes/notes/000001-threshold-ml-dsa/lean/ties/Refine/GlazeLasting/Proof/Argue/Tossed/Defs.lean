import Refine.GlazeLasting.Proof.Argue.Counts
import Refine.GlazeJoined.Proof.Defs
/-! # How the values of the argument read, on the tossed layout -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

abbrev Sizes := Argue.Sizes 26 13
def Fine (S : Sizes) : Prop := S = tossed
structure SizesAre (p : form.Params) (S : Sizes) : Prop where
  (hash : p.digest.val = S.hash) (width : p.width.val = 26) (rows : p.rows.val = S.rows) (layers : p.layers.val = S.layers)
  (points : p.points.val = S.points) (mixes : p.combinations.val = S.mixes) (leaves : p.log_leaves.val = 13)
  (positions : p.positions.val = S.positions) (tests : p.tests.val = S.tests) (work : nats p.work.val = [8, 0])
structure ShapeIs (sh : glaze_proof.pcs.Shape) (S : Sizes) : Prop where
  (lp : sh.lp.val = S.points) (mu : sh.mu.val = 26) (beta : sh.beta.val = S.layers)
  (degs : nats sh.degs.val = .replicate (S.rows + 1) (S.layer - 1) ++ .replicate S.mixes S.degree)
  (cols : nats sh.cols.val = .replicate (S.rows + 1) 1 ++ .replicate S.mixes S.wide)
  (first : nats sh.first.val = List.range (S.rows + 1) ++ (List.range S.mixes).map S.first) (nu : sh.nu.val = S.columns)
  (nc : sh.nc.val = S.across) (nr : sh.nr.val = S.lines) (queries : sh.queries.val = S.positions) (eta : sh.eta.val = S.tests)
  (log_n : sh.log_n.val = 13) (lvcs : InterpIs sh.lvcs S.span)
structure SetupIs (su : argument.Setup) (S : Sizes) (pairs : List (ℕ × ℕ)) : Prop where
  (fine : Fine S) (p : SizesAre su.p S) (listed : pairsOf su.pairs.val = pairs)
  (inside : pairs.length ≤ 128 ∧ ∀ x ∈ pairs, x.1 < S.rows ∧ x.2 < S.rows)
  (shape : ShapeIs su.shape S) (row : InterpIs su.row S.layer) (places : InterpIs su.places 26)
  (bases : Based su.row S.layer ∧ Based su.places 26 ∧ Based su.shape.lvcs S.span)
/-- The weights of a combined law, by place and by pair and column, and its right side. -/
structure SumIs (x : argument.Sum) (g : Law) (rows : ℕ) (pairs : List (ℕ × ℕ)) : Prop where
  (lin : Holds x.lin.val ((List.range (26 * rows)).map g.1))
  (quad : Holds x.quad.val (pairs.flatMap fun r => (List.range 26).map fun c => g.2.1 (26 * r.1 + c, 26 * r.2 + c)))
  (target : Canon x.target ∧ fp x.target = -g.2.2)
def SumsAre (x : List argument.Sum) (g : List Law) (S : Sizes) (pairs : List (ℕ × ℕ)) : Prop :=
  g.length = S.mixes ∧ List.Forall₂ (fun a b => SumIs a b S.rows pairs) x g
structure HashersIs (h : glaze_proof.pcs.Hashers) (S : Sizes) (ctx : Bytes) : Prop where
  (leaf : After h.leaf.base "glaze-joined/tree-leaf" (Fips204.Keccak.encodeString (le 1 ctx.length ++ ctx ++ zeros (136 - ctx.length))))
  (node : After h.node.base "glaze-joined/tree-node" []) (out : h.leaf.out.val = S.hash ∧ h.node.out.val = S.hash) (salt : h.salt.val = 0)

end Refine.GlazeLasting.Argue.Tossed
