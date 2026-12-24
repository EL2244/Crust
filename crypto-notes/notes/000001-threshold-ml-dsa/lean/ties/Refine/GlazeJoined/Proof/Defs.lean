import Refine.GlazeJoined.Statement.Proofs
import Refine.GlazeProof.Proof.Abs
import Refine.GlazeProof.Proof.PackReader
/-! # How the values of the argument read -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

/-- The four sets of sizes. -/
def Fine (S : Sizes) : Prop := S = narrow.block ∨ S = narrow.key ∨ S = wide.block ∨ S = wide.key
theorem LayoutIs.fine {l L} (h : LayoutIs l L) : Fine L.block ∧ Fine L.key := by
  rcases h.known with rfl | rfl <;> simp [Fine]
/-- The basis holds the coefficients of the polynomials that are one at i + 1 and zero at the other numbers from 1 to n. -/
def Based (ip : glaze_proof.poly.Interp) (n : ℕ) : Prop :=
  Rows ip.basis.val ((List.range n).map fun i => coeffs n (through n (.replicate i 0 ++ [1])))
structure ShapeIs (sh : glaze_proof.pcs.Shape) (S : Sizes) : Prop where
  (lp : sh.lp.val = S.points) (mu : sh.mu.val = 17) (beta : sh.beta.val = S.layers)
  (degs : nats sh.degs.val = .replicate (S.rows + 1) (S.layer - 1) ++ .replicate S.mixes S.degree)
  (cols : nats sh.cols.val = .replicate (S.rows + 1) 1 ++ .replicate S.mixes S.wide)
  (first : nats sh.first.val = List.range (S.rows + 1) ++ (List.range S.mixes).map S.first) (nu : sh.nu.val = S.columns)
  (nc : sh.nc.val = S.across) (nr : sh.nr.val = S.lines) (queries : sh.queries.val = S.positions) (eta : sh.eta.val = S.tests)
  (log_n : sh.log_n.val = 14) (lvcs : InterpIs sh.lvcs S.span)
def pairsOf (v : List (Usize × Usize)) : List (ℕ × ℕ) := v.map fun x => (x.1.val, x.2.val)
structure SetupIs (su : argument.Setup) (S : Sizes) (pairs : List (ℕ × ℕ)) : Prop where
  (fine : Fine S) (p : SizesAre su.p S) (listed : pairsOf su.pairs.val = pairs)
  (inside : pairs.length ≤ 128 ∧ ∀ x ∈ pairs, x.1 < S.rows ∧ x.2 < S.rows)
  (shape : ShapeIs su.shape S) (row : InterpIs su.row S.layer) (places : InterpIs su.places 17)
  (bases : Based su.row S.layer ∧ Based su.places 17 ∧ Based su.shape.lvcs S.span)
/-- The weights of a combined law, by place and by pair and column, and its right side. -/
structure SumIs (x : argument.Sum) (g : Law) (rows : ℕ) (pairs : List (ℕ × ℕ)) : Prop where
  (lin : Holds x.lin.val ((List.range (17 * rows)).map g.1))
  (quad : Holds x.quad.val (pairs.flatMap fun r => (List.range 17).map fun c => g.2.1 (17 * r.1 + c, 17 * r.2 + c)))
  (target : Canon x.target ∧ fp x.target = -g.2.2)
def SumsAre (x : List argument.Sum) (g : List Law) (S : Sizes) (pairs : List (ℕ × ℕ)) : Prop :=
  g.length = S.mixes ∧ List.Forall₂ (fun a b => SumIs a b S.rows pairs) x g
/-- The writer holds the bits b. -/
def Wrote (w : argument.Writer) (b : List Bool) : Prop := w.held.val < 8 ∧ w.acc.val < 2 ^ w.held.val ∧
  Fips204.bytesToBits (text w.out.val) ++ Fips204.integerToBits w.acc.val w.held.val = b
structure HashersIs (h : glaze_proof.pcs.Hashers) (S : Sizes) (ctx : Bytes) : Prop where
  (leaf : After h.leaf.base "glaze-joined/tree-leaf" (Fips204.Keccak.encodeString (le 1 ctx.length ++ ctx ++ zeros (136 - ctx.length))))
  (node : After h.node.base "glaze-joined/tree-node" []) (out : h.leaf.out.val = S.hash ∧ h.node.out.val = S.hash) (salt : h.salt.val = 0)
/-- The lists of the secrets have their lengths. -/
structure Sealed.Sized (x : Sealed) (S : Sizes) : Prop where
  (rows : Glaze.Argument.Sized x.rows (S.rows + 1) S.layer) (masks : Glaze.Argument.Sized x.masks S.mixes (S.degree + 1))
  (cuts : x.cuts.length = S.mixes ∧ ∀ y ∈ x.cuts, Glaze.Argument.Sized y (S.wide - 1) S.points)
  (more : Glaze.Argument.Sized x.more S.lines S.positions) (hide : Glaze.Argument.Sized x.hide S.tests S.span)
/-- The prover's block c holds y. -/
structure HeldIs (c : argument.Committed) (S : Sizes) (y : Held) : Prop where
  (sized : y.sealed.Sized S) (polys : Rows c.polys.val.val (y.sealed.rows ++ y.sealed.masks))
  (matrix : Rows c.batch.matrix.val ((List.range S.lines).map fun i => (List.range S.across).map fun k =>
    y.sealed.column S (i / S.layer * S.across + k) (i % S.layer)))
  (more : Rows c.batch.extra.val y.sealed.more) (lines : Rows c.batch.polys.val (y.sealed.polys S))
  (table : c.batch.table.val = [] ∧ c.batch.salts.val = [])
  (cap : y.cap.length = 512 * S.hash ∧ ∃ v, c.batch.tree = .Cap v ∧ List.Forall₂ Padded v.val (cut S.hash 512 y.cap))
  (root : Padded c.batch.root y.root ∧ y.root.length = S.hash) (test : Holds c.batch.test.val y.test ∧ y.test.length = S.tests * S.span)

end Refine.GlazeJoined
