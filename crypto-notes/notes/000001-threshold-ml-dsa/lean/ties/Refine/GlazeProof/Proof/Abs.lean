import Refine.GlazeProof.Statement
import Refine.GlazeProof.Proof.Field
import Refine.GlazeProof.Proof.Runs
import Refine.Mldsa.Proof.Keccak
/-! # How the verifier's values read -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

abbrev Fps := alloc.vec.Vec field.Fp
abbrev Digest := Array U8 64#usize
/-- Rows of words hold rows of elements. -/
def Rows (v : List Fps) (x : List (List F)) : Prop := List.Forall₂ (fun a b => Holds a.val b) v x
/-- The part of a digest that is in use. -/
def used (n : ℕ) (d : Digest) : Bytes := (bytes d.val).take n

/-- Bounds that both sets meet. -/
structure Small (L : Level) : Prop where
  (points : 1 ≤ L.points ∧ L.points ≤ 16) (reps : L.reps ≤ 16) (queries : 1 ≤ L.queries ∧ L.queries ≤ 64) (tests : L.tests ≤ 64)
  (hash : L.hash ≤ 64) (salt : L.salt ≤ 64) (nu : L.nu ≤ 1024) (width : L.nc + L.queries ≤ 128)
theorem small {L : Level} (h : L ∈ levels) : Small L := by
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> constructor <;> decide +kernel

/-- Interpolation on the numbers 1 to n. -/
structure InterpIs (ip : poly.Interp) (n : ℕ) : Prop where
  points : Holds ip.points.val ((List.range n).map fun i => ((i + 1 : ℕ) : F))
  master : ∃ x, Holds ip.master.val x ∧ ∀ e, eval x e = ∏ j ∈ range n, (e - (j + 1 : ℕ))
  denominator : Holds ip.denominator.val
    ((List.range n).map fun i => (∏ j ∈ (range n).erase i, (((i + 1 : ℕ) : F) - (j + 1 : ℕ)))⁻¹)
structure LayoutIs (l : relation.Layout) : Prop where
  (s : l.s.val = 16) (kappa_digits : l.kappa_digits.val = 3) (slack_digits : l.slack_digits.val = 11)
  (key_digits : l.key_digits.val = 386) (digits : l.digits.val = 59)
  (first : nats l.first.val = [0, 68, 69, 77, 102, 106, 108, 110, 112, 129])
  (count : nats l.count.val = [68, 1, 8, 25, 4, 2, 2, 2, 17, 17]) (rows : l.rows.val = 146)
structure FrameIs (fr : lppc.Frame) (L : Level) : Prop where
  (s : fr.s.val = 16) (lp : fr.lp.val = L.points) (rows : InterpIs fr.rows (16 + L.points)) (omega : InterpIs fr.omega 16)
  (vanish : ∃ x, Holds fr.vanish.val x ∧ ∀ e, eval x e = ∏ h ∈ range 16, (e - (h + 1 : ℕ)))
  (dw : fr.dw.val = L.dRow) (d1 : fr.d1.val = L.d1) (dgl : fr.dgl.val = L.d2)
structure ShapeIs (sh : pcs.Shape) (L : Level) : Prop where
  (lp : sh.lp.val = L.points) (mu : sh.mu.val = 16) (beta : sh.beta.val = 4)
  (degs : nats sh.degs.val = (List.range L.polys).map L.degree) (cols : nats sh.cols.val = (List.range L.polys).map L.columns)
  (first : nats sh.first.val = (List.range L.polys).map L.first) (nu : sh.nu.val = L.nu) (nc : sh.nc.val = L.nc)
  (nr : sh.nr.val = L.nr) (queries : sh.queries.val = L.queries) (eta : sh.eta.val = L.tests) (log_n : sh.log_n.val = 13)
  (lvcs : InterpIs sh.lvcs (L.nc + L.queries))
structure SetupIs (su : proof.Setup) (L : Level) : Prop where
  (p : ParamsIs su.p L) (layout : LayoutIs su.layout) (frame : FrameIs su.frame L) (shape : ShapeIs su.shape L)

/-- A list of places. -/
def places (v : List (Usize × Usize)) : List Place := v.map fun p => (p.1.val, p.2.val)
/-- The terms of a global constraint lie in the matrix, and their coefficients are below P. -/
structure Inside (g : lppc.Global) : Prop where
  lin : ∀ t ∈ g.lin.val, t.1.val < 146 ∧ t.2.1.val < 16 ∧ Canon t.2.2
  quad : ∀ t ∈ g.quad.val, t.1.val < 146 ∧ t.2.1.val < 146 ∧ t.2.2.1.val < 16 ∧ Canon t.2.2.2
  target : Canon g.target
/-- The sum of the terms of a global constraint. -/
def formOf (g : lppc.Global) (r : Reading) : F :=
  (g.lin.val.map fun t => fp t.2.2 * r.one (t.1.val, t.2.1.val)).sum +
  (g.quad.val.map fun t => fp t.2.2.2 * r.two (t.1.val, t.2.2.1.val) (t.2.1.val, t.2.2.1.val)).sum
def GlobalIs (g : lppc.Global) (G : Global) : Prop :=
  Inside g ∧ g.quad.length ≤ 4096 ∧ fp g.target = G.target ∧ ∀ r, formOf g r = G.form r
def ParallelIs : lppc.Parallel → ((ℕ → F) → F) → Prop
  | .Digit r, f => r.val < 146 ∧ f = fun v => isDigit (v r.val)
  | .Bit r, f => r.val < 146 ∧ f = fun v => v r.val * (v r.val - 1)
  | .Off a b, f => a.val < 146 ∧ b.val < 146 ∧ f = fun v => v a.val * (1 - v b.val)
structure SystemIs (sys : lppc.System) (s : Input) : Prop where
  (s16 : sys.s.val = 16) (rows : sys.rows.val = 146)
  (parallel : List.Forall₂ ParallelIs sys.parallel.val parallels) (global : List.Forall₂ GlobalIs sys.global.val (globals s))
  (pairs : ∀ g ∈ sys.global.val, ∀ t ∈ g.quad.val, (t.1, t.2.1) ∈ sys.pairs.val)
  (inside : ∀ p ∈ sys.pairs.val, p.1.val < 146 ∧ p.2.val < 146)
theorem parallels_length : parallels.length = 103 := by simp [parallels]
theorem globals_length (s : Input) : (globals s).length = 659 := by simp [globals]

/-- The sponge x has taken the label l and then the bytes T. -/
def After (x : mldsa.keccak.Xof) (l : String) (T : Bytes) : Prop := label l ≠ [] ∧ Took x 136 24 0x04 (cshakeHead [] (label l) ++ T)
def HasherIs (h : hash.Hasher) (l : String) (T : Bytes) (L : Level) : Prop := After h.base l T ∧ h.out.val = L.hash
structure HashersIs (h : pcs.Hashers) (L : Level) (context : Bytes) : Prop where
  (leaf : HasherIs h.leaf "glaze-proof/leaf" (encodeString context) L) (node : HasherIs h.node "glaze-proof/node" [] L)
  (salt : h.salt.val = L.salt)

/-- The lengths of a message that decodes. -/
structure Shaped (L : Level) (m : Message) : Prop where
  (root : m.root.length = L.hash) (test : m.test.length = L.tests * (L.nc + L.queries)) (later : m.later.length = 671)
  (q1 : m.q1.length = L.reps ∧ ∀ q ∈ m.q1, q.length = L.d1 + 1) (q2 : m.q2.length = L.reps ∧ ∀ q ∈ m.q2, q.length = L.d2)
  (v : m.v.length = L.points * L.nu) (vbar : m.vbar.length = L.points * 4 * L.queries) (cols : m.cols.length = L.queries * 64)
  (salts : m.salts.length = L.queries * L.salt) (nodes : m.nodes.length ≤ L.queries * 13 ∧ ∀ d ∈ m.nodes, d.length = L.hash)
structure MessageIs (m : proof.Message) (L : Level) (M : Message) : Prop where
  (root : used L.hash m.root = M.root) (test : Holds m.test.val M.test) (later : Holds m.post.val M.later)
  (q1 : Rows m.q1.val M.q1) (q2 : Rows m.q2.val M.q2) (v : Holds m.v.val M.v) (vbar : Holds m.vbar.val M.vbar)
  (nonce : m.nonce.val = M.nonce) (cols : Holds m.cols.val M.cols) (salts : bytes m.salts.val = M.salts)
  (nodes : m.nodes.val.map (used L.hash) = M.nodes)
/-- A matrix of the given size. -/
def Sized (x : List (List F)) (rows n : ℕ) : Prop := x.length = rows ∧ ∀ r ∈ x, r.length = n
/-- The points of the IOP: distinct, at or above 2^20, and as many as the set asks. -/
def Points (L : Level) (e : List F) : Prop := e.length = L.points ∧ e.Nodup ∧ ∀ x ∈ e, 2 ^ 20 ≤ x.val
/-- The opened positions: rising, below 2^13, and as many as the set asks. -/
def Positions (L : Level) (l : List ℕ) : Prop := l.length = L.queries ∧ l.Pairwise (· < ·) ∧ ∀ p ∈ l, p < 2 ^ 13

end Refine.Glaze.Argument
