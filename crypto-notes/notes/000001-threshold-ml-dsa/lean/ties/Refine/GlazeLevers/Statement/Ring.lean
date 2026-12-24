import Refine.GlazeLevers.Statement.Class
import Refine.GlazeLasting.Statement.Adjoint
import Refine.GlazeLasting.Statement.Vectors
/-! # The ring, the vectors and the carries (sections 2 and 4 of specs/glaze-lasting-levers.md)

Transforms, slots, the functional of weights, inner and adjoint have the text of Refine.GlazeLasting. A list of 256 c values is c elements in a row. -/
noncomputable section
namespace Refine.GlazeLevers.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Finset
open glaze_lasting (zq.Zq)
open Common (Bytes)
open Moulin (Fp)
open Glaze (Runs)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (Q ZQ IsZ AreZ IsFour entry drawsQ Arith.Laws Quad.Laws Many.Laws)
open GlazeLasting.Ring (each slotsOf unslot functional forward backward place text)

/-- The value holds up to 256 vectors a_j of this rank. -/
def IsVectors (V : ring.Vectors) (rank : ℕ) (A : List (List ZQ)) : Prop :=
  V.samples.val = A.length ∧ V.rank.val = rank ∧ A.length ≤ 256 ∧ rank ≤ 64 ∧ V.hat.val.length = 64 * A.length * rank ∧
  ∀ g < 64, ∀ j < A.length, ∀ u < rank, IsFour (2 ^ 27) V.hat.val[(g * A.length + j) * rank + u]! fun l => entry rank A j u (4 * g + l)
/-- The vectors a_j of a session in a class. -/
def vectors (store : Bytes) (c : class.Class) (sid : Bytes) (samples rank : ℕ) : Option (List (List ZQ)) :=
  (List.range samples).mapM fun j =>
    drawsQ (Glaze.stream Glaze.cshake "glaze-levers/vector" [store, le 1 (kind c).number, sid, Glaze.two j]) (256 * rank)
/-- a_j t a_k for each product (j, k): the sum over u ≤ v of t_uv (a_ju a_kv + a_jv a_ku), with one term at u = v. -/
def bilinear (k : ℕ) (A : List (List ZQ)) (t : List ZQ) (ps : List (ℕ × ℕ)) : List ZQ := each (256 * ps.length) fun p i =>
  let a := entry k A ps[p]!.1; let b := entry k A ps[p]!.2
  ∑ u ∈ range k, ∑ v ∈ Ico u k, t[256 * place k u v + i]! * if u = v then a u i * b u i else a u i * b v i + a v i * b u i
def top (x : ZQ) (bits : ℕ) : ℕ := 2 ^ bits * x.val / Q
/-- The slots of Q times the carries. -/
def carried (cy : List ℕ) : List Fp := slotsOf (cy.map fun c : ℕ => (Q : Fp) * c)
def pairs (x : List (Std.Array Usize 2#usize)) : List (ℕ × ℕ) := x.map fun p => (p.val[0]!.val, p.val[1]!.val)

class Laws : Prop where
  forward : ∀ (x : Slice zq.Zq) v, AreZ x.val v → 256 ∣ v.length → v.length ≤ 2 ^ 24 → ring.forward x ⦃ r => AreZ r.val (forward v) ⦄
  backward : ∀ (x : Slice zq.Zq) v, AreZ x.val v → 256 ∣ v.length → v.length ≤ 2 ^ 24 → ring.backward x ⦃ r => AreZ r.val (backward v) ⦄
  slots : ∀ x : Slice I64, 256 ∣ x.length → ring.slots x ⦃ r => Holding r.val (slotsOf (x.val.map fun a => (a.val : Fp))) ⦄
  fromSlots : ∀ (w : Slice U64) v, Holding w.val v → 256 ∣ v.length → ring.from_slots w ⦃ r => Holding r.val (unslot v) ⦄
  functional : ∀ (w : Slice U64) v, Holding w.val v → 256 ∣ v.length → v.length ≤ 2 ^ 24 → ring.functional w ⦃ r => r.val.map (·.val) = functional v ⦄
  new : ∀ (store sid : Std.Array U8 64#usize) c (samples rank : Usize), samples.val ≤ 256 → rank.val ≤ 64 →
    Runs (ring.Vectors.new store c sid samples rank) (vectors (bytes store.val) c (bytes sid.val) samples.val rank.val) fun r A =>
      IsVectors r rank.val A ∧ A.length = samples.val
  inner : ∀ V k A (x : Slice zq.Zq) v, IsVectors V k A → AreZ x.val v → v.length = 256 * k → V.inner x ⦃ r => AreZ r.val (text.inner k A v) ⦄
  bilinear : ∀ V k A (x : Slice zq.Zq) v (ps : Slice (Std.Array Usize 2#usize)), IsVectors V k A → AreZ x.val v → v.length = 256 * (k * (k + 1) / 2) →
    ps.length ≤ 2 ^ 16 → (∀ p ∈ pairs ps.val, p.1 < A.length ∧ p.2 < A.length) → V.bilinear x ps ⦃ r => AreZ r.val (bilinear k A v (pairs ps.val)) ⦄
  adjoint : ∀ V k A (x : Slice zq.Zq) v, IsVectors V k A → AreZ x.val v → v.length = 256 * A.length → V.adjoint x ⦃ r => AreZ r.val (text.adjoint k A v) ⦄
  top : ∀ x v (bits : U32), IsZ x v → bits.val ≤ 52 → ring.top x bits ⦃ r => r.val = top v bits.val ⦄
  carried : ∀ s : Slice U64, 256 ∣ s.length → ring.carried s ⦃ r => Holding r.val (carried (nats s.val)) ⦄

/-- **The calls of ring.rs compute the text**, on the laws of residues, of streams side by side and of the classes. Vectors::new runs without end just
where a draw does. -/
def Claim : Prop := ∀ [Arith.Laws] [Quad.Laws] [Many.Laws] [Class.Laws], Laws
/-- **What the form means.** On products (j, j) it is the form quadratic of Refine.GlazeLasting, and the order in a product does not count. On t = x x^T the
form on (j, k) is ⟨a_j, x⟩ ⟨a_k, x⟩, value by value. -/
def Meaning : Prop := (∀ k A t, bilinear k A t ((List.range A.length).map fun j => (j, j)) = text.quadratic k A t) ∧
  (∀ k A t ps, bilinear k A t (ps.map Prod.swap) = bilinear k A t ps) ∧
  ∀ k A (t x : List ZQ) (ps : List (ℕ × ℕ)), (∀ u v i, u ≤ v → v < k → i < 256 → t[256 * place k u v + i]! = x[256 * u + i]! * x[256 * v + i]!) →
    ∀ p < ps.length, ps[p]!.1 < A.length → ps[p]!.2 < A.length → ∀ i < 256,
      (bilinear k A t ps)[256 * p + i]! = (text.inner k A x)[256 * ps[p]!.1 + i]! * (text.inner k A x)[256 * ps[p]!.2 + i]!
end Refine.GlazeLevers.Ring
