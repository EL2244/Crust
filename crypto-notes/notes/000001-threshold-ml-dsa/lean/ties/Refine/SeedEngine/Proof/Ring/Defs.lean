import Refine.SeedEngine.Proof.Ring.Base
import Refine.SeedEngine.Proof.Check.Math
import Refine.SeedEngine.Proof.Plan
/-! # What the steps of the check in the ring over 2^n read -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

/-- The words of a wire. -/
def words (s : store.Store) (w : ℕ) : List U64 := (s.points.val[w]?.map Batch.Proof.wideOf).getD []
/-- The wire is there, with m planes of count words. -/
def Wired (s : store.Store) (m count w : ℕ) : Prop := w < s.points.val.length ∧ (words s w).length = m * count
theorem fetch {β : Type} (s : store.Store) (w : Wire) (h : w.val < s.points.val.length) {k : Slice U64 → Result β} {post : β → Prop}
    (hk : ∀ t : Slice U64, t.val = words s w.val → k t ⦃ post ⦄) : (do let d ← store.Store.point s w; let t ← store.Data.wide d; k t) ⦃ post ⦄ :=
  spec_bind (Batch.Proof.point_spec s w h) fun d e => spec_bind (Batch.Proof.wide_spec d) fun t e' => hk t (by simp [words, h, e', e])
/-- The points of all wires, for the root z and the counts cnt. -/
def pts (z : R) (m : ℕ) (cnt : ℕ → ℕ) (s : store.Store) (w i : ℕ) : R := pt z m (cnt w) (words s w) i
/-- The entry names two groups that are there, and one of n weights. -/
def Named (s : store.Store) (m : ℕ) (cnt : ℕ → ℕ) (n : ℕ) (e : check.Entry) : Prop :=
  Wired s m (cnt e.left.val) e.left.val ∧ Wired s m (cnt e.right.val) e.right.val ∧ 256 * e.group.val ≤ cnt e.left.val ∧
    256 * e.group.val ≤ cnt e.right.val ∧ e.weight.val < n
/-- Entry k of X and of Y, over the lanes of the groups, for the weights ω and the points p. -/
def leftAt (x : R) (ω : ℕ → R) (p : ℕ → ℕ → R) (es : List check.Entry) (k : ℕ) : R :=
  rd (fun e : check.Entry => ω e.weight.val * x ^ (k % 256) * p e.left.val (256 * e.group.val + k % 256)) es (k / 256)
def rightAt (p : ℕ → ℕ → R) (es : List check.Entry) (k : ℕ) : R :=
  rd (fun e : check.Entry => p e.right.val (256 * e.group.val + k % 256)) es (k / 256)
/-- The field of degree m and the powers of the root z. -/
structure Powers (φ : W → R) (x z : R) (m : ℕ) (e : small.Small) (powers : List (Poly W)) : Prop where
  small : IsSmall e m
  root : modulusE m z = 0
  length : powers.length = m
  each : ∀ c < m, rd (ev φ x) powers c = z ^ c
/-- The left factor of lane b of s, for G groups with the weights ω, p polynomials in a run and the points f. -/
def starLeft (x : R) (ω : ℕ → R) (G p : ℕ) (f : ℕ → R) (b : ℕ) : R := ∑ i ∈ range (256 * G),
  ω (i / 256) * x ^ (i % 256) * ((if b % 256 + i % 256 < 256 then 1 else -1) * f (256 * (p * (i / 256) + b / 256) + (b % 256 + i % 256) % 256))
/-- The weights of b nodes before their factors at a point. -/
def Unders (φ : W → R) (x : R) (b : ℕ) (l : List (Poly W)) : Prop :=
  l.length = b ∧ ∀ i < b, rd (ev φ x) l i = ∏ k ∈ (range b).erase i, Ring.inverse (digits x i - digits x k)
/-- The shape of sums in one slot, and what they stand for. -/
def Shaped (m : ℕ) (s : check.ring.Sums W) : Prop :=
  s.long.val.length = 1 ∧ s.short.val.length = m ∧ s.waiting.val.length = 2 ∧ s.full.val < 8 ∧ m ∣ s.full.val
def summed (φ : W → R) (x z : R) (m : ℕ) (s : check.ring.Sums W) : R := sm z m (rd (ev φ x) s.short.val) + ∑ j ∈ range 8, z ^ (j % m) *
  (rd (ev (cell φ j) x) s.long.val 0 + if j < s.full.val then rd (ev (cell φ j) x) s.waiting.val 0 * rd (ev (cell φ j) x) s.waiting.val 1 else 0)
/-- No words, or this many. -/
def Either (l : List U64) (n : ℕ) : Prop := l = [] ∨ l.length = n

end Refine.SeedEngine.Polys.Ring
