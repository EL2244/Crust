import Refine.RimeWider.Statement.Calls
import Refine.AllLive.Proof.Ranges
import Refine.Rime.Proof.Accept.Tables
/-! # How values of the code read as values of the specification -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-! ## Vectors -/
abbrev Long := Array I64 256#usize
/-- Coefficient p of a run of polynomials with signed words. -/
def co {ty : IScalarTy} (v : List (Array (IScalar ty) 256#usize)) (p : ℕ) : ℤ := ((v[p / 256]!).val[p % 256]!).val
/-- v holds the 5 + 6 polynomials of x. -/
def IsVec {ty : IScalarTy} (v : List (Array (IScalar ty) 256#usize)) (x : Pair) : Prop := v.length = 11 ∧ ∀ p < 2816, co v p = coef x p
/-- v holds the vectors of l, one after the other, as words. -/
def Stacked {ty : IScalarTy} (v : List (IScalar ty)) (l : List Pair) : Prop :=
  v.length = 2816 * l.length ∧ ∀ m < l.length, ∀ p < 2816, (v[2816 * m + p]!).val = coef l[m]! p
/-- Each coefficient of x has size at most B. -/
def Small (B : ℤ) (x : Pair) : Prop := ∀ p, |coef x p| ≤ B
/-- The sampler's bound on both parts. -/
def reach (v : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := max (Rime.Lemmas.Sampler.bound v.1.1 v.1.2) (Rime.Lemmas.Sampler.bound v.2.1 v.2.2)
/-- The words v name the sets l. -/
def IsSets (v : List U64) (l : List Parties) : Prop := nats v = l.map bitset
theorem IsVec.longs {v : List Long} {x : Pair} (h : IsVec v x) : Longs 11 v (coef x) := h

/-! ## Rows -/
namespace Row
variable (ρ : Row)
/-- Bounds on the numbers of pieces and of groups of one party. -/
def most : ℕ := if ρ.family = 0 then (ρ.N - 1).choose (ρ.g - 1) else ρ.family
def many : ℕ := match ρ.estimates with | .family (c + 1) => c + 1 | _ => (ρ.N - 1).choose (ρ.s - 1)
/-- The variances of a nonce and of a draw for pads. -/
def nonce : (ℕ × ℕ) × (ℕ × ℕ) := ((32 * ρ.V, 1), (ρ.V, 1))
end Row
theorem rows_cases {ρ : Row} (h : ρ ∈ rows) : ∃ σ ∈ nine, ∃ b, ρ = { σ with bound := b } := by
  have plain : ∀ σ ∈ nine, σ.bound = false := by decide +kernel
  rcases List.mem_append.1 h with h | h
  · exact ⟨ρ, h, false, by rw [← plain ρ h]⟩
  · obtain ⟨σ, k, rfl⟩ := List.mem_map.1 h
    exact ⟨σ, k, true, rfl⟩
theorem nine_rows {ρ : Row} (h : ρ ∈ nine) : ρ ∈ rows := List.mem_append_left _ h
theorem nine_mark {ρ : Row} (h : ρ ∈ nine) : ρ.mark ∈ rows := List.mem_append_right _ (List.mem_map_of_mem h)
theorem nine_plain {ρ : Row} (h : ρ ∈ nine) : ρ.bound = false := (by decide +kernel : ∀ σ ∈ nine, σ.bound = false) ρ h
theorem nine_tag {ρ : Row} (h : ρ ∈ nine) : ρ.tag = ρ.form := by rw [Row.tag, nine_plain h]; rfl

/-! ## Groups and signers -/
variable (φ : Fns)
structure IsGroup (x : group.Group) (g : Group) : Prop where
  row : IsRow x.row g.ρ
  read : Group.on φ g.ρ g.bytes = .ok g
  fills : Fills φ g.ρ
  gid : bytes x.gid.val = g.gid φ
  pk : bytes x.pk.val = g.pk
  set : x.key.set = .MlDsa65
  key : IsPublicOn x.key g.pk (hat (g.A φ)) (take 64 (φ.fips g.pk))
  mat : IsMat x.key.a (g.A φ)
  fraction : x.fraction.val.length = 5 ∧ AllRed x.fraction.val 5 ∧ fqs 5 x.fraction.val = g.fraction
  salt : bytes x.salt.val = g.salt
  head : bytes x.head.val = g.head φ
  origin : bytes x.origin.val = g.origin
  digests : bytes x.digests.val = g.bytes.drop (g.tail + 128)
  holders : IsSets x.holders.val (g.ρ.holders φ)
  low : x.low.val.length = 6 ∧ flat 6 x.low.val = g.t0
  steer : AllLive.Tie.Steer.IsTable x.steer (g.A φ) (modq fun p => 2 ^ 13 + g.t0 p)
  nonce : IsShape x.nonce g.ρ.nonce.1 g.ρ.nonce.2 5 6
  pad : IsShape x.pad (2 ^ 31, 1) (1, 1) 5 6
  trials : ∀ z nom tilt off nb, g.ρ.test = .own z nom tilt off nb → Rime.Tie.TrialsAre x.trials (64 * g.ρ.D ^ 2 * g.ρ.V)
/-- The noises ζ of the groups of party i, each with its group. -/
def Noises (ρ : Row) (i : ℕ) (v : List (U64 × alloc.vec.Vec SignedPoly)) (ζ : ℕ → Pair) : Prop :=
  List.Forall₂ (fun y n => y.1.val = bitset (ρ.groups φ)[n]! ∧ IsVec y.2.val (ζ n) ∧ Small (reach ρ.noise) (ζ n)) v (ρ.own φ i)
/-- The holder sets and the pieces p of party i. -/
structure Pieces (ρ : Row) (i : ℕ) (held : List U64) (pieces : List I32) (p : ℕ → Pair) : Prop where
  held : IsSets held ((ρ.held φ i).map ((ρ.holders φ)[·]!))
  pieces : Stacked pieces ((ρ.held φ i).map p)
  small : ∀ m ∈ ρ.held φ i, Small (reach ρ.piece) (p m)
/-- All that shares and rests are made from. -/
structure Holds (ρ : Row) (i : ℕ) (held : List U64) (pieces : List I32) (noises : List (U64 × alloc.vec.Vec SignedPoly))
    (residuals : List I64) (p ζ : ℕ → Pair) : Prop extends Pieces φ ρ i held pieces p where
  noises : Noises φ ρ i noises ζ
  residuals : match ρ.estimates with
    | .weighed .. => residuals = []
    | .family _ => Stacked residuals ((ρ.held φ i).map (mean φ ρ i (estimate φ ρ p ζ)))
/-- The group, the number and the keys of a signer. -/
structure IsKeyed (x : party.Signer) (a : Signer) : Prop where
  group : IsGroup φ x.g a.g
  party : x.i.val = a.i ∧ a.i ∈ a.g.ρ.parties
  keys : x.keys.val.map (bytes ·.val) = a.g.ρ.parties.map a.key
/-- A signer that keeps its pieces. -/
structure IsKept (x : party.Signer) (a : Signer) : Prop extends IsKeyed φ x a where
  holds : Holds φ a.g.ρ a.i x.held.val x.pieces.val x.noises.val x.residuals.val a.piece a.noise
  kept : x.fixed = none
/-- A signer for all sets, before its key check. -/
structure IsDrawn (x : party.Signer) (a : Signer) : Prop extends IsKept φ x a where
  free : x.only = none
structure IsSigner (x : party.Signer) (a : Signer) : Prop extends IsDrawn φ x a where
  checked : a.Checked φ
end Refine.RimeWider
