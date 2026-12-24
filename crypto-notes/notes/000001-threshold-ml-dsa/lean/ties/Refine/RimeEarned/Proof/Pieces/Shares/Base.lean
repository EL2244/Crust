import Refine.RimeEarned.Proof.Pieces.Sets
import Refine.RimeEarned.Proof.Signed
import Refine.RimeEarned.Proof.Frame
import Refine.Gauss.Main
/-! # How the shares of a party are read -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

abbrev Long := Array I64 256#usize
/-- A piece has coefficients of size at most 2^10 times this number. -/
def units (ρ : Row) : ℕ := if ρ.nc = 0 then 32 else 256
omit [rime_earned.Ext] in
theorem units_held (h : ρ ∈ rows) (i : ℕ) : units ρ ≤ 256 ∧ (ρ.held i).length * (units ρ + 1) ≤ 2 ^ 20 := by
  have c := rows_counted ρ h
  unfold units
  split_ifs with z
  · have := c.holders.2 i; omega
  · have := ((c.small z).2.2.2.2.2.2 i).1; omega
/-- The sets and the vectors of party i, in the order of the crate's lists. -/
def setsOf (ρ : Row) (i : ℕ) : List Parties := (ρ.held i).map (ρ.holders[·]!) ++ (ρ.own i).map (ρ.groups[·]!)
def Shares.vectors (s : Shares) (ρ : Row) (i : ℕ) : List (ℕ → ℤ) := (ρ.held i).map s.piece ++ (ρ.own i).map s.noise
/-- sx holds the shares s of party i under the row x and the name gid, kept or as seeds, with the digest of its memory. -/
structure IsShares (sx : shares.Shares) (x : params.Row) (gid : Array U8 64#usize) (ρ : Row) (i : ℕ) (s : Shares) : Prop where
  (party : sx.i.val = i ∧ 1 ≤ i ∧ i ≤ ρ.N)
  (sets : AreSets sx.sets.val (setsOf ρ i) ∧ sx.held.val = (ρ.held i).length)
  (keys : bytes sx.own.val = s.own ∧ bytes sx.pairs.val = (List.range' 1 ρ.N).flatMap s.pair ∧ ∀ l, (s.pair l).length = 32)
  (vector : ∀ (a : Usize) (out : Slice SignedPoly), a.val < (setsOf ρ i).length → out.val.length = ρ.l + ρ.k →
    shares.Shares.vector sx x a out ⦃ b w => b = true ∧ Holds (ρ.l + ρ.k) w.val (s.vectors ρ i)[a.val]! ⦄)
  (range : (∀ m ∈ ρ.held i, Within (256 * (ρ.l + ρ.k)) (1024 * units ρ) (s.piece m)) ∧
    ∀ n ∈ ρ.own i, Within (256 * (ρ.l + ρ.k)) (2 ^ 19) (s.noise n))
  (sealed : ∀ gx : group.Group, gx.row = x → gx.gid = gid → shares.Shares.impl.held sx gx sx.kept.deref = ok sx.seal)
  (brief : ∀ gx : group.Group, gx.row = x → gx.gid = gid → shares.Shares.brief sx gx = ok sx.short)
theorem paired_of {sx : shares.Shares} (h : shares.Shares.brief sx gx = ok sx.short) : shares.Shares.paired sx gx sx.i = ok true := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (same_spec (Array.to_slice sx.short) (Array.to_slice sx.short))
  unfold shares.Shares.paired
  simp only [h, bind_tc_ok, show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
    sx.short () = ok sx.short.to_slice from rfl, e, hb.2 rfl, if_true]
theorem brief_congr (sx : shares.Shares) {gx gx' : group.Group} (h : gx'.row = gx.row) (h' : gx'.gid = gx.gid) :
    shares.Shares.brief sx gx' = shares.Shares.brief sx gx := by
  unfold shares.Shares.brief
  rw [h, h']
/-- The test of held passes where the digest is the seal. -/
theorem holds_of {sx : shares.Shares} (h : shares.Shares.impl.held sx gx sx.kept.deref = ok sx.seal) :
    shares.Shares.holds sx gx = ok true := by
  obtain ⟨b, e, hb⟩ := spec_imp_exists (same_spec (Array.to_slice sx.seal) (Array.to_slice sx.seal))
  unfold shares.Shares.holds
  simp only [h, bind_tc_ok, show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
    sx.seal () = ok sx.seal.to_slice from rfl, e, hb.2 rfl]
/-- Of a group, held reads the name and the row alone. -/
theorem held_congr (sx : shares.Shares) (kept) {gx gx' : group.Group} (h : gx'.row = gx.row) (h' : gx'.gid = gx.gid) :
    shares.Shares.impl.held sx gx' kept = shares.Shares.impl.held sx gx kept := by
  unfold shares.Shares.impl.held
  rw [h, h']
def IsPieceShape (s : gauss.Shape) (ρ : Row) : Prop := Gauss.IsShape s (ρ.gam * ρ.P1, 256) (ρ.gam * ρ.P2, 256) ρ.l ρ.k
/-- v holds a vector in range, which is the draw o if there is one. -/
def Drew (ρ : Row) (v : List SignedPoly) (b : ℕ) (o : Option (ℕ → ℤ)) : Prop :=
  ∃ X, Holds (ρ.l + ρ.k) v X ∧ Within (256 * (ρ.l + ρ.k)) b X ∧ ∀ Y ∈ o, ∀ p < 256 * (ρ.l + ρ.k), X p = Y p
end Refine.RimeEarned.Pieces
