import Refine.Serac.Statement.View
import Refine.Serac.Statement.Cells
import Refine.NunatakCores.Statement.Pads
/-! # Items, and draws from streams

The lengths and ranges of what a party holds after a pass (sections 3 to 5 of specs/serac.md), and the draws that pads and
keys take. A draw gives none if its stream holds too few strings under the modulus. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open serac.profile (Profile)
open Refine.NunatakCores (block deg Pads)
open Common (Bytes)
open Refine.Mldsa (read)

/-! ## Items -/
/-- The signers in the first kind, and none in the second. -/
def tagging (p : Profile) : ℕ := if p.kind = .First then T p else 0
structure FitBlock (p : Profile) (b : attempts.Block) : Prop where
  signers : Chosen p b.signers.val
  stage : b.stage.val < stages p
  points : b.points.val.length = block p.cores ∧ Red b.points.val
  bits : b.bits.val.length = kept p + (kept p - 4) / 2 ∧ ∀ v ∈ b.bits.val, v.val.length = deg p.cores * (block p.cores / 64)
structure FitAttempt (p : Profile) (a : attempts.Attempt) : Prop where
  difference : a.difference.val.length = 1536
  cells : ∀ x ∈ a.difference.val, x.val < 2 ^ kept p
  w : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = deg p.cores * 24
  y : a.y.val.length = 1280 ∧ Red a.y.val
  zeta : a.zeta.val.length = tagging p ∧ ∀ x ∈ a.zeta.val, Red x.1.val
  shown : Red a.shown.1.val
/-- A nonce at holder j. Only a signer has a share. -/
structure FitNonce (p : Profile) (j : ℕ) (y : items.Nonce) : Prop where
  sets : Chosen p y.signers.val ∧ y.preparers.val = everyone p
  share : y.share.val.length = (if y.signers.val.testBit j then 1280 else 0) ∧ ∀ x ∈ y.share.val, x.val < 2 ^ 17
  u : y.u.val.length = 256 ∧ RedP y.u.val
structure FitKit (p : Profile) (κ : items.Kit) : Prop where
  sets : Chosen p κ.signers.val ∧ κ.preparers.val = everyone p
  slot : κ.slot.val < slots p
  mask : κ.mask.val < wideP
  products : ∀ x ∈ κ.products.val, x.val < 2 ^ deg p.cores
  one : (nats κ.products.val)[0]! = 1
  screens : RedP κ.screens.1.val
  factors : κ.factors.val.length = tagging p ∧ ∀ x ∈ κ.factors.val, RedP x.1.val
/-- A value over P with its twin in K. -/
abbrev Twin := Six × K
def twin (x : seed_engine.prime.Six × seed_engine.k.K) : Twin := (elSix x.1, elK x.2)
/-- Residues modulo q and modulo P. -/
def resQ (l : List U32) : List Fq := l.map res
def resPs (l : List U64) : List Fp := l.map resP
def qBytes (l : List Fq) : Bytes := pack 23 (l.map ZMod.val)
/-- The point of b(D) + 1, from the products of a kit. -/
def failing (m : ℕ) (κ : items.Kit) (D : ℕ) : K := ∑ a ∈ Finset.range 64 with (verdict D ^^^ 1).testBit a, inE m (nats κ.products.val)[a]!

/-! ## Draws -/
/-- Code that reads a stream on from a place. -/
abbrev Draws := StateT ℕ Option
def nextK (t : Tape) : Draws K := fun i => some (kOf (read t i 32), i + 32)
def nextF (t : Tape) : Draws F := fun i => (manyBelowQ t 11 i).map fun a => (fOf a.1, a.2)
def nextSix (t : Tape) : Draws Six := fun i => (manyBelowWide t 6 i).map fun a => (sixFrom a.1, a.2)
/-- x plus σ times the next residues. -/
def padQ (t : Tape) (σ : ℤ) (x : List Fq) : Draws (List Fq) := fun i =>
  (manyBelowQ t x.length i).map fun a => (List.zipWith (fun (v : Fq) (π : ℕ) => v + σ * π) x a.1, a.2)
/-- The pads of holder j in a step under the digest d. -/
def padsOf (sh : key.Share) (layer : List Bytes) (S : ℕ) (d : Bytes) : Pads := ⟨bytes sh.group.kid.val, layer, sh.me.val, S, d⟩

end Refine.Serac
