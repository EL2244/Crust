import Rime.Counted.Proof.Answers.MainRun
import Rime.Counted.Proof.Answers.Sha
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Classical Cost.Val Common Rime.Keygen
open Rime
open Common (Bytes Out Prog call)
open Rime.Shake (Hash Ans spot)
variable (x : Caps) {Q' α : Type} {R' : Q' → Type}

abbrev Cells := Share.Stem x.ρ × Seed → Option (Dig × Masked.Wraps x.ρ)
structure Seen where (d : Keygen.Data x.G) (gid : Option Dig) (cells : Cells x) (g : Option Constants.Table) (set : Core.Cover)
variable {x}
def own (p : Own x α) : Low x R' α := p.via fun z => call (R := Two R' (Piece.Ans x.L)) (.inr z)
def hostOf (up : Bool) (s : Seen x) (below : Bytes → Low x R' Out) : (z : Ora x.T) → Low x R' z.Ans
  | .s p => if up then own ((Share.reads (W := x.W) call true s.cells p).via (sideWay x)) else own (oraWay x false (.s p))
  | .f y => if up then (Core.read s.g s.set y).via below else own (oraWay x false (.f y))
  | z => own ((ask (G := x.G) x.U x.dl (if up then 13 else 10) (s.d.box x.T) z).via (boxWay x up))
def fatOf (up : Bool) (s : Seen x) (below : Bytes → Low x R' Out) (y : Bytes) : Low x R' (B x.L) :=
  .ask (.inr (.str y)) fun o => (fun r => x.C.fill (x.C.sort y) r o) <$> hostOf up s below (x.C.sort y)
structure Seen.Inv (up : Bool) (s : Seen x) : Prop where
  (table : s.g = none) (set : ∀ y, s.set y ≠ none → y.length = 832) (cells : ∀ g i d, s.cells ((g, i), d) ≠ none → s.gid = some g)
  (low : ¬ up → s.gid = none ∧ s.set = fun _ => none)
def strN (y : Bytes) : Low x R' (B x.L) := .ask (.inr (.str y)) .ret
def digP (u : ℕ) : Low x R' ℕ := (fun o => pb o % 2 ^ 512) <$> strN (bytesAt 186 u).bytes
def longP (k : Val) : Low x R' ℕ := .ask (.inr (.long k)) fun o => .ret (pb o)
def cellOf (s : Seen x) (i u : ℕ) : ℕ := s.gid.elim 0 fun g => partyOf x i 0 fun j =>
  (s.cells ((g, j), bytesAt 48 u)).elim 0 fun a => 2 * pack (Whole.packMasked (W := x.W) (.commit g j (bytesAt 48 u)) a) + 1
def imageOf (d : Keygen.Data x.G) : ℕ := (d.image.map (imageBytes x)).elim 0 pack
def partsOf (sis : Bool) (s : Seen x) (y : Bytes) (o : B x.L) : ℕ → ℕ :=
  parted s.d s.gid (pb o % 2 ^ 512) (short (pack y) 6657) (if sis ∧ typed x y then 1 else 0)
def altOn (up : Bool) (s : Seen x) (below : Low x R' ℕ) (σ : ℕ → ℕ) : Low x R' ℕ :=
  let M := spec x.ρ.n up (pars x); let rest := restP M σ (imageOf s.d) below (cellP M σ longP)
  if up then altP M σ rest (cellOf s (σ 48) (σ 49)) else rest
def thinOf (up sis : Bool) (s : Seen x) (below : Bytes → Low x R' Out) (y : Bytes) : Low x R' (B x.L) :=
  (strN y).bind fun o => (play digP (partsOf sis s y o) (tabled s.d s.set) 0 (prog x.ρ.n up sis (pars x)) fun _ => 0).bind fun σ =>
    bytesAt x.L <$> mainP (spec x.ρ.n up (pars x)) σ (altOn up s (pb <$> below y) σ) (pb o)
end Rime.Counted.Answers
