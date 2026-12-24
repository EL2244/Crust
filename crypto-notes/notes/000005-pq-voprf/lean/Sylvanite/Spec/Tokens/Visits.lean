import Sylvanite.Spec.Tokens.Ind
import Sylvanite.Spec.Tokens.Lists
/-! Readings of a clock, the cells of a client and the piles of its wallet, for Spec/Tokens/Desk.lean. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Visits
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind Ind

/-- The tokens of a cell have one digest and one value of the extensions. -/
abbrev Head := Bytes × Bytes

noncomputable def heads (c : accept.Config) : List Head :=
  let c := cfgV (completed c); c.cells.map fun x => (Client.digest c x, x.ext)
/-- A batch: its cell, and the end of the period in which it is shown. -/
abbrev Pile := Head × ℕ
def pileOf (x : Blank) : Pile := ((x.inp.digest, x.ext), x.ends)

/-- A clock that leads the time by `ahead`, read with the error `jitter`. -/
def reading (t ahead jitter : ℕ) : U64 := ⟨BitVec.ofNat 64 (t + ahead + jitter)⟩

end Sylvanite.Tok.Visits
