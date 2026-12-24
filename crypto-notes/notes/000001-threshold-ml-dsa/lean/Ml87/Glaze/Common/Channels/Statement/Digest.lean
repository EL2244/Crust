import Ml87.Glaze.Common.Channels.Statement
-- A copy of `Common.Channels.Statement.Digest`, cut to what is used here, with no constant changed.
/-! # The running digest

Parties do not hash a whole view at once. A digest starts at the hash of the session's name and takes in each common part
of a reply. `MoulinUnaided/Statement/EngineWire` reads both definitions. This file holds no claim. -/
noncomputable section
namespace Common.Channels
open Classical
variable {S C D : Type} (h : S ⊕ D × C → D)

/-- The digest of the name `s` and the common parts so far, newest first. The two kinds of input carry different labels. -/
def chain (s : S) : List C → D
  | [] => h (.inl s)
  | c :: l => h (.inr (chain s l, c))
/-- The input of the last call of the hash. -/
def lastInput (s : S) : List C → S ⊕ D × C
  | [] => .inl s
  | c :: l => .inr (chain h s l, c)
end Common.Channels
