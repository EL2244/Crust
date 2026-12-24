import Common.Oracle
/-! # Echo tags show who echoed

An input names the echo, its sender and receiver, the digest and the value. The two honest ends share a random function.
The sender makes the tag, and the receiver tests a tag that the coordinator hands to it. In the ideal form a tag passes
only if the sender made it on the same input. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Classical Function

/-- The value at `x` of a table whose entries are drawn from `μ` as they are read. -/
def value {X Y : Type} (μ : PMF Y) (T : X → Option Y) (x : X) : PMF (Y × (X → Option Y)) :=
  ((T x).elim μ .pure).map fun y => (y, update T x (some y))
/-- The chance that `A` returns true beside the host `h`. -/
def wins {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (A : Prog Q R Prop) : ENNReal :=
  (lawWith h A s).map Prod.fst True

namespace Tags
variable {X Tag : Type} [Fintype Tag] [Inhabited Tag]
inductive Call (X Tag : Type) | make (x : X) | test (x : X) (t : Tag)
abbrev Call.Ans : Call X Tag → Type | .make _ => Tag | .test .. => Prop
/-- The real test reads the function. The ideal test looks among the tags that were made. -/
def host (real : Bool) : (c : Call X Tag) → (X → Option Tag) → PMF (c.Ans × (X → Option Tag))
  | .make x, T => value (unif Tag) T x
  | .test x t, T => if real then (value (unif Tag) T x).map fun r => (r.1 = t, r.2) else .pure (T x = some t, T)
/-- **Echoes.** A program that makes `n` tests gains `n / |Tag|` at most from the real form. -/
def Claim : Prop := ∀ (X Tag : Type) [Fintype Tag] [Inhabited Tag] (A : Prog (Call X Tag) Call.Ans Prop) (n : ℕ),
  A.Calls (· matches .test ..) n →
  wins (host true) (fun _ => none) A ≤ wins (host false) (fun _ => none) A + n / Fintype.card Tag
end Tags
end MoulinUnaided.EngineWire
