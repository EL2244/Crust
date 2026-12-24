import Glaze.Falls.Statement.Pads
import Glaze.Falls.Statement.Rows

/-!
# Late pads and rows in one game

This file joins late pads and rows, the two parts on the lasting key under falls. A fresh row may hold pads of its prover, as the
places `Y + ζ` and `ζ'` of a group do, and one row may hold pads of several labels. A fall shows edges and leaves together. In
the ideal system the simulator of zero sums draws the edges, the sum of a handed polynomial is a claim that the opening
names, and rows are read when their prover falls, on the edges that show then. `BlindClaim` says what this system reads.

What the model takes and leaves, beside the lists in `Statement.Pads` and `Statement.Rows`.
* A *claim* is a function of the masked messages of the prover, such as `⟨ξ, ω_j⟩` in Check, or a constant. The premise
  `TrueClaims` says that each claim is the sum of the handed polynomial at all values of the edges. An honest call of Check meets it.
* The simulator is told each claim, and a claim may hold values, as the constant of the early test does. So the claim shows that
  nothing of a standing party shows beyond weights, maps, claims, keys on lasting rows and closing sums. That these hide a value is outside.
* Sums of covers and lasting rows read no late pad.
* The part of `h` in its own test is a send like the others. Its message shows here, which gives the environment more.
* No offset is added to a closing sum. The join with Corollary Z1 of proofs/adaptive-tools.md, on offsets, is not claimed.
* Not in Lean: that the steps of the late form are such acts (labels, the single chain, gates, seals and runs that never
  open), leaves of proofs, bytes and rejection, the event on hidden leaves, the games that lead from the protocol to this model and quantum queries.
-/

noncomputable section

namespace Glaze.Falls.Joined

open Finset Polynomial Adaptive
open scoped Classical

variable {N : ℕ} {F Pair Digit Row Cover A B Γ : Type} [Field F] [AddCommGroup Γ]

/-- An act on pads, where a corruption is a fall, or an act on rows. A row is a function of the pads of its prover. -/
inductive Act (s : Rows.Setting N F Pair Digit) (Row Cover A B Γ : Type) [AddCommGroup Γ]
  | pad (a : Pads.Act N A B Γ)
  | look (p : Pair)
  | row (p : Pair) (r : Row) (g : (A ⊕ B → Γ) → degreeLT F s.k)
  | cover (p : Pair) (m : Cover) (σ : F)
  | opens (p : Pair) (m : Cover) (W : Row → degreeLT F s.k) (L : degreeLT F (2 * s.k - 1)) (T : s.Col → F)
      (claim : (A ⊕ B → Option Γ) → F)

variable {s : Rows.Setting N F Pair Digit}

/-- An output of the pads beside an output of the rows. -/
abbrev Out (s : Rows.Setting N F Pair Digit) (Row Cover A B Γ : Type) := Pads.Out N A B Γ × Rows.Out s Row Cover
/-- Edges and leaves. -/
abbrev Tape (s : Rows.Setting N F Pair Digit) (Row Cover A B Γ : Type) := Pads.Tape N A B Γ × Rows.Tape s Row Cover

/-- The act that the pads get. -/
def Act.toPad : Act s Row Cover A B Γ → Option (Pads.Act N A B Γ)
  | .pad a => some a
  | _ => none

/-- The act that the rows get, if `π j` are the pads of party `j`. -/
def Act.toRow (π : Fin N → A ⊕ B → Γ) : Act s Row Cover A B Γ → Option (Rows.Act s Row Cover)
  | .pad (.pad (.corrupt j)) => some (.fall j)
  | .pad _ => none
  | .look p => some (.look p)
  | .row p r g => some (.row p r (g (π (s.prover p))))
  | .cover p m σ => some (.cover p m σ)
  | .opens p m W L T _ => some (.opens p m W L T)

/-- The message that party `j` sent under a label. -/
def sent : List (Pads.Act N A B Γ × Pads.Out N A B Γ) → Fin N → A ⊕ B → Option Γ
  | [], _, _ => none
  | (.pad (.send i k _), .message m) :: v, j, ℓ => if i = j ∧ k = ℓ then some m else sent v j ℓ
  | _ :: v, j, ℓ => sent v j ℓ

/-- The pads of party `j` on the edges that its fall showed, and zero if it has not fallen. -/
def shownPads (S : A ⊕ B → Finset (Fin N)) : List (Pads.Act N A B Γ × Pads.Out N A B Γ) → Fin N → A ⊕ B → Γ
  | [], _ => 0
  | (.pad (.corrupt i), .masks e) :: v, j => if i = j then fun ℓ => ∑ x ∈ S ℓ, ((e ℓ x).1 - (e ℓ x).2) else shownPads S v j
  | _ :: v, j => shownPads S v j

variable [Fintype Digit] [Fintype Row] (S : A ⊕ B → Finset (Fin N))

/-- The real system: real pads, and real rows on these pads. -/
def real : System (Act s Row Cover A B Γ) (Out s Row Cover A B Γ) (Tape s Row Cover A B Γ) := fun as a t =>
  let π := fun j ℓ => ZeroSum.pad S t.1 ℓ j
  ((a.toPad.map fun x => Pads.real S (as.filterMap Act.toPad) x t.1).getD .nothing,
    ((a.toRow π).map fun y => Rows.real (as.filterMap (Act.toRow π)) y t.2).getD .nothing)

/-- The leak of the rows on the pads `π`. -/
def rowLeak (π : Fin N → A ⊕ B → Γ) (as : List (Act s Row Cover A B Γ)) (a : Act s Row Cover A B Γ) : Rows.Leak s Row Cover :=
  ((a.toRow π).map (Rows.leak (as.filterMap (Act.toRow π)))).getD .nothing

/-- At an opening the claim on the messages `v` takes the place of the sum. -/
def claimed (v : List (Pads.Act N A B Γ × Pads.Out N A B Γ)) : Act s Row Cover A B Γ → Rows.Leak s Row Cover → Rows.Leak s Row Cover
  | .opens _ _ _ _ _ claim, .opens p m W _ keys => .opens p m W (claim (sent v (s.prover p))) keys
  | _, l => l

/-- What the simulator of rows is told in the ideal system. It reads outputs of the ideal pads, and no edge that has not shown. -/
def idealLeak (t : Pads.Tape N A B Γ) (as : List (Act s Row Cover A B Γ)) (a : Act s Row Cover A B Γ) : Rows.Leak s Row Cover :=
  let v := replay (Pads.ideal S) t ((a :: as).filterMap Act.toPad)
  claimed v a (rowLeak (shownPads S v) as a)

/-- All such leaks. -/
def idealLeaks (t : Pads.Tape N A B Γ) : List (Act s Row Cover A B Γ) → List (Rows.Leak s Row Cover)
  | [] => []
  | a :: as => idealLeak S t as a :: idealLeaks t as

/-- The ideal system: ideal pads, and the simulator of rows. -/
def ideal : System (Act s Row Cover A B Γ) (Out s Row Cover A B Γ) (Tape s Row Cover A B Γ) := fun as a t =>
  ((a.toPad.map fun x => Pads.ideal S (as.filterMap Act.toPad) x t.1).getD .nothing,
    Rows.simulator (idealLeaks S t.1 as) (idealLeak S t.1 as a) t.2)

/-- Each claim is true: on all edges, the claim on the real messages is the sum of the handed polynomial. -/
def TrueClaims : List (Act s Row Cover A B Γ) → Prop
  | [] => True
  | a :: as => TrueClaims as ∧ ∀ t, let l := rowLeak (fun j ℓ => ZeroSum.pad S t ℓ j) as a
      claimed (replay (Pads.real S) t (as.filterMap Act.toPad)) a l = l

set_option synthInstance.maxSize 1024 in
/-- **Pads and rows joined.** An event with true claims that leaves a standing party in each set has the same chance in the real system
and in the ideal one, for each environment. -/
def Claim : Prop :=
  ∀ (N : ℕ) (F Pair Digit Row Cover A B Γ : Type) [Field F] [Fintype F] [Fintype Pair] [Fintype Digit] [Fintype Row]
    [Fintype Cover] [Fintype A] [Fintype B] [AddCommGroup Γ] [Fintype Γ] (s : Rows.Setting N F Pair Digit)
    (S : A ⊕ B → Finset (Fin N)) (env : Env (Act s Row Cover A B Γ) (Out s Row Cover A B Γ)) (n : ℕ)
    (W : List (Act s Row Cover A B Γ × Out s Row Cover A B Γ) → Prop), s.Fits →
    (∀ v, W v → TrueClaims S (v.map Prod.fst) ∧ ∀ ℓ, ∃ j ∈ S ℓ, j ∉ Pads.fallen ((v.map Prod.fst).filterMap Act.toPad)) →
    chance (real S) env n W = chance (ideal S) env n W

/-- An act with values erased: the value of a send, and for a prover outside `C` its row, the sum of its cover and its lasting
part, of which the keys stay. -/
def Act.blank (C : Finset (Fin N)) : Act s Row Cover A B Γ → Act s Row Cover A B Γ
  | .pad (.pad (.send i ℓ _)) => .pad (.pad (.send i ℓ 0))
  | .row p r g => .row p r (if s.prover p ∈ C then g else 0)
  | .cover p m σ => .cover p m (if s.prover p ∈ C then σ else 0)
  | .opens p m W L T claim => if s.prover p ∈ C then .opens p m W L T claim
      else .opens p m W 0 (fun c => T c - s.ι (s.Δ p c) * L.1.eval (s.col c)) claim
  | a => a

/-- **What the ideal system reads.** Let two lists of acts agree once the values of all sends, and the rows, sums of covers and
lasting parts of provers that never fall, are erased. Let the functionality of zero sums report the same on both. Then the
ideal system gives the same outputs on all coins. -/
def BlindClaim : Prop :=
  ∀ (N : ℕ) (F Pair Digit Row Cover A B Γ : Type) [Field F] [Fintype Digit] [Fintype Row] [AddCommGroup Γ]
    (s : Rows.Setting N F Pair Digit) (S : A ⊕ B → Finset (Fin N)) (as as' : List (Act s Row Cover A B Γ)),
    let C := Pads.fallen (as.filterMap Act.toPad)
    as.map (Act.blank C) = as'.map (Act.blank C) →
    ZeroSum.leaks S 0 (Pads.padActs (as.filterMap Act.toPad)) = ZeroSum.leaks S 0 (Pads.padActs (as'.filterMap Act.toPad)) →
    ∀ t, (replay (ideal S) t as).map Prod.snd = (replay (ideal S) t as').map Prod.snd

end Glaze.Falls.Joined

end
