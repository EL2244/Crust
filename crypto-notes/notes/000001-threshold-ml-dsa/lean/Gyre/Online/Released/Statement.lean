import Gyre.Online.Statement
/-! # Strong unforgeability when only opened signatures count as given

The strong game of `Gyre.Online` counts the signature of every accepted attempt as given. A protocol opens the mask `m` of an
accepted attempt in a later step, and may never open it: the adversary stops the attempt, or another attempt of the set was
accepted first. Here an attempt shows its view alone, a second call opens its mask, and a signature counts as given only once
its mask is open. The forger may choose which masks to open after it has seen the views.

A view reads the masks only through `A m - m'`, so to output the signature of an accepted attempt whose mask stays shut is to
find `m` from that value. The claim adds one more term of ML-DSA-65's own MLWE instance for each attempt, and the chance that
a uniform vector lies near the lattice.

A signature on a message whose attempts were all rejected or left shut also wins here. The reduction asks the stock signer when
an attempt starts, so the target is its strong game. This file covers the online game with an ideal preparation.
`Gyre.Circuit.Released` carries the claim to the circuit over the arithmetic black box, and `Gyre.Engine.Strong` to parties. -/
noncomputable section
namespace Gyre.Online.Released
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-- A call starts an attempt, or opens the mask of the attempt with this number. -/
abbrev Call := Ask ⊕ ℕ
/-- A start shows the view. An opening shows the mask, or nothing. -/
abbrev Call.Reply : Call → Type := Two (fun _ => View) fun _ => Option (Vec 5 ℤ)
/-- An attempt with its message, all that it can show, its signature, and whether its mask was asked for. -/
structure Entry where (msg : Bytes) (shown : Shown) (sig : Option Sig) (opened : Bool)

/-- Marks the calls that start an attempt. -/
def isStart {Q : Type} : Q ⊕ Call → Bool | .inr (.inl _) => true | _ => false

variable (W : World)
/-- A forger calls the oracles, starts attempts and opens masks. -/
abbrev Forger := Key → Prog (W.Q ⊕ Call) (Two W.R Call.Reply) (Bytes × Sig)
/-- The forger starts at most `N` attempts. It may ask for masks as often as it likes. -/
def Starts (B : Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls isStart N
/-- Opens the mask of attempt `i`. A rejected attempt has none. -/
def openAt (i : ℕ) (es : List Entry) : Option (Vec 5 ℤ) × List Entry :=
  (es[i]?).elim (none, es) fun e => (e.shown.2, es.set i { e with opened := true })
/-- Runs a forger under the key `s`, and gives its output with the attempts, oldest first. -/
def run (B : Forger W) (a : Rho × Mat) (s : Pair) (answer : ℕ → Vec 6 Fq → Bytes → W.Prog (Shown × Option Sig)) :
    W.Prog ((Bytes × Sig) × List Entry) :=
  (B (a, image a.2 s)).serve (fun
    | .inl y, es => (·, es) <$> call y
    | .inr (.inl (d, m)), es => do
      let r ← answer es.length d (← digest W.hash (.of a (image a.2 s)) m)
      pure (r.1.1, es ++ [⟨m, r.1, r.2, false⟩])
    | .inr (.inr i), es => pure (openAt i es)) []
/-- The forger wins with a valid pair of message and signature that no opened attempt gave. -/
def game (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let ((m, σ), es) ← run W B a s fun _ d mu => attempt W.hash a.2 s d mu
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ ¬ ∃ e ∈ es, e.opened ∧ e.msg = m ∧ e.sig = some σ)

/-- The forger of the online game. It keeps each mask until it is asked for. -/
def toOnline (B : Forger W) : Online.Forger W := fun pk =>
  Prod.fst <$> (B pk).serve (σ := List Shown) (fun
    | .inl y, xs => (·, xs) <$> call (R := Two W.R fun _ => Shown) (Sum.inl y)
    | .inr (.inl x), xs => (fun r => (r.1, xs ++ [r])) <$> call (R := Two W.R fun _ => Shown) (Sum.inr x)
    | .inr (.inr i), xs => pure ((xs[i]?).bind (·.2), xs)) []
/-- The mask that a response `z` implies beside a view. -/
def implied (v : View) (z : Vec 5 Fq) : Vec 5 Fq := fun i => (((v.2.1 i).val / 8 : ℕ) : Fq) - 523776 - z i
/-- `x` is short, and `A x` lies near `b`. -/
def Near (A : Mat) (b : Vec 6 Fq) (x : Vec 5 Fq) : Prop := size (centred x) ≤ 288 ∧ size (centred (A.app x - b)) ≤ 9
/-- The distinguisher for attempt `τ`. It makes its own key and runs every other attempt itself. Attempt `τ` reads the widened
sample, so its mask is unknown. It accepts if that mask was never asked for and the forged response explains the sample. -/
def toSearch (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key; let e ← sample widening
  let b' := b + image a.2 e
  let ((_, σ), es) ← run W B a s fun j d mu =>
    if j = τ then (fun x => ((x.1, none), none)) <$> view W.hash a.2 s b' d mu else attempt W.hash a.2 s d mu
  pure (∃ x ∈ es[τ]?, ¬ x.opened ∧ Near a.2 b' (implied x.shown.1 σ.z))

/-- A win here is a win in the strong online game, or it solves MLWE for the masks of one attempt, up to `2^-13000` an attempt
for a uniform vector near the lattice (a count gives about `2^-17060`). The forger of the online game starts as many attempts. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)), Starts _ B N →
  let W : World := .plain H expandA
  W.Pr (game W B) ≤ W.Pr (Online.game W true (toOnline W B)) + ∑ τ ∈ range N, W.mlwe65 (toSearch W B τ) + N / 2 ^ 13000 ∧
  Online.Starts W (toOnline W B) N
/-- Down to the strong unforgeability of the stock signer, with all of `t` public and `L ≥ 6` passes, at two terms of ML-DSA-65's own
MLWE instance for each attempt. The term in `fine` is small in the mean for a uniform matrix, and for a fixed ExpandA its
smallness is a premise. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (game W B) ≤ W.suf65 true L (toStock W L (toOnline W B)) +
    ∑ τ ∈ range N, (W.mlwe65 (toMlwe W true L (toOnline W B) τ) + W.mlwe65 (toSearch W B τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000
end Gyre.Online.Released
