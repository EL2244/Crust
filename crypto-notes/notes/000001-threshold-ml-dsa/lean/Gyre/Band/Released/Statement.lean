import Gyre.Band.Statement
/-! # Wide masks: strong unforgeability when only opened signatures count as given

The strong game of `Gyre.Band` counts the signature of every accepted attempt as given. A protocol opens the mask `m` of an accepted
attempt in a later step, and may never take it: the adversary stops the attempt, or another attempt of the set was accepted
first. Here an attempt shows its view and the masks on its band, a second call opens `m`, and a signature counts as given only
once `m` is open. The forger may choose which masks to open after it has seen the views.

To output the signature of an accepted attempt whose mask stays shut is to guess that mask. The masks outside the band take
far more values than a view can pin down, so a count bounds the chance by `2^-2000` an attempt. The count holds for every matrix.

Terms are those of `Gyre.Band`. The game is its ideal attempt, with no parties: `Gyre.Band.Circuit.Released` carries it to the
circuit, and `Gyre.Band.Engine.Strong` to the engine. The target is the stock game with `t` given. For a fixed ExpandA the
smallness of the statistical term is a premise. -/
noncomputable section
namespace Gyre.Band.Released
open Classical Finset Common Common.Regularity
open Gyre.Online (View Key Ask)
open scoped BigOperators

/-- What an attempt shows before its last opening. -/
abbrev Early := View × Option Opened
def early (x : Shown) : Early := (x.1, x.2.1)
/-- A call starts an attempt, or opens the mask of the attempt with this number. -/
abbrev Call := Ask ⊕ ℕ
abbrev Call.Reply : Call → Type := Two (fun _ => Early) fun _ => Option (Vec 5 (Fin 32768))
/-- An attempt with its message, all that it can show, its signature, and whether its mask was asked for. -/
structure Entry where (msg : Bytes) (shown : Shown) (sig : Option Sig) (opened : Bool)
/-- Marks the calls that start an attempt. -/
def isStart {Q : Type} : Q ⊕ Call → Bool | .inr (.inl _) => true | _ => false

variable (W : World)
abbrev Forger := Key → Prog (W.Q ⊕ Call) (Two W.R Call.Reply) (Bytes × Sig)
/-- The forger starts at most `N` attempts. It may ask for masks as often as it likes. -/
def Starts (B : Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls isStart N
/-- Opens the mask of attempt `i`. An attempt that was not accepted has none. -/
def openAt (i : ℕ) (es : List Entry) : Option (Vec 5 (Fin 32768)) × List Entry :=
  (es[i]?).elim (none, es) fun e => (e.shown.2.2, es.set i { e with opened := true })
/-- Runs a forger under the key `s`, and gives its output with the attempts, oldest first. -/
def run (B : Forger W) (a : Rho × Mat) (s : Pair) : W.Prog ((Bytes × Sig) × List Entry) :=
  (B (a, image a.2 s)).serve (fun
    | .inl y, es => (·, es) <$> call y
    | .inr (.inl (d, m)), es => do
      let r ← attempt W.hash a.2 s d (← digest W.hash (.of a (image a.2 s)) m)
      pure (early r.1, es ++ [⟨m, r.1, r.2, false⟩])
    | .inr (.inr i), es => pure (openAt i es)) []
/-- The forger wins with a valid pair of message and signature that no opened attempt gave. -/
def game (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let ((m, σ), es) ← run W B a s
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ ¬ ∃ e ∈ es, e.opened ∧ e.msg = m ∧ e.sig = some σ)

/-- The forger of the game in which an attempt shows all at once. It keeps each mask until it is asked for. -/
def toBand (B : Forger W) : Band.Forger W := fun pk =>
  Prod.fst <$> (B pk).serve (σ := List Shown) (fun
    | .inl y, xs => (·, xs) <$> call (R := Two W.R fun _ => Shown) (Sum.inl y)
    | .inr (.inl x), xs => (fun r => (early r, xs ++ [r])) <$> call (R := Two W.R fun _ => Shown) (Sum.inr x)
    | .inr (.inr i), xs => pure ((xs[i]?).bind (·.2.2), xs)) []

/-- A win here is a win in the strong game of `Gyre.Band`, or a guess of a shut mask. -/
def Reduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger (.plain H expandA)), Starts _ B N →
  let W : World := .plain H expandA
  W.Pr (game W B) ≤ W.Pr (Band.game W true (toBand W B)) + N / 2 ^ 2000 ∧ Band.Starts W (toBand W B) N
/-- Down to the stock signer's strong unforgeability with `t` given, with statistical terms alone. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (game W B) ≤ W.suf65 true L (toStock W L (toBand W B)) +
    (𝔼 rho, min 1 (N * (irregular (expandA rho) + 7 / 4 * fine (expandA rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
    N / 2 ^ 2000
end Gyre.Band.Released
