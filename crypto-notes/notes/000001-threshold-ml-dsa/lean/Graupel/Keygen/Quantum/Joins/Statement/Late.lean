import Graupel.Keygen.Quantum.Statement.Late
import Graupel.Keygen.Joins.Statement.Many
/-! # Rounds 23 to 32 followed by any later game, against quantum adversaries

The games are those of Graupel.Keygen.Joins.Statement.Engine, Wire and Many, with their limits. The adversary calls the oracles of signing,
the streams of the coins, G for commitments and the further oracles of the later game in superposition, and its other moves are classical.
A later game F has further random oracles, which F.over ρ keeps in a table of its state. The claims ask that F answers each move that it marks
as a call of an oracle by at most one call and keeps its state. A game that marks no move meets this. The paper proofs have no form for any later
game. Answers, raised, Within and Carries in Claim, and Forms are the part to read first.

*What a later game may do.* A marked move may make no call and return any function of the state, stored secrets among them, and each solver
then computes it in superposition at no count. The laws of the further oracles are free, and the KEM, the PRF and the hash are played beside
them, so the terms have content only if these laws give no help, as uniform laws do. The adversary reaches a further oracle only through the moves
that F marks. The forms of this folder read no state at a marked move, and their one further oracle is uniform and marked.
*Born's rule.* The games of this file and the game after the ideal key generation keep the further oracles in a table, so their chances
are those of shadows, and Played in Claim reads the game of all rounds alone by Born's rule. The checks, the simulator and the terms are those
of Ideal and Late in the folder above, with their sizes and limits. No claim asks for a count of the calls of F. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Whole Links _root_.Graupel.Keygen.Joins
open Program (everyChance)
variable {O D α : Type} {RO : O → Type}

/-- F answers a marked move by at most one call of an oracle of signing or of a further oracle, with no draw. It may read its state, and it keeps it. -/
def Answers (F : Later O RO D α) (ρ : Routing O RO) : Prop :=
  ∀ x s, F.isOracle x → ∃ f, Law.Plain (fun _ => true) f 1 ∧ (F.answer x s).via ρ.route = (·, s) <$> f
/-- After the ideal key generation, B acts with q calls in superposition in d layers and h classical calls, and it sends M messages. -/
def Acting {F : After D α} (B : Keygen.Joins.Ideal.Adversary F) (q d h M : ℕ) : Prop :=
  Acts (Keygen.Joins.Ideal.isOracle F) q d h B ∧ ∀ t, Law.Calls (Keygen.Joins.Ideal.isMessage F) (B t) M

/-! ## Ideal channels -/
/-- **Games 4 to 8 hold for every program and every later game**, with any number of calls. -/
def ToIdeal : Prop := ∀ T N C loads (D α : Type) (F : After D α) (A : Whole.Joins.Adversary T N C loads F), T ≤ N → N ≤ 128 → #C < T →
  Whole.Joins.forge T N C loads F A ≤ Ideal.checks + price (Keygen.Joins.Ideal.chance T N C F (Whole.Joins.tied T N C loads F A))

/-! ## Real messages -/
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) {loads : Table → Prop} (F : After Λ.Hist α)
/-- The simulator of Late, on the steps of Joins.Statement.Wire. -/
def simulator : Layer Unit (Tamper.Named (Links.Joins.Call.Ans Λ F) Names) α Unit (Tamper.Named (Whole.Joins.Call.Ans F) Names) α where
  σ := Desk Λ
  Z := Late.Cell
  V := Late.Cell.Ans
  ν := Late.Cell.law
  first _ := (fun sealed => ((), false, Seat.blank,
    ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)) <$> sample (unif _)
  host
    | .inl (.inr (.inr (.inl x))), d => (·, d) <$> (Late.look C d.2.2 x).via fun z => .ask (.inr z) .ret
    | .inl (.inr (.inr (.inr (i, .reply p sealed tags)))), d => do
      let t ← (Late.fetch N C (Λ.sid (d.2.1 i).hist.1) d.2.2 (p.cut N)).via fun z => .ask (.inr z) .ret
      (Links.Joins.simulated T N C F (.inl (.inr (.inr (.inr (i, .reply p sealed tags))))) (d.1, d.2.1, t)).via fun z => .ask (.inl z) .ret
    | x, d => (Links.Joins.simulated T N C F x d).via fun z => .ask (.inl z) .ret
  last a _ := pure a
def simulate (A : Links.Joins.Adversary Λ T N C loads F) : Whole.Joins.Adversary T N C loads F := (simulator T N C F).run A
variable (loads) in
/-- The guess of session number g among Q, with the secret streams of the other sessions private. -/
def guesser (Q g : ℕ) : Layer Unit (Tamper.Named (Links.Joins.Among.Ans Λ F) Names) α Unit (Tamper.Named (Links.Joins.Call.Ans Λ F) Names) α :=
  ⟨Λ.Name × List (Λ.Name × Option (Links.Joins.Sitting Λ)), _, _, Tools.Secret.dist Λ, fun _ => pure ((), default, []),
    Links.Joins.guessing Λ T N C loads F Q g, fun a _ => pure a⟩
variable {F}
/-- The calls in superposition in the game with one session. -/
def single (x : Links.Joins.Call Λ F ⊕ Names) : Bool := Links.Joins.isOracle x || Links.Joins.isHash x
/-- The calls in superposition in the game with many sessions, and its moves. Names of sessions are neither. -/
def shared : Links.Joins.Among Λ F ⊕ Names → Bool | .inl (.pub _) => true | .inl (.later x) => F.isOracle x | _ => false
def moves : Links.Joins.Among Λ F ⊕ Names → Bool | .inl (.within ..) | .inr _ => true | .inl (.later x) => !F.isOracle x | _ => false
/-- The chance x on ideal channels under the root of Late, and the same root at 0 for a store in a second session. -/
def raised (x : ℝ) (q d k M : ℕ) : ℝ := (√(x + Late.extra q d k M) + Late.root q d k M) ^ 2 + (√(Late.extra q d k M) + Late.root q d k M) ^ 2
abbrev Later.Always (p : ∀ (Λ : Tools) (_ _ : ℕ) (_ : Finset Party) (_ : Table → Prop) (α : Type), After Λ.Hist α → Prop) : Prop :=
  ∀ (Λ : Tools) T N C loads (O α : Type) (RO : O → Type) (F : Later O RO Λ.Hist α) ρ, Answers F ρ → p Λ T N C loads α (F.over ρ)
/-- **On a random function, a win on real messages is a win on ideal channels.** -/
def OnRandom : Prop := Later.Always fun Λ T N C loads _ F => ∀ (A : Links.Joins.Adversary Λ T N C loads F) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → Acts single q d h A → Sends single A M →
  Near ((Links.Joins.wire Λ T N C loads F).chance N C A) (Whole.Joins.forge T N C loads F (simulate T N C F A)) (Late.root q d h M) (Late.extra q d h M)
/-- **Many sessions over the ideal engine.** -/
def Many : Prop := Later.Always fun Λ T N C loads _ F => ∀ Q (A : (Links.Joins.many Λ T N C loads F Q).Adversary) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → Acts shared q d h A → Law.Calls moves (A ()) M → everyChance (Links.Joins.many Λ T N C loads F Q) N C A ≤
    ∑ g ∈ range Q, raised (Whole.Joins.forge T N C loads F (simulate T N C F (Links.Joins.atRun g A))) q d (h + 131 * M) M
/-- **The three reductions pass calls, and they keep the counts.** A routine passes one call on or makes two private calls at most. The
named layers make 516, 259 and 3 calls for each step, which compose to 4,141 for each message. The count h + 137 M is that of Acts. It bounds gains
and no cost, and the bound of the later game is read at it. The roots in Many take h + 131 M, the count after the guess alone. -/
def Named : Prop := ∀ (Λ : Tools) T N C loads (α : Type) (F : After Λ.Hist α),
  let L := Whole.Joins.toIdeal T N C loads F
  (Passes L (Whole.Joins.isOracle F) (Keygen.Joins.Ideal.isOracle F) 1 3 3 ∧ L.Profile (Whole.Joins.isOracle F) (Keygen.Joins.Ideal.isOracle F) (max · 1)) ∧
  (Passes (simulator T N C F) single (Whole.Joins.isOracle F) 2 259 1 ∧ (simulator T N C F).Profile single (Whole.Joins.isOracle F) (max · 2)) ∧
  ∀ Q g, Is (guesser T N C loads F Q g) (Links.Joins.atRun (T := T) (N := N) (C := C) (loads := loads) (Q := Q) g) shared single 0 516 1 ∧
    ∀ (A : (Links.Joins.many Λ T N C loads F Q).Adversary) q d h M, Acts shared q d h A → Law.Calls moves (A ()) M →
      Acting (Whole.Joins.tied T N C loads F (simulate T N C F (Links.Joins.atRun g A))) q d (h + 137 * M) (M + 1)
/-- At 2 ^ 128 calls in 2 ^ 64 layers, k ≤ 2 ^ 90 and 2 ^ 64 messages, the two roots cost a factor 1 + 2 ^ (-20) and a term 2 ^ (-159). The bound
takes k = h + 131 M. At k = 2 ^ 128 the second root alone is above 2 ^ (-122). -/
def Figure : Prop := ∀ (q d k M : ℕ) (x : ℝ), q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → k ≤ 2 ^ 90 → M ≤ 2 ^ 64 → 0 ≤ x →
  raised x q d k M ≤ (1 + 1 / 2 ^ 20) * x + 1 / 2 ^ 159
end Graupel.Keygen.Quantum.Joins
