import Graupel.Adaptive.Keygen.Statement.ManyRounds
/-! # Many key generations on real messages: the guess among the runs of one party

In ManyRounds the tags of rounds 0 to 22 are public, so each run of each party can open a session alone. Here one set of names is
fixed ahead, without the default name. The adversary reads a tag between two honest parties only under a name of this set, and it
gives honest pairs no such name (Discreet). Then a last echo passes only on a digest whose first reply lists a run of each honest
party, but for a guess. So at most n sessions go on, and the cap Q plays no part. The bound is that of ManyRounds at Q = n, with
T n terms after the engine, plus 2 ^ (-191) at 2 ^ 64 messages.

*Limits.* This narrows the class of adversaries of ManyRounds, and Uncapped uses it for the adversary behind the layer for keys. Tags
are uniform values on replies before the hash, so the new term pays for no hash and no key. No claim bounds what the filter takes.
The cap n on starts stays. With public tags no claim removes the cap Q. The remarks of ManyRounds hold here too, but for those on
public tags and on this cap. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.ByRuns
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (checks price)
open Graupel.Keygen.Program (layout rules draw)
open Net (Seat rivals)
open Rounds (Joint tosses)
variable (T : ℕ) {N : ℕ} (J : Joint N) {E : Evaluator} (F : Primitives E)

variable (shown : J.KeyName → Prop)
/-- A move that is allowed while the parties of C have fallen. A look at a tag of two honest parties needs a shown name, and a reply
gives no shown name for an honest peer. -/
def Fitting (C : Finset Party) : Move T J F → Prop
  | .early (.look z) => shown z.1.1 ∨ z.2.2.1.party ∈ C ∨ z.2.2.2.1.party ∈ C
  | .early (.reply j _ _ _ _ names) => ∀ k : Seat N, k ≠ j → k.party ∉ C → ¬ shown (names k.party)
  | _ => True
def downed : (x : Move T J F) → x.Ans → Finset Party → Finset Party
  | .fall i, r, C => if r.isSome then insert i C else C
  | _, _, C => C
/-- The program makes allowed moves alone. -/
def Discreet {α : Type} : Finset Party → Prog (Move T J F) (Move.Ans T J F) α → Prop
  | _, .ret _ => True
  | C, .draw _ k => ∀ b, Discreet C (k b)
  | C, .ask x k => Fitting T J F shown C x ∧ ∀ r, Discreet (downed T J F x r C) (k r)
/-- The adversary, where the other looks and replies are refused. -/
def narrowed (A : Adversary T J F) : Adversary T J F := fun s => Prod.fst <$> (A s).serve (fun
  | .early (.look z), C => (·, C) <$> if Fitting T J F shown C (.early (.look z)) then call (Move.early (.look z)) else pure (some none)
  | .early (.reply j i r x t k), C => (·, C) <$>
      if Fitting T J F shown C (.early (.reply j i r x t k)) then call (Move.early (.reply j i r x t k)) else pure (some none)
  | x, C => (fun r => (r, downed T J F x r C)) <$> call x) (∅ : Finset Party)
/-- **The cap plays no part**, but for two guesses of a tag for each last echo. -/
def Uncaps : Prop := Always fun T _ J loads _ F c n Q A _ _ M _ => ∀ shown, ¬ shown default → (∀ s, Discreet T J F shown ∅ (A s)) → n ≤ Q →
  forge T J loads F c n Q A ≤ forge T J loads F c n n A + 2 * M / 2 ^ 256
/-- Each adversary meets the premise after the filter, with the same counts. -/
def Filters : Prop := Always fun T _ J _ _ F _ _ _ A qH q M m => ∀ shown,
  (∀ s, Discreet T J F shown ∅ (narrowed T J F shown A s)) ∧ Counted T J F (narrowed T J F shown A) qH q M m
/-- **Many key generations with a guess among n**, for each cap from n on. -/
def Holds (b : Net.Bound) : Prop := Always fun T N J loads E F c n Q A qH q M m => ∀ shown ε, ¬ shown default →
  (∀ s, Discreet T J F shown ∅ (A s)) → n ≤ Q → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  forge T J loads F c n Q A ≤ 2 * M / 2 ^ 256 + ∑ h : Seat N with h.val < T,
    let ρ := rules N N (rivals N h) 0 n; let P := (draw (after T J loads F c n h) N N (rivals N h) 0).after layout; let B := cell T J loads F c n n h A
    tosses q m + P.trapdoorTerms ρ B + Moulin.Engine.soundnessError n + Moulin.Engine.factor n * (P.hidingTerms ρ B + ∑ g ∈ range n,
      (Keygen.Links.guesses (q + 128 * M) M + checks (qH + 16390 * M) + price (b T N F c ε (forger T J loads F c n n h g A) (qH + 16390 * M) (M + 1))))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))
end Graupel.Adaptive.Keygen.ManyRounds.ByRuns
