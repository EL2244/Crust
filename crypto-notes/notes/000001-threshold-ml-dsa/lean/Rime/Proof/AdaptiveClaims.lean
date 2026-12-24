import Rime.Proof.Adaptive.MoveDefs
import Rime.Proof.Adaptive.NarrowSpec
import Rime.Proof.Shake.Spec
/-! # Rime: the claims under adaptive corruption

A view is a face of the oracles with its reduction, which guesses the final corrupt set. Guessed bounds the adaptive
win by the sum of the static wins of the reductions, with no other loss and no erasure. Factor gives this as a factor
on the largest static win: the number of sets of T - 1 parties for the weak win, and of sets of fewer than T parties
for the released win. Bound, Counted, Quantum and Printed join these with the static bounds, and sum over pairs of a
guess and a party outside it. If least holds, these are 6, 30 and 5 terms for the weak win at 2 of 3, 3 of 5 and 5 of 5,
and 9, 55 and 80 for the released win. The reductions end on typed oracles or on whole streams, so the bound with numbers of Rime.Statement
does not join these claims. There is no strong win. -/
open Rime.Bound
noncomputable section
namespace Rime.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- A guessed set and a party. -/
abbrev Guess (ρ : Row) := Finset (Fin ρ.n) × Fin ρ.n
/-- The adversary's face, the face of the static game in each world, the reduction, a cap on the calls that one reading of
an oracle by honest code takes there, and the right side of the static bound. -/
structure View (ρ : Row) (W : World ρ.n) where
  face : Face (signer ρ W)
  low : (cs : Guess ρ) → Face (signer ρ (recast W cs))
  reduce : Tests → (cs : Guess ρ) → Player face (Output ρ W) → Model.Player (low cs) (Output ρ (recast W cs))
  reads : ℕ
  side : (cs : Guess ρ) → PieceSet (setting ρ (recast W cs)) → Fin ρ.n → Choice → Bool →
    Model.Player (low cs) (Output ρ (recast W cs)) → Gains → ℕ → ℝ
/-- The view on typed oracles. -/
def points (ρ : Row) (W : World ρ.n) : View ρ W where
  face := typed _
  low _ := typed _
  reduce x cs A := guess (Φ := typed _) (fun z => call z) x (Moves.move cs A)
  reads := 1
  side _ := onTyped
variable (w : Encoding.Wire (setting ρ W))
/-- The view on SHAKE256 as bytes, with whole streams. -/
def strings : View ρ W where
  face := bytes (code w) true
  low cs := bytes (code (Moves.wire cs w)) true
  reduce x cs A := guess (Φ := bytes (code (Moves.wire cs w)) true) (code (Moves.wire cs w)).text x (Moves.carry cs A)
  reads := 1
  side _ C' ld y weak B := onBytes C' ld y weak B
/-- The view on both hashes, with whole streams. -/
def streams : View ρ W where
  face := Shake.full (code w)
  low cs := Shake.full (code (Moves.wire cs w))
  reduce x cs A := guess (Φ := Shake.full (code (Moves.wire cs w))) (Shake.text (code (Moves.wire cs w))) x (Moves.carry cs A)
  reads := 30
  side _ := Shake.onFull
/-- The view on SHAKE256 in which the adversary gets the bytes that the specification reads. The reduction still plays on
whole streams. -/
def cutStrings : View ρ W :=
  { strings w with face := bytes (code w) false, reduce := fun x cs A => (strings w).reduce x cs (wholeOf (code w) A) }
/-- The same on both hashes. -/
def cutStreams : View ρ W :=
  { streams w with face := both (code w), reduce := fun x cs A => (streams w).reduce x cs (fullOf (code w) A) }
variable {w}
/-- P holds of the view on typed oracles, and of the four views on bytes for each encoding that meets Wired. -/
def Views (P : View ρ W → Prop) : Prop :=
  P (points ρ W) ∧ ∀ w, Wired w → P (strings w) ∧ P (cutStrings w) ∧ P (streams w) ∧ P (cutStreams w)
/-- The chance that the reduction for the guess cs wins the static game. -/
def View.static (V : View ρ W) (x : Tests) (k : Counts) (least : Prop) (weak : Bool) (cs : Guess ρ)
    (A : Player V.face (Output ρ W)) : ℝ := Model.chance x (V.low cs) k least weak (V.reduce x cs A)
/-- A cap on the reduction's own oracle calls, for N moves of the adversary, corruptions among them. -/
def View.own (V : View ρ W) (N : ℕ) : ℕ := V.reads * Keygen.calls (setting ρ W) (Share.work ρ) N
/-- The guessed sets, each with a party outside it, which is h unless least holds. -/
def pairs (W : World ρ.n) (c : ℕ) (least : Prop) (weak : Bool) : Finset (Guess ρ) :=
  (guesses ρ.n c weak ×ˢ univ).filter fun cs => cs.2 ∉ cs.1 ∧ (least ∨ cs.2 = W.h)

/-- The adaptive win is at most the sum of the static wins of the reductions over the guessed sets. For the weak win c is
at most the number of parties. -/
def Guessed : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x c k least weak A, (weak = true → c ≤ ρ.n) →
  chance V.face x c k least weak A ≤ ∑ C ∈ guesses ρ.n c weak, V.static x k least weak (C, W.h) A
/-- The same as a factor on the largest static win, at c = T. -/
def Factor : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x k least A,
  (ρ.t ≤ ρ.n → chance V.face x ρ.t k least true A ≤
    ρ.n.choose (ρ.t - 1) * ⨆ C : {C : Finset (Fin ρ.n) // #C = ρ.t - 1}, V.static x k least true (C, W.h) A) ∧
  chance V.face x ρ.t k least false A ≤
    (∑ f ∈ range ρ.t, ρ.n.choose f : ℕ) * ⨆ C : {C : Finset (Fin ρ.n) // #C < ρ.t}, V.static x k least false (C, W.h) A
/-- The adaptive win is at most the sum over pairs of the static wins that count the runs of the pair's party. For the
weak win c is at most the number of parties. -/
def Parties : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x c k least weak A, (weak = true → c ≤ ρ.n) →
  chance V.face x c k least weak A ≤ ∑ cs ∈ pairs W c least weak, V.static x k False weak cs A
/-- The reduction sends at most the adversary's N moves, makes at most own N more oracle calls, and has the adversary's
gains under these calls. -/
def Costs : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x cs A N, Sends Sum.isLeft A N →
  Sends Sum.isLeft (V.reduce x cs A) N ∧
  (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (V.reduce x cs A i) (q + V.own N)) ∧
  ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (V.own N)).Bounds Sum.isLeft (V.reduce x cs A)
/-- If c is at most N and at most N - c of the N parties make more than qG runs, then each set of fewer than c parties
leaves out some party with at most qG runs. -/
def Heavy : Prop := ∀ (ρ : Row) (W : World ρ.n) (c : ℕ) (k : Counts) (s : Model.State ρ W) (D : Finset (Fin ρ.n)),
  #{j | k.qG < s.runs.countP (·.1 = j)} ≤ ρ.n - c → c ≤ ρ.n → #D < c → ∃ j ∉ D, s.runs.countP (·.1 = j) ≤ k.qG

/-- A claim on the adversaries and gains that meet P, at each allowed row and view, with fewer than T corruptions. The
chance is at most the sum over pairs of the static right sides at the reductions, under Fit for each pair, Tests.Ok,
Counts.Under and a cap N on moves. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ W : World ρ.n, Views fun V : View ρ W => ∀ (x : Tests) (k : Counts) least weak (y : Choice) (v : Gains) N A
    (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n), y.Ok → x.Ok ρ → k.Under W →
    (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) → P Sum.isLeft A v → Sends Sum.isLeft A N →
    chance V.face x ρ.t k least weak A ≤
      ∑ cs ∈ pairs W ρ.t least weak, V.side cs (C' cs) (ld cs) y weak (V.reduce x cs A) (v.under id (V.own N)) N
/-- The bounds for each program whose gains from oracle calls are at most v. Pos asks that four of the gains are not
negative. -/
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
/-- The bounds for a classical adversary with at most q oracle calls. -/
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bounds for a quantum adversary with q quantum calls in d layers and h classical calls. Its moves are classical,
and its chance is that of its shadow. -/
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The chance of a win with at most qH oracle calls by the adversary. -/
def printed (Φ : Face (signer ρ W)) (x : Tests) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (opening.via Φ.text) (host Φ x) fun (f : Output ρ W × ℕ) s =>
    (· && decide (f.2 ≤ k.qH)) <$> (final c k least weak f.1 s).via Φ.text).chance fun vk =>
    (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
/-- The adversary that stops with the output d in place of an oracle call past the first qH. -/
def capped {Φ : Face (signer ρ W)} (k : Counts) (d : Output ρ W) (A : Player Φ (Output ρ W)) : Player Φ (Output ρ W) :=
  fun vk => Roster.Core.cut Sum.isLeft d (A vk) k.qH
/-- The win that counts the adversary's calls itself is at most the same sum at the classical gains of qH calls, for the
adversary cut at that count. -/
def Printed : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Views fun V : View ρ W => ∀ (x : Tests) (k : Counts) least weak (y : Choice) N A d
    (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n), y.Ok → x.Ok ρ → k.Under W →
    (∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)) → Sends Sum.isLeft A N →
    printed V.face x ρ.t k least weak A ≤ ∑ cs ∈ pairs W ρ.t least weak,
      V.side cs (C' cs) (ld cs) y weak (V.reduce x cs (capped k d A)) ((Gains.counted k.qH).under id (V.own N)) N
/-- If returned identity signatures verify and there are at most 2^256 runs, each pair has a set and a dealer that meet
Fit. -/
def Fitting : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Sound W → W.qRun ≤ 2 ^ 256 → ∀ least weak,
  ∃ (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n), ∀ cs ∈ pairs W ρ.t least weak, Bound.Fit (C' cs) (ld cs)
/-- The claims that use no static bound. -/
def Reduces : Prop := Guessed ∧ Factor ∧ Parties ∧ Costs ∧ Heavy ∧ Fitting
/-- The claims together. -/
def Claims : Prop := Reduces ∧ Bound ∧ Counted ∧ Quantum ∧ Printed
end Rime.Model.Adaptive
