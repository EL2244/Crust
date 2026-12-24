import GyreHelped.Engine.Statement.Game
/-! # Hides: a change of a batch's sharings and covers that keeps all that honest helpers send

The privacy of a batch rests on one fact. Let every random sharing of the program move by a polynomial of degree at most `D₀`
that is zero at `h` helpers `C'` that include the corrupt ones, and let the moves keep every value that the program opens in
the clear. Then the check's random sharings and the covers of both takes can move too, so that every honest helper sends
exactly what it sent before, at every step of its view: the same points of every list, and the same value less its cover at
every show. By `Deal.Moves` these moves are shifts of the streams between honest helpers, and the moves of all the honest
helpers' values form a one-to-one map, so the view of the adversary has one law whatever the moved values were. This is the
design's "map for the check" (the proof of helped Gyre, section 5, step 2).

**What a helper sends** (`sends`), as the game's step (`stepPlan`) has it: at a round of shows, each show's value less the next
cover of its take; at a list or a sealed list, its points. Its dealings are `Deal.sent`, and its echoes and coins read its view
alone, so these are all that it sends that a move could change. `Same` says that two plans stand at the same kind of node, with
the same counts, tag or degrees.

**The two halves.** Let `e` change the clear values of the program's random sharings (its tape in the clear, lane by lane), and
let `lift C' (e u)` be the polynomial of degree at most `D₀` that is zero at the helpers `C'` and takes the values `e u` at the
lanes (`Deal.lift`). The program's half moves random sharing number `u` by `lift C' (e u)`, and each show's cover by the change
of the show's value, a vector whose lanes are zero since the openings are kept. Every logged show then moves by polynomials of
degree at most `D₀` that are zero on `C'`, and the change of its value has zero lanes. The check's half (`CheckHalf`) takes such
a move of the log and of the program's tape, and moves the check's tape and covers: the random chunks of the last fold so that
`f(ρ)` and `g(ρ)` stay, the degree test's mask so that the test stays, the masks of the folds' kept values by the lanes of their
change, and the covers by the rest; then `H(ρ)` stays as well, since its change has degree `D₀`, is zero on `C'` and has zero
lanes. Kept values hide any change, so the check's half holds along any honest views in which each echo binds the views before
it and whose coins agree at one prefix (`EchoBound`, `CoinBound`). Each half is a one-to-one map of the values that it
moves, for the moves of the other values fixed.

**Batch 2** of key generation is one round of kept shows on the helpers' own points of its inputs, which need not fit
(`keptRound`, `HidesKept`): kept values hide any change, so its map needs neither a pass nor one view.

**Privacy** of a batch is given as these one-to-one maps of tapes and covers, which the joined claim uses (through the
bijection of coins of each used batch), and not as a game of its own.

**The claim** (`Hides`) is for a batch that an honest helper passed: by the batch's correctness all honest helpers then hold one
view, in which the program's rounds opened the values of the run in the clear on the lanes of polynomials `T` of degree `D₀`
through the honest helpers' points of the program's random sharings, and the program asks exactly as many shows as it declares
(`Program.Counted`). For each change `e` of the clear tape, `Ψ e` is a one-to-one
map of the honest helpers' tapes and covers that adds `lift C' e` to the program's tape, and keeps all that they send wherever
`e` keeps the openings. The results at the pass follow from `Program.Natural`: on the moved tape, helper `j`'s results are the
points at `j` of the results of the program run on the moved polynomials. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

namespace Hide
variable {κ : ℕ} {S S' α β : Type}

/-! ## What a helper sends -/

/-- What a helper sends at the node where its plan `c` stands after its view `V`, with its covers `cv` by take and place: at a
round of shows, each show's value less the next cover of its take; at a list or a sealed list, its points; else nothing. -/
def sends (c : Plan κ Fq α) (cv : ℕ → ℕ → Fq) (V : List (Input κ)) : List Fq :=
  match c.run V with
  | .show v _ => v.mapIdx fun i y => y.value - cv (takesIn V - 1) (coversUsed V + i)
  | .list v _ => v.map (·.1)
  | .sealed v _ => v.map (·.1)
  | _ => []
/-- Two plans stand at the same kind of node: a dealing of the same counts, a round of as many shows, an echo, a take, lists
of the same degrees, a coin of the same tag, a pass or a stop. -/
def Same : Plan κ S α → Plan κ S' β → Prop
  | .deal r k _, .deal r' k' _ => r = r' ∧ k = k'
  | .show v _, .show v' _ => v.length = v'.length
  | .echo _, .echo _ => True
  | .take _, .take _ => True
  | .list v _, .list v' _ => v.map (·.2) = v'.map (·.2)
  | .coin t _, .coin t' _ => t = t'
  | .sealed v _, .sealed v' _ => v.map (·.2) = v'.map (·.2)
  | .pass _, .pass _ => True
  | .stop, .stop => True
  | _, _ => False
/-- The counts of a dealing, if the plan stands at one. -/
def dealAt : Plan κ S α → List Deal.Count
  | .deal r k _ => [⟨r, k⟩]
  | _ => []
/-- The counts of the dealings that a plan makes along a view, in order: at each node that it stands at, the start and the
end included. -/
def dealings : Plan κ S α → List (Input κ) → List Deal.Count
  | c, [] => dealAt c
  | c, i :: V => dealAt c ++ dealings (c.after i) V
/-- The honest helpers' views agree wherever an echo passed: if one passed an echo after `W`, every honest view extends `W`,
since each honest helper made its echo on `W`. -/
def EchoBound {M : ℕ} (Ch : Finset (Fin M)) (V : Fin M → List (Input κ)) : Prop :=
  ∀ j ∉ Ch, ∀ j' ∉ Ch, ∀ W, W ++ [.echoed] <+: V j → W <+: V j'
/-- The honest helpers read one coin at one prefix: the coin is a random oracle of the batch, the tag and the inputs so far, so
two honest helpers that read a coin after the same inputs read the same coin. -/
def CoinBound {M : ℕ} (Ch : Finset (Fin M)) (V : Fin M → List (Input κ)) : Prop :=
  ∀ j ∉ Ch, ∀ j' ∉ Ch, ∀ W r r', W ++ [.coin r] <+: V j → W ++ [.coin r'] <+: V j' → r = r'
/-- The opened lanes of the rounds of a view before its first echo: the program's rounds. -/
def programShown (V : List (Input κ)) : List (List (Fin κ → Fq)) :=
  (V.takeWhile fun i => !(i matches .echoed)).filterMap fun | .shown o => some o | _ => none
/-- A change by a polynomial of degree at most `D₀` that is zero at the helpers `C'`. -/
def LowMove (g : Geometry) (C' : Finset (Fin g.M)) (P : Fq[X]) : Prop := P.natDegree ≤ g.D₀ ∧ ∀ j ∈ C', P.eval (helperPt j) = 0
/-- A change of covers that is zero at the corrupt helpers `Ch` and has zero lanes. -/
def CoverMove (g : Geometry) (Ch : Finset (Fin g.M)) (v : Fin g.M → Fq) : Prop := (∀ j ∈ Ch, v j = 0) ∧ throughLanes g.κ univ v = 0

/-! ## Programs -/

/-- A program of a batch, for any type of held values: a circuit from the public map and the tape, with its result, and its
counts of random sharings `n` and of shows `nC`. -/
structure Program (κ : ℕ) where
  Out : Type → Type
  mapOut : ∀ {S S' : Type}, (S → S') → Out S → Out S'
  circ : ∀ {S : Type} [AddCommGroup S] [Module Fq S], ((Fin κ → Fq) →ₗ[Fq] S) → (ℕ → S) → Circ κ S (Out S)
  n : ℕ
  nC : ℕ
/-- The program is one program for all held values: it commutes with linear maps, and reads its tape below `n` alone. -/
def Program.Natural (P : Program κ) : Prop :=
  (∀ {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S'] (f : S →ₗ[Fq] S')
    (pub : (Fin κ → Fq) →ₗ[Fq] S) (τ : ℕ → S), (P.circ pub τ).map f (P.mapOut f) = P.circ (f ∘ₗ pub) (f ∘ τ)) ∧
  ∀ {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S) (τ τ₁ : ℕ → S), (∀ u < P.n, τ u = τ₁ u) →
    P.circ pub τ = P.circ pub τ₁
/-- The program asks exactly `nC` shows along any openings of the right lengths, on any held values (`Circ.Asks`). -/
def Program.Counted (P : Program κ) : Prop :=
  ∀ {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S) (τ : ℕ → S), (P.circ pub τ).Asks P.nC
/-- Helper `j`'s plan of a batch of the program, on its tapes of the program and of the check. -/
def Program.at (g : Geometry) (P : Program g.κ) (j : Fin g.M) (τ τ' : ℕ → Fq) : Plan g.κ Fq (P.Out Fq) :=
  batch g (At g.κ (helperPt j)) P.n P.nC τ τ' (P.circ (At g.κ (helperPt j)) τ)
/-- The plan of a batch with no values, whose nodes and counts are those of every helper's plan along a common view. -/
def Program.skeleton (g : Geometry) (P : Program g.κ) : Plan g.κ PUnit (P.Out PUnit) := batch g 0 P.n P.nC 0 0 (P.circ 0 0)
/-- A show moved at the point `x` by the polynomials `d`: each pair and the low part move by the values of `d` at `x`. -/
def moveShow (x : Fq) (s : Show Fq) (d : Show Fq[X]) : Show Fq :=
  ⟨(s.pairs.zip d.pairs).map fun p => (p.1.1 + p.2.1.eval x, p.1.2 + p.2.2.eval x), s.lin + d.lin.eval x⟩
/-- The honest helpers' tapes of the two takes of a batch and their covers, by take and place. -/
abbrev Tapes (M : ℕ) := (Fin M → ℕ → Fq) × (Fin M → ℕ → Fq) × (Fin M → ℕ → ℕ → Fq)

/-! ## Claims -/

/-- **The check's half** (`CheckHalf`). Let each honest helper `j` have logged the program's shows `log j` (with their opened lanes), let `d`
move each logged show's pairs and low part by polynomials of degree at most `D₀` that are zero on `C'`, so that at each show
the change of the honest helpers' values (zero at the corrupt ones) has zero lanes, and let `ΔT` move the program's tape
likewise. Then a one-to-one map `Ψ` of the check's tapes and covers, which moves each tape by such polynomials and each cover by a
vector that is zero at the corrupt helpers and has zero lanes, both within the check's counts, keeps every honest helper's plan of
the check at the same kind of node and keeps all that it sends, along any honest views whose echoes and coins bind (the results at the pass may differ). -/
def CheckHalf : Prop := ∀ (g : Geometry) (Ch C' : Finset (Fin g.M)) (n : ℕ) (V : Fin g.M → List (Input g.κ))
    (log : Fin g.M → List (Show Fq × (Fin g.κ → Fq))) (d : List (Show Fq[X])) (ΔT : ℕ → Fq[X]) (τ : Fin g.M → ℕ → Fq)
    {α : Type},
  g.Ok → Ch ⊆ C' → #C' = g.h → EchoBound Ch V → CoinBound Ch V →
  (∀ s ∈ d, LowMove g C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g C' p.1 ∧ LowMove g C' p.2) → (∀ u, LowMove g C' (ΔT u)) →
  (∀ j ∉ Ch, (log j).map (·.1.pairs.length) = d.map (·.pairs.length)) →
  (∀ t < d.length, throughLanes g.κ univ (fun j => if j ∈ Ch then 0 else
      (moveShow (helperPt j) ((log j).getD t (⟨[], 0⟩, 0)).1 (d.getD t ⟨[], 0⟩)).value - ((log j).getD t (⟨[], 0⟩, 0)).1.value) = 0) →
  ∃ Ψ : (Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq) ≃ (Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq),
    (∀ y, ∃ ΔT' : ℕ → Fq[X], (∀ u, LowMove g C' (ΔT' u)) ∧ (Ψ y).1 = y.1 + fun j u => (ΔT' u).eval (helperPt j)) ∧
    (∀ y p, CoverMove g Ch fun j => (Ψ y).2 j p - y.2 j p) ∧
    (∀ y j u, (checkCounts g.κ (d.map (·.pairs.length)).sum).1 ≤ u → (Ψ y).1 j u = y.1 j u) ∧
    (∀ y j p, (checkCounts g.κ (d.map (·.pairs.length)).sum).2 ≤ p → (Ψ y).2 j p = y.2 j p) ∧
    ∀ y (a a₁ : Fin g.M → α), ∀ j ∉ Ch, ∀ W, W <+: V j →
      Same ((check g (At g.κ (helperPt j)) n (τ j) (y.1 j) (log j) (.pass (a j))).run W)
        ((check g (At g.κ (helperPt j)) n (fun u => τ j u + (ΔT u).eval (helperPt j)) ((Ψ y).1 j)
          ((log j).zipWith (fun x s => (moveShow (helperPt j) x.1 s, x.2)) d) (.pass (a₁ j))).run W) ∧
      sends (check g (At g.κ (helperPt j)) n (τ j) (y.1 j) (log j) (.pass (a j))) (fun _ p => y.2 j p) W =
        sends (check g (At g.κ (helperPt j)) n (fun u => τ j u + (ΔT u).eval (helperPt j)) ((Ψ y).1 j)
          ((log j).zipWith (fun x s => (moveShow (helperPt j) x.1 s, x.2)) d) (.pass (a₁ j))) (fun _ p => (Ψ y).2 j p) W

/-- **Hides.** Take a batch of a natural program and one view `V`, and a change `e` of the clear tape below `n`. There is a
one-to-one map `Ψ` of the honest helpers' tapes and covers that adds `lift C' e` to every helper's points of the program's tape,
moves the check's tape by polynomials of degree at most `D₀` that are zero on `C'` and each take's covers by vectors that are
zero at the corrupt helpers and have zero lanes, all within the counts that the batch deals along `V` (so that `Deal.Moves`
realizes them), and keeps every honest helper's plan at the same kind of node and all that it sends at every prefix of `V`,
wherever the honest helpers' points of the program's random sharings are those of polynomials `T` of degree at most `D₀`, the
program's rounds in `V` opened the values of the run in the clear on the lanes of `T`, and `e` keeps those openings. -/
def Hides : Prop := ∀ (g : Geometry) (Ch C' : Finset (Fin g.M)) (P : Program g.κ) (V : List (Input g.κ)) (e : ℕ → Fin g.κ → Fq),
  g.Ok → Ch ⊆ C' → #C' = g.h → P.Natural → P.Counted → (∀ u, P.n ≤ u → e u = 0) →
  ∃ Ψ : Tapes g.M ≃ Tapes g.M,
    (∀ x, (Ψ x).1 = x.1 + fun j u => (Deal.lift C' (e u)).eval (helperPt j)) ∧
    (∀ x, ∃ ΔT' : ℕ → Fq[X], (∀ u, LowMove g C' (ΔT' u)) ∧
      (∀ u, (g.M - g.h) * Deal.dealings g ((dealings (P.skeleton g) V).getD 1 ⟨0, 0⟩).random ≤ u → ΔT' u = 0) ∧
      (Ψ x).2.1 = x.2.1 + fun j u => (ΔT' u).eval (helperPt j)) ∧
    (∀ x k p, CoverMove g Ch fun j => (Ψ x).2.2 j k p - x.2.2 j k p) ∧
    (∀ x k p, (g.M - g.h) * Deal.dealings g ((dealings (P.skeleton g) V).getD k ⟨0, 0⟩).cover ≤ p →
      ∀ j, (Ψ x).2.2 j k p = x.2.2 j k p) ∧
    ∀ x (T : ℕ → Fq[X]), (∀ u, (T u).natDegree ≤ g.D₀) → (∀ j ∉ Ch, ∀ u < P.n, x.1 j u = (T u).eval (helperPt j)) →
      programShown V <+: Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (T u)) →
      Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (T u) + e u) =
        Circ.opened (P.circ LinearMap.id fun u => toLanes g.κ (T u)) →
      ∀ j ∉ Ch, ∀ W, W <+: V →
        Same ((P.at g j (x.1 j) (x.2.1 j)).run W) ((P.at g j ((Ψ x).1 j) ((Ψ x).2.1 j)).run W) ∧
        sends (P.at g j (x.1 j) (x.2.1 j)) (x.2.2 j) W = sends (P.at g j ((Ψ x).1 j) ((Ψ x).2.1 j)) ((Ψ x).2.2 j) W

/-! ## Key generation's batch 2: one round of kept shows -/

/-- One round of kept shows: each show less its own mask from the tape, at the show's place; the result is each kept value. Key
generation's batch 2 (`Key.products`) is this round with its result read into holders, slots and coordinates. -/
def keptRound {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S) (v : List (Show S))
    (τ : ℕ → S) : Circ κ S (List S) :=
  .ask (v.mapIdx fun u x => ⟨x.pairs, x.lin - τ u⟩) fun o => .ret (o.mapIdx fun u ou => kept pub (τ u) ou)

/-- **Batch 2 hides its inputs.** Let each honest helper `j` hold the shows `v j` of a round of kept shows, from its own points
of the round's inputs (which need not lie on any polynomial), and let `d` move each show's pairs and low part by polynomials of
degree at most `D₀` that are zero on `C'`. Then a one-to-one map `Ψ` of the honest helpers' tapes and covers, which moves each
show's mask by one fixed polynomial `ΔT u` of degree at most `D₀` that is zero on `C'` (in the proof, the lift on `C'` of the
lanes of the change of the show's value, `Deal.Absorb`), the check's tape by such polynomials, and each cover by a vector that is zero at the corrupt helpers and has zero
lanes, all within the counts dealt, keeps every honest helper's plan of the batch at the same kind of node and keeps all that
it sends, along any honest views whose echoes and coins bind, whether the batch passes or not. Kept values hide any change, so
no fit and no opening is needed. -/
def HidesKept : Prop := ∀ (g : Geometry) (Ch C' : Finset (Fin g.M)) (n nC : ℕ) (v : Fin g.M → List (Show Fq))
    (d : List (Show Fq[X])) (V : Fin g.M → List (Input g.κ)) {β : Type} (res : List Fq → β),
  g.Ok → Ch ⊆ C' → #C' = g.h → EchoBound Ch V → CoinBound Ch V →
  (∀ s ∈ d, LowMove g C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g C' p.1 ∧ LowMove g C' p.2) →
  (∀ j ∉ Ch, (v j).map (·.pairs.length) = d.map (·.pairs.length)) → d.length ≤ n → d.length ≤ nC →
  ∃ (Ψ : Tapes g.M ≃ Tapes g.M) (ΔT : ℕ → Fq[X]), (∀ u, LowMove g C' (ΔT u)) ∧ (∀ u, d.length ≤ u → ΔT u = 0) ∧
    (∀ x, (Ψ x).1 = x.1 + fun j u => (ΔT u).eval (helperPt j)) ∧
    (∀ x, ∃ ΔT' : ℕ → Fq[X], (∀ u, LowMove g C' (ΔT' u)) ∧
      (∀ u, (checkCounts g.κ (d.map (·.pairs.length)).sum).1 ≤ u → ΔT' u = 0) ∧
      (Ψ x).2.1 = x.2.1 + fun j u => (ΔT' u).eval (helperPt j)) ∧
    (∀ x k p, CoverMove g Ch fun j => (Ψ x).2.2 j k p - x.2.2 j k p) ∧
    (∀ x j p, d.length ≤ p → (Ψ x).2.2 j 0 p = x.2.2 j 0 p) ∧
    (∀ x j p, (checkCounts g.κ (d.map (·.pairs.length)).sum).2 ≤ p → (Ψ x).2.2 j 1 p = x.2.2 j 1 p) ∧
    (∀ x j k p, 2 ≤ k → (Ψ x).2.2 j k p = x.2.2 j k p) ∧
    ∀ x, ∀ j ∉ Ch, ∀ W, W <+: V j →
      Same ((batch g (At g.κ (helperPt j)) n nC (x.1 j) (x.2.1 j)
          ((keptRound (At g.κ (helperPt j)) (v j) (x.1 j)).bind fun l => .ret (res l))).run W)
        ((batch g (At g.κ (helperPt j)) n nC ((Ψ x).1 j) ((Ψ x).2.1 j)
          ((keptRound (At g.κ (helperPt j)) (List.zipWith (moveShow (helperPt j)) (v j) d) ((Ψ x).1 j)).bind
            fun l => .ret (res l))).run W) ∧
      sends (batch g (At g.κ (helperPt j)) n nC (x.1 j) (x.2.1 j)
          ((keptRound (At g.κ (helperPt j)) (v j) (x.1 j)).bind fun l => .ret (res l))) (x.2.2 j) W =
        sends (batch g (At g.κ (helperPt j)) n nC ((Ψ x).1 j) ((Ψ x).2.1 j)
          ((keptRound (At g.κ (helperPt j)) (List.zipWith (moveShow (helperPt j)) (v j) d) ((Ψ x).1 j)).bind
            fun l => .ret (res l))) ((Ψ x).2.2 j) W
end Hide
end GyreHelped.Engine
