import Aggregate.Circuit.Statement.Fidelity.Elements
import Aggregate.Inner.Statement.ProductTrees
/-! # Round forms and product trees of the inner proof as transcript steps

This module lists, as sequences of transcript steps, the round forms and product trees of section 1 of specs/aggregate-inner-proof.md: Plain, Poly_d, EqR_d,
EqDiff, End2, End4, Dense and Bottom. Each list gives the reads of field
elements and the challenge draws in the order of the specification, and no step has a boundary or a nonce. The
structure `Forced` claims, under size bounds such as 3 ≤ `nr` and for each input that the circuit's forms hold, that
the circuit's rows for Plain, Poly_d and EqR_d rounds, for Dense (also with the caller's next draws), for Bottom and
for Dense followed by Bottom force a run of the native protocol along its list of steps, and that the circuit's
outputs hold the values of that run. Lemmas of Circuit/Proof/Fidelity/TreeFollows.lean, such as `fo_tree4`, prove that each native protocol takes its list of steps
on each path that it does not refuse, and that uniform words give each draw its distribution. The theorem `forced` gives `Forced` from `Steps`, which `steps` proves, for each assignment
`σ` over any fields with `E` finite. The lemmas on steps also need `K` finite, `Laws` and a bijective `φ`, those on Dense need 3 ≤ `nr`, and the caller's next
draws must be uniform on uniform words. -/

open Aggregate.Circuit.Rounds

namespace Aggregate.Iop.Fidelity.Tree

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E)

/-- One round that reads `n` elements of E_4 from the proof, parsed by `parse`, and then draws one challenge with ChalE.
It is the common shape of `Plain`, `Poly_d` and `EqR_d`. -/
def roundS {M : Type} (n : ℕ) (parse : (ℕ → E) → M) : List (Step K) :=
  [msgE X φ n false parse, drawE X φ 1 first]

/-- The list of steps `ss` repeated `n` times, end to end. -/
def times (n : ℕ) (ss : List (Step K)) : List (Step K) := (List.range n).flatMap fun _ => ss

/-- One round of `Poly_d`. It reads `d` elements of E_4, parsed as c0 followed by the `d - 1` values c2 to cd, and then
draws one challenge. -/
def polyS (d : ℕ) : List (Step K) := roundS X φ d fun v => (v 0, vec (d - 1) fun i => v (i + 1))

/-- The steps of `End4`. It reads the four values v_0 to v_3 and then draws the two challenges y0 and y1. -/
def fourS : List (Step K) := [msgE X φ 4 false (vec 4), drawE X φ 2 (vec 2)]

/-- One layer of a product tree of arity 2^`a`. It runs `nr + np` rounds of `EqR` with 2^`a` reads each, one for each row
and position coordinate. It then ends with `End2` when `a` is 1, or with `End4` otherwise. -/
def layerS (nr np a : ℕ) : List (Step K) :=
  times (nr + np) (roundS X φ (2 ^ a) (vec (2 ^ a))) ++ if a = 1 then roundS X φ 2 pair else fourS X φ

/-- The layers of a product tree for the list of log-arities given, one after another, with `nr` row coordinates. The
position count starts at `np` and grows by `a` after each layer, since that layer's end adds `a` position coordinates. -/
def layersS (nr : ℕ) : List ℕ → ℕ → List (Step K)
  | [], _ => []
  | a :: as, np => layerS X φ nr np a ++ layersS nr as (np + a)

/-- The steps of `Dense(h; row, pos)` with `nr` row coordinates and `np` position coordinates. It uses the layers that
`Trees.layers h` gives: h mod 2 layers of arity 2, then floor(h / 2) layers of arity 4. -/
def denseS (nr np h : ℕ) : List (Step K) := layersS X φ nr (Trees.layers h) np

/-- For `h` at least 2, these are the steps of Dense of height `h` whose last draw also holds the caller's next draws.
First come the steps of Dense of height `h - 2`, then the `nr + (np + (h - 2))` rounds of an arity-4 layer and the
four reads of End4. The last step draws the two challenges of End4 together with the caller's next draws, whose word
counts are `later` and which `dec` decodes. -/
def denseWithS {C : Type} (later : List ℕ) (dec : List K → C) (nr np h : ℕ) : List (Step K) :=
  denseS X φ nr np (h - 2) ++ times (nr + (np + (h - 2))) (roundS X φ 4 (vec 4)) ++
    [msgE X φ 4 false (vec 4), drawL X φ 2 (vec 2) later dec]

/-- The steps of Bottom(w; row, pos) with `nr` row coordinates start with `w + 8` Plain rounds and the read of dv and mv.
Then come `nr + w + 4` EqDiff rounds, one End2 round and again `nr + w + 4` EqDiff rounds. The steps end by reading
x_0 to x_3 and drawing nu_0 and nu_1. -/
def botS (nr w : ℕ) : List (Step K) :=
  times (w + 8) (roundS X φ 2 pair) ++ msgE X φ 2 false pair ::
    (times (nr + w + 4) (roundS X φ 2 pair) ++ (roundS X φ 2 pair ++
      (times (nr + w + 4) (roundS X φ 2 pair) ++ fourS X φ)))

/-- The steps of Dense of height `w + 4 - np` on `nr` row and `np` position coordinates, followed by the steps of Bottom
with `w` word coordinates. If `np` is at most `w + 4`, the position then has the `w + 4` coordinates (four nibble and
`w` word coordinates) that Bottom takes. -/
def tree4S (nr np w : ℕ) : List (Step K) := denseS X φ nr np (w + 4 - np) ++ botS X φ nr w

variable (σ : ℕ → K)

/-- `Ag φ σ n p q` holds if, for each `k < n`, coordinate `k` of the point `p` equals the value of the form `q k` under
the witness `σ` and the map `φ`. Coordinates of `p` from `n` on are not constrained. -/
def Ag (n : ℕ) (p : ℕ → E) (q : Pt R) : Prop := ∀ k < n, p k = val φ σ (q k)

/-- `St φ σ n st s` holds if the forms `st` give a claim and its point: the value of `st.1` is the claim `s.1`, and the
forms `st.2` give the first `n` coordinates of the point `s.2`. -/
def St (n : ℕ) (st : Lc R × Pt R) (s : E × (ℕ → E)) : Prop := s.1 = val φ σ st.1 ∧ Ag φ σ n s.2 st.2
/-- `Rd φ σ o s` holds if the two forms in `o` evaluate under `σ` to the pair `s`, which is a round's updated claim and
its drawn challenge. -/
def Rd (o : Lc R × Lc R) (s : E × E) : Prop := s = (val φ σ o.1, val φ σ o.2)
/-- `Bt φ σ nr w o s` holds if the forms `o` give the output `s` of `Bottom`. The forms fix the first `nr` coordinates of
the row point, `w` of the word point, 6 of the bit point, the bit claim's value, the 4 coordinates `rb`, `w + 4`
coordinates each of `tp` and `rt`, and the table claim's value `dv`. -/
def Bt (nr w : ℕ) (o : BotOut R) (s : Trees.BotOut E) : Prop :=
  Ag φ σ nr s.row o.row ∧ Ag φ σ w s.word o.word ∧ Ag φ σ 6 s.bit o.bit ∧ s.value = val φ σ o.value ∧
    Ag φ σ 4 s.rb o.rb ∧ Ag φ σ (w + 4) s.tp o.tp ∧ Ag φ σ (w + 4) s.rt o.rt ∧ s.dv = val φ σ o.dv

/-- `Leads X σ p pre t ss out` states that the circuit's program `p` forces its listing. From any machine state, on any
run of `p` with result `a`, and for each input `i` that satisfies `pre`, the rows force a run of the transcript `t i`
through the steps `ss` that ends in some `s` with `out a s`. -/
def Leads {α I S : Type} (p : T R α) (pre : I → Prop) (t : I → Prot S) (ss : List (Step K))
    (out : α → S → Prop) : Prop :=
  SpecT X σ p fun m a m' => ∀ i, pre i → ∃ s, Runs X (t i) ss m s m' ∧ out a s

variable [Fintype E]

/-- `Forced X φ σ` holds, for each round form of the inner verifier, the claim that the circuit's rows force a run of its
listing, with results held by forms under `σ`. Its fields cover `Plain`, `Poly_d` for `d >= 1`, and runs of `Plain`.
They also cover `EqR_d` over `n` coordinates of a point whose first `N` coordinates are held, with `n <= N`, and
`Dense` for `nr >= 3`. Further fields cover `Dense` whose last node also holds the caller's later draws, for `nr >= 3`
and `h >= 2`; `Bottom` for `nr >= 3` and `w >= 2`; and `Dense` followed by `Bottom` for `nr >= 3`, `w >= 2` and `np <=
w + 4`. Each field says that a claim and point held by forms on entry yield claims, draws or `Bottom` outputs held by
forms on exit. -/
structure Forced : Prop where
  plainRound : ∀ c, Leads X σ (plainRound X.O c) (· = val φ σ c) Trees.plainRound
    (roundS X φ 2 pair) (Rd φ σ)
  polyRound : ∀ d c, 1 ≤ d → Leads X σ (polyRound X.O d c) (· = val φ σ c) (Trees.polyRound d)
    (polyS X φ d) (Rd φ σ)
  plainRounds : ∀ n c, Leads X σ (plainRounds X.O n c) (· = val φ σ c) (Trees.plainRounds n)
    (times n (roundS X φ 2 pair)) fun o s => s = sv φ σ o
  eqRoundsD : ∀ d n N st, n ≤ N → Leads X σ (eqRoundsD X.O d n st) (St φ σ N st)
    (Trees.overCoords (Trees.eqRound d) (List.range n)) (times n (roundS X φ d (vec d))) (St φ σ N)
  dense : ∀ nr np h st, 3 ≤ nr → Leads X σ (dense X.O nr np h st) (St φ σ (nr + np) st)
    (Trees.dense nr np h) (denseS X φ nr np h) (St φ σ (nr + np + h))
  denseWith : ∀ (C : Type) [Fintype C] [Nonempty C] (later : List ℕ) (dec : List K → C) nr np h st,
    3 ≤ nr → 2 ≤ h → SpecT X σ (Tree.dense X.O nr np h st) fun m o m' =>
      ∀ i, St φ σ (nr + np) st i → ∃ s, St φ σ (nr + np + h) o s ∧
        Runs X (Trees.denseWith C nr np h i) (denseWithS X φ later dec nr np h) m
          (s, dec (ahead X later m')) m'
  bot : ∀ nr w st, 3 ≤ nr → 2 ≤ w → Leads X σ (bot X.O nr w st) (St φ σ (nr + 4 + w) st)
    (Trees.bot nr w) (botS X φ nr w) (Bt φ σ nr w)
  tree4 : ∀ nr np w st, 3 ≤ nr → 2 ≤ w → np ≤ w + 4 → Leads X σ (tree4 X.O nr np w st)
    (St φ σ (nr + np) st) (Trees.tree4 nr np w) (tree4S X φ nr np w) (Bt φ σ nr w)

end Aggregate.Iop.Fidelity.Tree
