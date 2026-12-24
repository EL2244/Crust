import Aggregate.Circuit.Statement.Fidelity.Trees
import Aggregate.Circuit.Statement.Fidelity.Walk
/-! # Steps that read and draw elements

This module defines the transcript steps by which the verifier of the inner proof reads elements of E_4 from the proof
and draws them as challenges, four words to an element. They implement ReadE and ChalE of the inner hash (section 2 of
specs/aggregate-proof-system.md) for the product trees, the bottom rounds and the link of the inner proof. Small
helpers pick the first element, the first two or the first n from a run of elements, and carry values of points and
claims into `E`. -/

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E)

/-- `elems X φ ws i` is element `i` of the word list `ws`, read from words 4 i to 4 i + 3 and mapped into `E` by `φ`.
Missing words past the end of `ws` are left to `elem`. -/
def elems (ws : List K) (i : ℕ) : E := φ (elem X ((ws.drop (4 * i)).take 4))

/-- `msgE n close parse` is a step that reads `n` elements of E_4 from the proof, then runs a Boundary of the transcript
if `close` holds. The function `parse` turns the elements read into the step's message. -/
def msgE {M : Type} (n : ℕ) (close : Bool) (parse : (ℕ → E) → M) : Step K :=
  .msg (.e n :: if close then [.boundary] else []) fun ws => parse (elems X φ ws)

/-- `drawE n parse` is one round that draws `n` challenges, each a squeeze of four words read as an element. The function
`parse` turns the drawn elements into the challenge. -/
def drawE {C : Type} (n : ℕ) (parse : (ℕ → E) → C) : Step K :=
  .draw (List.replicate n 4) [] fun ws => parse (elems X φ ws)

/-- `drawL X φ n parse later dec` is one round that draws `n` challenges, each a squeeze of four words read as an element.
The same node also holds further words of the counts in `later`, whether or not the caller squeezes them. The challenge pairs
`parse` of the elements in the first 4 n words with `dec` of the words after them. -/
def drawL {C D : Type} (n : ℕ) (parse : (ℕ → E) → C) (later : List ℕ) (dec : List K → D) : Step K :=
  .draw (List.replicate n 4) later fun ws => (parse (elems X φ (ws.take (4 * n))), dec (ws.drop (4 * n)))

/-- `first v` is element 0 of the run of elements `v`. -/
def first (v : ℕ → E) : E := v 0
/-- `pair v` is the pair of elements 0 and 1 of the run of elements `v`. -/
def pair (v : ℕ → E) : E × E := (v 0, v 1)
/-- `vec n v` is the vector of the first `n` elements of the run `v`, indexed by `Fin n`. -/
def vec (n : ℕ) (v : ℕ → E) : Fin n → E := fun i => v i

/-- `pv φ σ p` is the sequence of values in E of the coordinates of the point `p`. Coordinate `k` is `val φ σ (p k)`, the
value of that coordinate under the word assignment `σ`, mapped into E by `φ`. -/
def pv (σ : ℕ → K) (p : Tree.Pt R) : ℕ → E := fun k => val φ σ (p k)
/-- `sv φ σ st` evaluates a claim together with its point under the word assignment `σ`. The first component is the value
of the claim `st.1` in E. The second is the point `st.2`, evaluated coordinate by coordinate with `pv`. -/
def sv (σ : ℕ → K) (st : Lc R × Tree.Pt R) : E × (ℕ → E) := (val φ σ st.1, pv φ σ st.2)

end Aggregate.Iop.Fidelity.Walk
