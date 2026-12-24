import Aggregate.Circuit.Statement.Fidelity.Walk
import Aggregate.Outer.Statement.Streams
/-! # Words as numbers, and the steps of a grinding round

This module reads a word of the field `K` as a number under 2^64 that names it. The structure `Named` states that
numbers under 2^64 map one to one onto the words, that four words map one to one onto the elements of `E`, and that a
number whose word has zero AND with the mask of g bits passes the grinding test with g bits, for g < 64. The module
also lists the transcript steps of a grinding round, Grind(g) of section 2 of specs/aggregate-proof-system.md, joined
with the draw that follows it: for g > 0 they read a nonce word and draw the word to test before that draw. At g = 0
no nonce is read, and the word to test is the one that would follow that draw. A helper takes the first n words of a
list as a vector. -/

open Classical

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E)

/-- A number under 2^64 that `X.wd` maps to the word `k`, picked by choice if several exist. If no such number exists, the
value is 0. -/
noncomputable def num (k : K) : Word := if h : ∃ n : Word, X.wd n = k then h.choose else 0

/-- Field `words` says that `X.wd` maps the numbers under 2^64 one to one onto the words of `K`. Field `four` says that
`elem X` followed by `φ` maps vectors of four words one to one onto the elements of `E`. Field `mask` says that for
`g` < 64 a number `n` satisfies `passes g n` whenever `X.band` of the word of `n` and the word of 2^g - 1 is zero. -/
structure Named : Prop where
  words : Function.Bijective fun n : Word => X.wd n
  four : Function.Bijective fun v : Fin 4 → K => φ (elem X (List.ofFn v))
  mask : ∀ g < 64, ∀ n : Word, X.band (X.wd n) (X.wd (2 ^ g - 1)) = 0 → passes g n

/-- The transcript steps of a grinding round with `g` bits and of the draws of the sizes in `now`, whose draw step gives
the number of the word to test and the value of `dec` on the words of `now`. For `g` > 0 the steps read one nonce
word, then draw the word to test and after it the words of `now`, as in Grind(g) of section 2 of specs/aggregate-proof-system.md. For `g` = 0 no nonce is read,
and the word to test is the one that would follow the draws of `now`. -/
noncomputable def groundSteps {C : Type} (g : ℕ) (now : List ℕ) (dec : List K → C) : List (Step K) :=
  if g = 0 then [.draw now [1] fun ws => (num X ((ws.drop now.sum).headD 0), dec (ws.take now.sum))]
  else [.skip [.k 1], .draw (1 :: now) [] fun ws => (num X (ws.headD 0), dec (ws.drop 1))]

/-- The first `n` words of the list `ws`, as a vector indexed by `Fin n`. Positions past the end of the list hold 0. -/
def wordVec (n : ℕ) (ws : List K) : Fin n → K := fun i => ws.getD i 0

end Aggregate.Iop.Fidelity.Walk
