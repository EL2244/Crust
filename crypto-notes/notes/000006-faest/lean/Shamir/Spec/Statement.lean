import Shamir.Spec.Simulator
/-!
# Theorem `thm:shamir`: the protocol for larger committees realises the box

The proof is in `Shamir/Protocol/Main.lean`. At most `d` of `n > 2d` members are corrupt. The theorem holds for every scheme with
`Scheme.Laws`, and `Polynomials.lean` shows that Shamir's has them for 3 to 63 members. The environment chooses, through the identifier with
which each honest member joins, which of any family of valid listings and settings it runs. `Completeness.lean` shows that honest members
finish, and `Sanity.lean` that the hypotheses can be met.

**Differences from the paper.**
* Every branch of a listing is finite, and one bound `B` holds for the length of all streams. The error does not depend on it.
* The members, the scheme, the source of double sharings, the hash and the owners and receivers of all bits are fixed for the committee.
  The identifier chooses the rest.
* A message is a list of elements of `K`, one for each element of `F₂`, `F₄`, `F₁₆` or `K` that the figure sends. The hash is any function of
  such a list.
* The set-up ends with a comparison of identifiers, and reads a missing string as 0. All inputs are dealt in the next round. After the set-up,
  a message is malformed if it has the wrong length.
* Kings are used for all products of a layer or for none. A certification comes in a check or before an opening, which may be empty.
* The simulator reads the messages and the unchanged tests of the honest members off a completed run, and calls the box once the corrupt members have dealt their inputs.
  That it is efficient must be read from `Simulator.lean`, with states stored and streams drawn when they are read.
* The environment is classical and unbounded. The collision term is the success of a finder that runs the environment, the box and the
  simulator, and returns the values that two honest members compare in the completed run.

**Stronger than the paper.** The box waits for all honest members. A private output may come at any stage. The strings of the set-up are
arbitrary, and the environment may know them. Dealt batches and the stock of a check may be kept for later steps. The settings
choose the layout, as in bit-sliced code: a coordinate of a random element is any sum of bits of a stream or of dealt batches, as long as all
elements are independent; a product may be cut into pieces for several kings; and certifications and the hash read bits in any injective
linear form.
-/
namespace Faest.Shamir
open Rep3 (Program)

def Secure : Prop := ∀ (n : Nat) (G : Committee n) (P : Program) (choice : Bits → Choice n) (B : Nat),
  G.scheme.Laws → (∀ ident, (choice ident).Valid G P B) →
  (G.frame B).Realises (protocol G P.inputs choice) P (simulator G P.inputs choice) (200 / 2 ^ 128)

end Faest.Shamir
