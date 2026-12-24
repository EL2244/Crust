import Refine.MoulinCore.Statement.Codes
import Refine.MoulinCore.Statement.Fields
import Refine.MoulinCore.Statement.Fips
import Refine.MoulinCore.Statement.Further
import Refine.MoulinCore.Statement.Joined
import Refine.MoulinCore.Statement.Shamir
import Refine.MoulinCore.Statement.Signing
import Refine.MoulinCore.Statement.Streams
/-! # The shared crate computes the functions of the models

Each claim says that a translated call returns, so that it neither panics nor overflows, and what it returns. The hash
functions enter as X : Ext, so the claims hold for random oracles and for the standard functions alike. The values are
functions written in Readings, and Joined equates some of them with those of the games: the verifier, the choice of
offset, the statistic, the draws, the encoding and the packing. Encodes and OnBytes, which are claims of their own, join signatures
on bytes and the calls signature and verifies to FIPS 204. The others (hints, ExpandA and transforms on their own,
sharing, sums with weights, rounding) are read beside the models by eye. No bound on security is carried here.

*Premises.* Lengths fit a word, some claims cap them at 2^16 to 2^32, and parts are shorter than 2^61 bytes. Vectors have their lengths, and values lie in
range. The points of a test of fit differ
and outnumber its degree, calls on four lanes get unread streams of rate 136, and Stream::value meets a candidate below the prime among its first usize::MAX.
ExpandA finds 256 values in the first 1,344 bytes of each stream (Expands).
*Scope.* The steps of ML-DSA-65 are those of the games' definitions, on a formatted message and a key with the whole vector t.
No claim joins the other steps to FIPS 204 on bytes. SampleInBall reads 256 bytes and stops there. A single draw stops after 1,026
candidates. honest_majority_share is claimed for the dithers of the small set. No model has hash_long, which calls SHAKE256
with no label, nor the widths or the wide and narrow sets, so their claims fix the code's values alone. The small Gaussian is
read on the crate's own table.
*Outside.* The compiler, the translators and the models of Rust's library, time, wiping, and the success of
allocation. The translation reads the crate under the flag lean, where four tables are computed
at each use, opened values are not marked, the stack is not cleared and a list that grows in pack is not wiped. The call that makes room in a secret vector
is a model that moves no value. The models of Sponge and Four are joined call by call to the translated Keccak, and their use
inside other calls is trusted, since these types are opaque there. No claim covers the place of the first misfit that
Fit::read gives, Clone, PartialEq and Default outside the laws of Fp, Fq, F4 and F8, Extended, F3 as an Element, Fp::residue, some other public calls taken on
their own (among them Fp::reduce_wide,
Fp::inverse_root, F3::at, statistic::ends, hadamard::mix and the steps of pick), four constants that no claim reads, the stops of
write_wide and of gauss::stream, or Secret::extend and collect, which are not translated. -/
namespace Refine.MoulinCore
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core Refine.Moulin
open Rust (nats)

/-- With the model of room, a secret vector grows as a vector does, by push and, if it holds bytes, by extend_from_slice. -/
structure Secrets : Prop where
  push : ∀ {T} (z : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) x, v.val.length < Usize.max →
    secret.SecretVec.push z v x ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ [x] ⦄
  extend : ∀ (v : alloc.vec.Vec U8) (s : Slice U8), v.val.length + s.val.length ≤ Usize.max →
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes v s ⦃ r => (show alloc.vec.Vec U8 from r).val = v.val ++ s.val ⦄

/-- The call ends with a panic. -/
def Stops {α : Type} (x : Result α) : Prop := ∃ e, x = fail e
/-- The values do not fit the vector: one is too wide, or their count is another. -/
def Misfit (v : pack.Vector) (x : List ℕ) : Prop := (∃ y ∈ x, 2 ^ v.bits.val ≤ y) ∨ 0 < v.bits.val ∧ x.length ≠ v.count.val
/-- write_words and write_values stop on values that do not fit their vector. The code also stops on a Gaussian whose top does not fit 62 bits, on rows whose
count of values the number of parties does not
divide, on a stream that was read or has another rate among four lanes, and on a polynomial that has not 256 values. -/
structure Refusals : Prop where
  words : ∀ (v : pack.Vector) out (x : Slice U64), v.bits.val ≤ 64 → v.count.val ≤ 2 ^ 25 → x.val.length ≤ 2 ^ 25 →
    out.val.length ≤ 2 ^ 30 → Misfit v (nats x.val) → Stops (v.write_words out x)
  values : ∀ {F} (I : field.Scalar F) (word : F → ℕ), (∀ a, I.value a ⦃ r => r.val = word a ⦄) → ∀ (v : pack.Vector) out (x : Slice F),
    v.bits.val ≤ 64 → v.count.val ≤ 2 ^ 25 → x.val.length ≤ 2 ^ 25 → out.val.length ≤ 2 ^ 30 → Misfit v (x.val.map word) →
    Stops (pack.Vector.write_values I v out x)
  sample : ∀ (_ : moulin_core.Ext) streams law count, law.draws.val ≤ 20 → 2 ^ 62 ≤ (Draw.weightsOf law).sum * 155 →
    (Draw.weightsOf law).sum * 155 < 2 ^ 64 → Stops (gauss.sample streams law count)
  rows : ∀ {F} (I : field.Scalar F) fit (rows : Slice F), fit.parties.val + fit.opens.val ≤ 2 ^ 17 →
    fit.weights.val.length ≤ fit.parties.val + fit.opens.val → ¬ fit.parties.val ∣ rows.val.length → Stops (shamir.Fit.open I fit rows)
  lanes : ∀ (_ : moulin_core_hash.Ext) (s : Slice moulin_core_hash.hash.Stream), s.val.length ≤ 4 → (∀ x ∈ s.val, Keccak.Formed x) →
    (∃ x ∈ s.val, x.sponge.at.val ≠ 136) → Stops (moulin_core_hash.hash.Four.join s)
  transform : ∀ a : Slice U64, a.val.length ≠ 256 → Stops (ntt.forward a) ∧ Stops (ntt.inverse a)

structure Claim : Prop where
  hashes : Keccak.Sponged
  fields : Fields ∧ Maps
  codes : Encodings ∧ Packing
  sharing : ∀ {F} {I : field.Scalar F} {m} [Fact m.Prime] (L : Laws I m), Sharing L
  streams : ∀ X, Reads X ∧ Draws X ∧ Gaussians X
  fips : Products ∧ ∀ X, Steps X
  signing : Sets ∧ Constants ∧ Statistic ∧ ∀ X, Picks X
  further : Cubic ∧ Words ∧ ∀ X, Singles X ∧ Keys X
  joined : Joined
  secrets : Secrets ∧ Refusals
end Refine.MoulinCore
