import Refine.RimeSeeded.Statement.Bound
/-! # Rime with keys from seeds and repair, as the crate rime computes it

The claims on the translated crate on a key of suite 7, or of suite 11 up to five parties, with no option: key generation,
relay, recovery and repair (Statement/Keys), sessions and their coordinator (Statement/Calls), the forgery game played with
these calls (Statement/Game), and the model's bounds for it (Statement/Bound). The states of the code have private fields, so
the claims say that relations exist between these states and the model's, which the first calls set up and each call keeps.
The calls return on all incoming bytes in the translators' model of vectors, where memory does not run out, for descriptions
under 2^31 bytes and messages that leave room for their heads. Each step takes
its state by value, so the compiler lets a caller use it once; the translation does not show this, and the game's host keeps
to it. The outside calls follow the laws of Refine/Rime/Statement/Outside.lean, and a helper's refusal of a key of another length
rests on one more (Lengths). Outside the claims are the options, the lookup of other rows, the modules clear, halves, shaped,
batch, judge, clear_judge and dispute past the calls that refuse these keys, the modules host, link, open_link, clear_link and parts, and verify_stamped. Trusted are the compiler, the
translators and their models of Rust's library, num-bigint read as the integers, and ct::wiped! and ct::open read as their
bodies. Allocation succeeds. Timing and wiping have no claim. -/
namespace Rime.Tie.Seeded
def Claim : Prop := Refines ∧ Assembles ∧ Judged ∧ Expanded ∧ Unique ∧ Carries ∧ Bounded ∧ BoundedNamedRnd ∧ Lifts ∧ Exact ∧ ExactNamedRnd
end Rime.Tie.Seeded
