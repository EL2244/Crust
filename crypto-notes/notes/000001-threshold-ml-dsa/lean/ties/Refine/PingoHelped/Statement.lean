import Refine.PingoHelped.Statement.Parts
import Refine.PingoHelped.Statement.Draws
import Refine.PingoHelped.Statement.Rules
import Refine.PingoHelped.Statement.Desk
/-! # Pingo with helpers in Rust

The signer's pool and the coordinator for helpers online of the crate glaze-helped are translated to Lean by Charon and Aeneas (Rust.PingoHelped), on the
translation of pingo. The claims say that they compute a Lean text of the specification's steps on bytes (Statement.Steps and Desk),
whose masks, points, entries, foldings, scores, parts and responses are functions of the model Pingo. The calls of pingo
that read a row are claimed again on the twenty rows of this crate (Statement.Parts, Engine and Shape). The model has no helpers, so no
claim joins these steps to a game, and none bounds an adversary.

**Outside.** Two calls of the rotation that read floats enter as premises, and so does Prompt (each queue of the rounding ends within
2^56 turns). None of the three is shown. black_box and ct::open are read as the identity, Drop as no step, memory::Wiped of pingo as Box, and the allocator never
refuses. Refine.PingoHelped.Keys holds the claims on heads, records, stores, Approve from outside, the opening of a coordinator and key
generation, and shows that a key or coordinator that the code gives meets the premises here. Refine.PingoHelped.Ahead, AheadKeys and
Dealt hold the claims on the modules ahead and dealt. -/
