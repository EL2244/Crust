import Refine.MoulinMajorityFull.Main.BaseMeets
/-! # The translated hashes meet FIPS 202 and SP 800-185, and the encodings, draws, fields and steps of ML-DSA meet the
game

The translated Keccak code computes SHA3-512, both SHAKEs, cSHAKE256 and KMACXOF256, as defined by hand from the
standards. Each model of a hash in the main translation equals this code where the table holds the standard function.
The translated encodings, draws, field operations and steps of ML-DSA-65 give the game's values. fips.rs is held
against the game's definitions (Common.MLDSA), not against the standard. Fips204.Main.agrees and
Fips204.Streams.agrees relate the game's verifier and ExpandA to FIPS 204, and no claim here uses them.

*Translated.* Rust.MoulinMajorityFullHash holds the Keccak code of hash.rs. Rust.MoulinMajorityFull holds its encodings and draws,
fips.rs, lift.rs and field.rs.

*Modelled.* In the main translation: eleven functions of hash.rs that hash or squeeze (no translated code calls one of
them, hash_encoded), spend, Line::fresh, and the wipe and room of Secret. In the second: aligned and wipe. In both:
the library of Aeneas and Rust.Std. A table of roots is formed at each read, allocation succeeds, and a drop is no
step.

*Premises.*
- Lengths. A label has fewer than 2^31 bytes, a part fewer than 2^61, and the sum of the lengths fits a word.
- Hashes. shake has the rate 136 or 168, lanes gets 544 bytes for each group of four blocks, and at most four unread
streams are joined. A standard table is left free at an input of ExpandA whose first 1,344 bytes give fewer than 256
values. The claim on the source takes a host whose read succeeds.
- Draws. A draw stays within 2^25 bytes and 2^21 values. A sample of a field has 3 or 6 bytes, and value finds one
among the first usize::MAX.
- Values. SampleInBall is served by 256 bytes. Vectors have their lengths, values lie in range, and a dither has size
below 2^62. A dot product has fewer than 2^32 places, reduce_sum takes a value below 2^120, and weigh a degree of at
most 32.

*Left out.*
- One theorem on the main translation with the Keccak code in the place of the models: each model is tied alone. The
bounds of Main.Signer and Main.Coordinator take random tables and do not use the claims on the standard functions.
- Claims of their own on wire.rs, Secret and inverse_root, which the stated calls use.
- That round_to_q rounds (q x + d) / P: the claim gives its value by a formula.
- The lock and the read of the random source (Main.Calls has its count), and what the code gives after a spent draw.
- SampleInBall past 256 bytes, and an accepted signature at standard tables.
- Time, memory and wiping. -/
namespace Refine.MoulinMajorityFull.Base

/-- The claims. standards: the Keccak code computes the standard functions. models: each model of a hash equals its code
where the table is standard, the source is seeded as its model says, and standard tables exist. hash: the encodings,
the models against the game's oracles, and the draws. fields and fips: field.rs, lift.rs and fips.rs against the game.
met: inputs that meet the premises. -/
structure Claims : Prop where
  standards : Standards
  models : Keccak.Sponged ∧ Sourced ∧ HasStandard
  hash : Encodings ∧ ∀ X, Oracles X ∧ Draws X
  fields : Fields ∧ Others
  fips : Products ∧ Decoded ∧ ∀ X, Steps X
  met : Met

/-- All of them hold. -/
theorem claims : Claims :=
  ⟨standards, ⟨Keccak.sponged, sourced, has_standard⟩, ⟨encodings, fun X => ⟨oracles X, draws X⟩⟩, ⟨fields, others⟩,
    ⟨products, decoded, steps⟩, met⟩
end Refine.MoulinMajorityFull.Base
