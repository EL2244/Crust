import Refine.MoulinMajorityFull.Proof.AbsLine
import Refine.MoulinMajorityFull.Proof.HashTables
/-! # The class of outside functions, and the types at which the translation stops

The random oracles and ML-KEM enter the translated code through an instance X of the class below, which the generated
functions take as a variable. The modules beside this one define each function of the crate that the translation
leaves opaque, and Rust.Std those of Rust's library (outside.txt lists both). These models are trusted. A type here is
the model's own type, so a relation between code and model needs no map between the two. -/
open Refine.MoulinMajorityFull

/-- The tables of the oracles and of ML-KEM, the oracle calls that the models of hash.rs read, and the two reductions of
ring.rs, whose laws a proof takes as a premise. -/
class MoulinMajority.Rust.Ext extends Tables where
  /-- The value that the model of Held::times gives. It is free here, and HeldLaws ties it to the product mod P. -/
  heldTimes : ℤ → ℤ → ℤ
  /-- The value that the model of Held::least gives. It is free here, and HeldLaws ties it to its argument mod P. -/
  heldLeast : ℤ → ℤ
  /-- The oracle calls as functions that code can run, each equal to the table's own. -/
  calls : Calls toTables

/-- A run's line: the answers that it replays, the host, and where it stopped. -/
def moulin_majority_full.link.line.Line : Type := _root_.Refine.MoulinMajorityFull.Line
/-- The process of a party, with its disk, its random source and its host key. -/
def moulin_majority_full.participant.host.Host : Type := _root_.Refine.MoulinMajorityFull.Host
/-- A lazily reduced value is the integer that it holds. -/
structure moulin_majority_full.ring.integer.Held where (v : ℤ)
