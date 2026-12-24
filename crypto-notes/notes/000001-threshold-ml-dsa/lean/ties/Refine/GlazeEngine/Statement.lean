import Refine.GlazeEngine.Statement.Model
import Refine.GlazeEngine.Statement.Whole
/-! # The crate glaze-engine computes the pool of Glaze

The files under Statement hold the claims. Program holds the placement and the stages to the model's layout and program. Pool is the text of a
session on bytes, Calls holds the calls to it, and Met puts the lattice engine under it. Model joins the text to the games, and Honest to the
premises on coins of Refine.Glaze. Whole runs the translated drivers, and Joined, apart from this file, starts them on ready keys.

The claims hold for all values of the class Ext, with no law on it. Outside: the compiler, the translators, the models of the standard library and those
of Rust/MoulinCore and Rust/MoulinMPC (hashes, wiping and growth of secret vectors, and the supplied maps), an allocator that never refuses, timing, the wiping of stack and secrets, and
largest_row.
The cap of 24 on the rows of B² and lemma L are the model's (layoutFits), for chains up to 22 bits. No claim is on secrecy, on aborted runs beside the
model, on names and fresh bytes being new, or on what the hedge of fresh bytes gives. -/
namespace Refine.GlazeEngine
variable [glaze_engine.Ext]
def Computes : Prop := Places ∧ Meet ∧ Requests ∧ Pools
def Lattice : Prop := Seats ∧ Boxed ∧ Expands
def Whole : Prop := Returns ∧ Traced ∧ Says
omit [glaze_engine.Ext] in
def Joins : Prop := Composed ∧ InGame ∧ Delivers
omit [glaze_engine.Ext] in
def Honest : Prop := PoolEnds ∧ Deals ∧ Law ∧ Forms
end Refine.GlazeEngine
