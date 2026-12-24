import Refine.GraupelReshare.Statement.Coordinator
/-! # The crate graupel-reshare refines the model of resharing

Statement/Calls reads the crate's hashes and ML-KEM as the model's, and Party and Coordinator hold one claim for each
public call of src/lib.rs. Statement/Stored has the record of tags at rest. Committee::register and the calls under other names
(src/named.rs) have no claim here. Statement/Game plays the security game on the calls of this crate and of graupel, and
Statement/Unforgeable joins it to the model's bounds.

The premises name the duties of a caller. It draws a uniform seed of 48 bytes for each start and uses it once. It passes
its own ML-KEM seed, secret and number, the committees of the line and the table of the key. It keeps one state for a
run and never copies it, and it keeps the record of tags secret and authentic. Its list of names has the party's committee and
number exactly if it holds a share, it lists them in one step with its write, and it removes no share while the keys of
its place stand. A dealt share is stored with its committee's hash and order.
The setting asks that the ML-KEM keys of all seats differ, which keys drawn apart meet except with small chance. -/
namespace Refine.GraupelReshare
def Claim : Prop := Participants ∧ (∀ C : Setting, C.Coordinates) ∧ TestsPlaces
end Refine.GraupelReshare
