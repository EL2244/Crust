import Aggregate.Circuit.Statement.Fidelity.Lists
/-! # Test of a recorded circuit against a term list, for unregistered keys

This module lists the layouts of the ten systems for unregistered keys, as in section 6 of specs/unregistered-keys.md. It
defines the executable test that compares a recorded circuit with the term list of such a system. Term lists are those
of section 6 of specs/aggregate-proof-system.md. The reader `read` and the test `check` come from the imported module,
and this module only supplies `check` with the layout of a system byte. -/

namespace Aggregate.Iop.Fidelity.Tie.Any

/-- The layouts of the ten systems for unregistered keys, each paired with its system byte. A layout lists mu, 6, 0, nb,
na, m - 5, sl and cut, then MU, MR and 4. The numbers are those of the table in section 6 of specs/unregistered-keys.md. -/
def lays : List (Nat × Lay) := [
  (109, ⟨20, 6, 0, 134, 1, 14, 8, 376832, 20, 19, 4⟩),
  (111, ⟨20, 6, 0, 134, 1, 14, 8, 376832, 20, 19, 4⟩),
  (13, ⟨20, 6, 0, 152, 1, 14, 8, 294912, 20, 19, 4⟩),
  (15, ⟨20, 6, 0, 152, 1, 14, 8, 294912, 20, 19, 4⟩),
  (29, ⟨22, 6, 0, 605, 2, 16, 9, 1245184, 22, 21, 4⟩),
  (31, ⟨22, 6, 0, 605, 2, 16, 9, 1245184, 22, 21, 4⟩),
  (141, ⟨20, 6, 0, 172, 1, 14, 8, 212992, 21, 19, 4⟩),
  (143, ⟨20, 6, 0, 172, 1, 14, 8, 212992, 21, 19, 4⟩),
  (169, ⟨22, 6, 0, 686, 2, 16, 9, 851968, 22, 21, 4⟩),
  (171, ⟨22, 6, 0, 686, 2, 16, 9, 851968, 22, 21, 4⟩)]

/-- The test that the recorded circuit `s` stands in the term list of the system with byte `byte`. It looks up the layout
in `lays`, parses `bytes` with `read`, and runs `check` with `valQ` on the parsed list, the layout, the auxiliary data
`P` and `s`. It returns `false` if `byte` is not in `lays` or if `read` fails. -/
def tie (byte : Nat) (bytes : List UInt8) (P : Cert) (s : Sh Q) : Bool :=
  match lays.lookup byte, read bytes with
  | some ly, some L => check valQ L ly P s
  | _, _ => false

end Aggregate.Iop.Fidelity.Tie.Any
