import RobustTables.Witness.Coded.Met
import RobustTables.Witness.Coded.Wins
import RobustTables.Witness.Coded.Played
import RobustTables.Witness.Coded.ControlsProbe
import RobustTables.Witness.Coded.Bare

/-! # Accounts on finite data: all witnesses and controls

**Limits.** The numbers for ring elements, slots and digests and the code for signed texts come from counting, so no witness shows cheap maps. Texts have a fixed length, and numbers lie
under the size of their ring or set. No size is stated for the ring of words and the rings in it, and no bound for the numbers of signatures. The played account is on single keys, with no
product and no fold. No played account or answer has a corrupt prover, a rule, a further mask, a listed value or a dispute, and no played adversary calls the table of known streams. The
simulator is played on two digests alone, and the forger that wins asks for the key alone. No control drops the veil or the signature in the game on data. -/
