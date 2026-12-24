import LargeTables.Statement.Engine.Honest
import LargeTables.Statement.Engine.Wedge
import LargeTables.Statement.Honest
import LargeTables.Statement.Wire.Translator
import LargeTables.Statement.Wire.Honest
import LargeTables.Statement.Programs.Ends

/-! # Frazil on the engine for large groups: the statement

Read the files in this order. Engine/Rings, Program, Batch, Real, Rules, Ideal and Simulator state the engine and its theorem, and Engine/Supply, Wedge and Honest
the dealing and an honest batch. Numbers, Vault, Signers, Simulator, Claims, Sampled and Honest state the signer over the ideal steps, and Wire its messages over
ideal batches. Programs/Frame, Batches and Keys hold the four programs, Lists and Game the whole protocol, Translator and Joined key generation and the
joined bound, Many the bound for many runs of key generation, and Ends the work of the forger and the step to the standard's game. -/
