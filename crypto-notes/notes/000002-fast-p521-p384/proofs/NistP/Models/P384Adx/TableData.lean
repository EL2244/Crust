import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import NistP.Models.P384Adx.Tables
import Isa.Include

/-!
# P-384 with 64-bit multiplications: the stored tables

The words are read from the table files. A table is stored by bytes: for each of an entry's twelve words, for
each group of sixteen entries, for each byte of the word, that byte of the sixteen entries.
-/
namespace NistP.Models.P384Adx
open Isa Isa.Core Isa.X86 NistP.Word Isa.Word

x86_program smallFile "small.S"
program_tables smallFile
x86_program largeFile "large.S"
program_tables largeFile

/-- Words as one number, the lowest first. -/
def pack : List W → Nat
  | [] => 0
  | w :: r => w.toNat + 2 ^ 64 * pack r

/-- The word of entry `i` in a block of 128 bytes. -/
def gather (block i : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => gather block i b + 2 ^ (8 * b) * (block >>> (8 * (16 * b + i)) % 256)

/-- Six words of entry `16 g + i`, from word `w` on. -/
def coord (blocks : List Nat) (groups g i w : Nat) : Nat → Nat
  | 0 => 0
  | u + 1 => coord blocks groups g i w u + 2 ^ (64 * u) * gather (blocks.getD ((w + u) * groups + g) 0) i 8

/-- The `16 groups` entries of the table that starts at word `start`. -/
def entries (ws : List W) (start groups : Nat) : List (Int × Int) :=
  let blocks := (rows 16 (12 * groups) (ws.drop start)).map pack
  (List.range (16 * groups)).map fun e =>
    ((coord blocks groups (e / 16) (e % 16) 0 6 : Nat), (coord blocks groups (e / 16) (e % 16) 6 6 : Nat))

def words (p : Program) : List W := (p.data.getD 0 default).words

/-- The file holds the tables in the order of their first digits. -/
def smallTables : List (List (Int × Int)) :=
  let ws := words smallFile
  [entries ws 2304 4, entries ws 3072 4, entries ws 768 8, entries ws 0 4]

def largeTables : List (List (Int × Int)) := (List.range 4).map fun e => entries (words largeFile) (1536 * e) 8

theorem smallTables_check :
    areCombs params384 scale (params384.gx, params384.gy) scheduleSmall.tables smallTables = true := by
  decide +kernel

theorem largeTables_check :
    areCombs params384 scale (params384.gx, params384.gy) scheduleLarge.tables largeTables = true := by
  decide +kernel

/-- STATUS: P-384 on 64-bit words: with the small tables as they are stored, the field-level model of
fixed-base multiplication gives Jacobian coordinates of `[k] G` with `Z ≠ 0` for every `1 ≤ k < n`. -/
theorem coreBase_shipped (twin : Bool) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, (combOf smallTables twin).coreBase k = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z :=
  coreBase_correct (combOf_ok rfl smallTables_check twin) h0 hk

/-- STATUS: The same with the large tables. -/
theorem coreBaseLarge_shipped (twin : Bool) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, (combOf largeTables twin).coreBaseLarge k = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z :=
  coreBaseLarge_correct (combOf_ok rfl largeTables_check twin) h0 hk

end NistP.Models.P384Adx
