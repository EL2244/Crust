import NistP.Small.Rust.FaultsOver
/-! # Control: the checks pass as well if objects are born with the byte 0xa5, and undef and poison consist of it -/
namespace NistP.Small.Rust.Junk
open NistP.Edge NistP.Small.Text

def with521 (driver : ℕ → String) := program x86 "arch" "ifma521" "fastp_run_ifma521" (C521.heads ++ C.system) driver 165
def with384 (driver : ℕ → String) := program a64 "other" "neon384" "fastp_run_neon384" (C384.heads ++ C.system) driver 165

def cases521 : List Bool := let D := Text.Ifma521.dump 3; let h := Ifma521.head 4099
    [(0, 0), (1, 0), (2, 66), (3, 64), (5, 0)].map (fun c => Faults.ifma521.passes (with521 fun o => caller D h.1 h.2 Ifma521.pad 3 c.1 c.2 false o ++ shim "fastp_run_ifma521" (runsOf D c.2) [109, 129] []) 4099 c.1 c.2) ++
    [3].map fun i => Ifma521.builds (with521 fun o => preparer D h.1 h.2 Ifma521.pad 3 i o ++ Prep.shim D "fastp_run_ifma521" i [109, 129] (Prep.paceOf 4099)) 4099 i
/-- x86-64 (without keys: the checker does not see through the word in which the point of 132 bytes ends). -/
#control ifma521 : cases521.all id = true

def cases384 : List Bool := let D := Text.Neon384.dump 4; let h := Neon384.head 4
    [(0, 0), (1, 0), (2, 48), (4, 32), (5, 0)].map (fun c => Faults.neon384.passes (with384 fun o => caller D h.1 h.2 Neon384.pad 3 c.1 c.2 false o ++ shim "fastp_run_neon384" (runsOf D c.2) [109, 119] []) 4 c.1 c.2) ++
    [0, 3].map fun i => Neon384.builds (with384 fun o => preparer D h.1 h.2 Neon384.pad 3 i o ++ Prep.shim D "fastp_run_neon384" i [109, 119] 0) 4 i
/-- the same on AArch64. -/
#control neon384 : cases384.all id = true

def keys (driver : ℕ → String) := program x86 "arch" "ifma384" "fastp_run_ifma384" (C384.heads ++ C.system) driver 165
def casesKeys : List Bool := let D := Text.Ifma384.dump 3; let h := Ifma384.head 4099
  [Faults.ifma384.passes (keys fun o => caller D h.1 h.2 Ifma384.pad 3 4 32 false o ++ shim "fastp_run_ifma384" (runsOf D 32) [109, 129] []) 4099 4 32,
   Ifma384.builds (keys fun o => preparer D h.1 h.2 Ifma384.pad 3 0 o ++ Prep.shim D "fastp_run_ifma384" 0 [109, 129] (Prep.paceOf 4099)) 4099 0]
/-- keys on x86-64. -/
#control ifma384 : casesKeys.all id = true

end NistP.Small.Rust.Junk
