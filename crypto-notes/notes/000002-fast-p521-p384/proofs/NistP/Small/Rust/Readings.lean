import NistP.Small.Rust.FaultsOver
import NistP.Small.Port.Main384
import NistP.Small.Port.Main521
/-! # Controls: two further readings of the IR, in which noalias, readonly and nocapture are read, or bytes that hold nothing are secret -/
namespace NistP.Small.Rust.Readings
open NistP.Edge NistP.Small.Text

/-! ## noalias: the checks on results pass as well -/

def x86' (driver : ℕ → String) := program x86 "arch" "ifma521" "fastp_run_ifma521" (C521.heads ++ C.system) driver 0 true
def a64' (driver : ℕ → String) := program a64 "other" "neon384" "fastp_run_neon384" (C384.heads ++ C.system) driver 0 true
/-- verify and verify_prepared, whose table lookups the checker does not follow in this reading, end on one input. -/
def ends (P : Program) (D : Dump) (a n : ℕ) : Bool := Step.accepts P [Step.going P s!"fastp_call{a}_{n}" (steadyIn D a n) (steadyFirst D a) (.blank, Taint.input 1 none, 1)]
def cases521 : List Bool := let D := Text.Ifma521.dump 3; let h := Ifma521.head 4099
  [(0, 0), (1, 0), (2, 66), (5, 0)].map (fun c => Faults.ifma521.passes (x86' fun o => caller D h.1 h.2 Ifma521.pad 3 c.1 c.2 false o ++ shim "fastp_run_ifma521" (runsFor D c.1 c.2) [109, 129] []) 4099 c.1 c.2) ++
  [0, 3].map (fun i => Ifma521.builds (x86' fun o => preparer D h.1 h.2 Ifma521.pad 3 i o ++ Prep.shim D "fastp_run_ifma521" i [109, 129] (Prep.paceOf 4099)) 4099 i) ++
  [(made (x86' (maker 66 4099 0 "fastp_run_ifma521")) "fastp_new" (ownWords + 1 + storeWords)).isSome] ++
  [3, 4].map fun a => ends (x86' (caller D h.1 h.2 Ifma521.pad 3 a 64 false)) D a 64
#control aliases521 : cases521.all id = true
def cases384 : List Bool := let D := Text.Neon384.dump 4; let h := Neon384.head 4
  [(0, 0), (1, 0), (2, 48), (5, 0)].map (fun c => Faults.neon384.passes (a64' fun o => caller D h.1 h.2 Neon384.pad 3 c.1 c.2 false o ++ shim "fastp_run_neon384" (runsFor D c.1 c.2) [109, 119] []) 4 c.1 c.2) ++
  [3, 4].map (fun a => ends (a64' (caller D h.1 h.2 Neon384.pad 3 a 48 false)) D a 48) ++
  [0, 3].map fun i => Neon384.builds (a64' fun o => preparer D h.1 h.2 Neon384.pad 3 i o ++ Prep.shim D "fastp_run_neon384" i [109, 119] 0) 4 i
#control aliases384 : cases384.all id = true
def portable (driver : ℕ → String) := Port.program (Port.lowered "plain") "arch" "384" 6 (R384.nest "plain") 0 (C384.heads ++ C.system) driver (aliases := true)
/-- Without the unit for public inverses, which these calls do not need: in this reading its ways cannot be joined. -/
def late (P : Program) (a n : Nat) : Bool := open R384 Port C384 in
  Port.callOk P portable384 R384.T (R384.jobs.2.filter (·.sum.id != R384.code.early.id)) format384.le (R384.ms.map (·.map fun (L : Lane) => { L with ins := L.ins.map fun | Arg.bits d 0 64 => Arg.bits d 0 33 | a => a })) R384.aids (tidy 6 (72 + (tableWords portable384 a).1) R384.fetch) (fun i => [1, 128, 256].any (R384.fetch · == i)) a n
def casesPortable : List Bool := let h := R384.image "plain" 0
  [(0, 0), (1, 0), (2, 48), (5, 0)].map fun c => late (portable (caller C384.portable384 h.1 h.2 5 3 c.1 c.2 false)) c.1 c.2
#control aliasesPortable : casesPortable.all id = true

/-! ## junk 257: no branch, place, value that is promised noundef, or result depends on bytes that hold nothing, whatever the inputs -/

/-- A word of the input that the caller does not use -/
def spare (D : Dump) (a : ℕ) : ℕ := let t := tableWords D a; 89 + t.1 + t.2.1 + t.2.2 + givenWords - 1
def junked (D : Dump) (a : ℕ) (text : String) : String := (text.replace "int fastp_call" (refusing ++ "int fastp_call")).replace "W[2] = 0" s!"W[2] = 0, W[15] = in[{spare D a}], W[25] = 0, W[26] = W[15]"
def quiet (P : Program) (D : Dump) (a n : ℕ) : Bool :=
  Step.accepts P [Step.alike P "fastp_machine" false s!"fastp_call{a}_{n}" (steadyIn D a n) (steadyFirst D a) 0 [(0, 8 * spare D a), (8 * spare D a + 8, steadyIn D a n)]]
def glue (b : Build) (cpu a n : ℕ) (lowered := b.lowered) : Bool := let s := s!"fastp_run_{b.field}"
  quiet (handed s (program (Llvm.carried lowered) "" b.field s (C521.heads ++ C.system) (fun o => junked (b.D cpu) a (caller (b.D cpu) (b.head cpu).1 (b.head cpu).2 b.pad 3 a n false o) ++ gate (b.D cpu) s a) 257)) (b.D cpu) a n
def secret : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 64), (5, 0)]
#control junkGlue : ([ifma521, ifma384, ifma128521, ifma128384, avx2521, avx2384, mulx384, mulx521, neon521, neon384, words384, sve521, sve384].all fun b => secret.all fun c => glue b (b.cpus.headD 0) c.1 c.2) = true
def whole (b f : String) (L : ℕ) (nest : ℕ × ℕ × ℕ × ℕ) (D : Dump) (h : List ℕ × List ℕ) (a n : ℕ) : Bool :=
  quiet (Port.program (Llvm.carried (Port.lowered b)) "" f L nest 0 (C521.heads ++ C.system) (fun o => junked D a (caller D h.1 h.2 5 3 a n false o)) [] 257) D a n
#control junkPortable : (secret.all fun c => whole "x86" "384" 6 (R384.nest "x86") C384.portable384 (R384.image "x86" 0) c.1 c.2 && whole "a64" "521" 9 (R521.nest "a64") C521.portable521 (R521.image "a64" 0) c.1 c.2) = true
/-- Numbers whose words are not set to zero first are refused. -/
#control junkSeen : (let t := a64.replace "ptr align 8 %w, i8 0, i64 72" "ptr align 8 %w, i8 undef, i64 72"; t != a64 && !glue neon384 4 1 0 t) = true

end NistP.Small.Rust.Readings
