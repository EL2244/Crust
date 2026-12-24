-- Split by tools-kernel/intree.py.
import NistP.Routines.Doubles.CodeData
import NistP.Routines.Doubles.FrontCheck
import NistP.Routines.Doubles.Base.Points
import NistP.Cores.Glue.PreCheck
import Isa.Layer
import Isa.Realizable
import NistP.Kernel.Cert
/-! # The checks of the pieces on words, and of the contracts -/
set_option maxRecDepth 100000
namespace NistP.Routines.Doubles
open Isa Isa.Core Isa.X86 NistP.Word Isa.Word NistP.Arith.Glue NistP.Cores.P384Avx2

valued! entries : Tables := Base.points
valued picks : List Fn := [code.pick0.fn, code.pick1.fn, code.pick2.fn, code.pick3.fn, code.pick4.fn, code.pick5.fn]
def flat (f : Fn) : Bool := noAssert f.body && callsBelow 0 f.body

/-- A function of the System V convention that expects MXCSR = 0x1fbf and does not keep rbx, rbp and r13.  The places 21 to 23 are no registers. -/
def sig (name : String) (ins : List Nat) : Sig :=
  { entry := (prog.labels.lookup name).getD 0, args := ⟨144, true⟩ :: ins.map (⟨·, false⟩), stack := 23872, «alias» := false, clears := false, mx := some 0x1fbf,
    kept := [21, 22, 23], lost := [3, 5, 13] }

/-- Its contract, with all arguments public. -/
def contract (name : String) (ins : List Nat) : Contract := { (sig name ins).contract prog.data.length false with pub := List.range (ins.sum / 8) }

valued mode : Place × Val := (.reg Loc.mxcsr, .c 0x1fbf)

/-- c says what t says, where the stack lies at r modulo 32. -/
def fits (c t : Contract) (r : Nat) : Bool :=
  c.entry == t.entry && c.regions == t.regions && c.exit == t.exit && c.pub == t.pub && c.pre.all t.pre.contains && c.coarser (mode :: t.post) && t.pre.contains mode && c.aligns == [(prog.data.length, 32, r)]

/-- a and b say what t says, and have the same function. -/
def both (a b t : Contract) (f g : Fn) : Bool := fits a t 8 && fits b t 24 && t.aligns == [(prog.data.length, 16, 8)] && f == g

end NistP.Routines.Doubles
