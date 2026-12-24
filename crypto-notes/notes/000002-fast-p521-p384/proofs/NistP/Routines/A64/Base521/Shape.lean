import NistP.Routines.A64.Base521.Entries
import NistP.Cores.P521AdxBase.TablesLarge
/-! # The shape of a comb, and its tables -/
namespace NistP.Routines.A64.Base521
open NistP.Word Isa.Word NistP.Models.P521Adx NistP.Cores

/-- (teeth - 1, columns, lowest place) of the four sets. -/
def sets : List (Nat × Nat × Nat) := [(8, 16, 384), (7, 15, 264), (7, 15, 144), (8, 16, 0)]
def signs : Nat := 528
def columns : Nat := 16
def looks : List Link.Look := combLooks sets columns
def tables : List Sched.Table := sets.map fun e => Sched.combTable e.2.2 e.2.1 e.1

theorem tables_ok : areCombs P521.toParams {} (P521.gx, P521.gy) tables P521Comb.TablesLarge.all = true := by
  change areCombs params521 {} (params521.gx, params521.gy) tables P521Comb.TablesLarge.all = true
  decide +kernel

end NistP.Routines.A64.Base521
