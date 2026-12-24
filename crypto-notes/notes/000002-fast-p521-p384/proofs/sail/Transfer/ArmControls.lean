import Transfer.Way.FoundM2p384
import Transfer.ArmSearch
/-! # Controls: faults in the text or in the plan, which the checks of Signs.lean and the guards refuse -/
namespace Compose.Arm
open NistP Isa Isa.Core NistP.Small NistP.Small.A64
open Isa.A64 (xLoc)

def nop : Instr := { mn := .a .nop }
def copy (i : ℕ) : Instr := machine.code.getD i nop
def jump (j : ℕ) : Instr := { mn := .a .b, ops := [.label (.code j)] }
def link (d s : ℕ) : Instr := micro { sets := [(xLoc d, move (xLoc s))] }
def first (q : Micro → Bool) (from' : ℕ) : ℕ := from' + (machine.code.drop from').findIdx fun x => (sem x).any q
def comb : Site := siteOf plan (Routed.use Routed.M2p384.base' base)
def times : Site := plan.sites.getD 1 comb

/-- The checks on the text, with marks that are searched anew -/
def still (l : Changes) : Bool :=
  let p := patch l machine; let τ := tagsOf plan p
  let D := spread p (plan.sites.map (·.back)) (fun _ μ => touches μ (xLoc 30)) fun _ => false; let D0 := spread p (plan.entries.map (· + 1)) (fun _ _ => false) (· == plan.enter)
  plan.ok D D0 p && plan.sites.all (fun z => τ.starts z.pac z.aut) && p.code.zipIdx.all fun x => plan.fine D D0 size x.1 x.2 && plan.tagged τ size x.1 x.2
#control unchanged : still [] = true
#control jump_to_paciasp : still [(comb.back + 3, jump comb.pac)] = false
#control jump_behind_call : still [(comb.back + 3, jump comb.back)] = false
#control link_read_behind_call : still [(comb.back, link 0 30)] = false
#control link_written_before_paciasp : still [(1, link 30 1)] = false
#control no_return_behind_autiasp : still [(comb.aut + 1, nop)] = false
#control inner_link_lost : still [(first (·.sets == [(xLoc 30, move (xLoc 28))]) times.pac, nop)] = false
#control inner_link_stored : still [(first (·.sets == [(xLoc 28, move (xLoc 30))]) times.pac + 1, copy (times.pac + 7))] = false
#control link_not_loaded : still [(times.aut - 6, nop)] = false

open Routed.M2p384 (base' groups) in
/-- The way of the first program that calls the routine -/
def way (onBase : List (ℕ × List Place × Contract)) (bounds : List (ℕ × Contract)) (units : Units) (quiet : Done) (dump : Dump) (U : Setup) (Z : Plan) (l : Changes) : Bool :=
  let g q := Z.guarded (patch l q)
  (bareUnits (g base0) bases.length [ready Z (Routed.use base' base)] (handled Z (g base0) base field384w 65543 [(base', onBase)] bounds units)).any fun d =>
    groups.all fun ms => passes Z base (g base0) (g base8) (g base16) (g base) U quiet d dump ms (kind dump (dump.own.headD 0)) (·.run (dump.own.headD 0))
open Routed.M2p384 in
local notation "comes" => way onBase bounds units quiet dump (Routed.reducing setup384w)
#control whole : comes plan [] = true
#control other_depth : comes { plan with depth := plan.depth - 16 } [] = false
#control other_site : comes { plan with sites := plan.sites.map fun z => if z.pac = comb.pac then { z with back := times.back } else { z with back := comb.back } } [] = false
#control entry_left_out : comes { plan with entries := plan.entries.take 1 } [] = false
#control other_sp_at_call : comes plan [(comb.back - 2, copy (comb.back - 4))] = false
#control link_not_restored : comes plan [(plan.leave - 1, nop)] = false
#control entered_twice : comes plan [(plan.enter + 1, jump plan.enter)] = false

end Compose.Arm
