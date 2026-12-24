import NistP.GoSmall.Asm.Units
import NistP.GoSmall.Check.WordUnits
import NistP.GoSmall.Words.Spec
/-! # What is stated of the units of words384 -/
namespace NistP.GoSmall.Trace
open Isa

/-- Six words hold the residue below m. -/
def Residue (m : ℕ) (x : List W) (v : ZMod m) : Prop := Words.Below 6 m x ∧ (Words.val 64 x : ZMod m) = v

/-- From the cells c to c'. -/
def Task.Made (t : Task) (m : ℕ) (c c' : ℕ → W) : Prop :=
  ∀ ν : Src → ZMod m, (∀ x ∈ t.lanes.flatMap (·.2.srcs), Residue m (x.cells.map c) (ν x)) →
    ∀ x ∈ t.lanes, Residue m (x.1.cells.map c') (x.2.value ⟨fun _ _ => [], fun _ _ => True⟩ (fun _ => []) ν)

/-- The number of cells up to the last that it reads or writes. -/
def Task.reach (t : Task) : ℕ := (t.written ++ t.sources).foldr (fun i k => max (i + 1) k) 0

end NistP.GoSmall.Trace

namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Trace

/-- The unit has a frame.  Cells are counted from the address w on. -/
def framedArm : Abi := { a64 := true, below := 32 }

structure Given (env : Env) (p : Program) (entry size : ℕ) (w : W) (args : List W) (s : State) : Prop where
  rip : s.rip = env.sym (.code entry)
  given : (List.range args.length).map (fun i => word s.mem (s.reg A64.spLoc) (i + 1)) = args
  data : Constants env p s.mem [(w, 8 * size), (s.reg A64.spLoc - 32, 32)]
  nowrap : 32 ≤ (s.reg A64.spLoc).toNat ∧ (s.reg A64.spLoc).toNat + 8 * (args.length + 1) ≤ 2 ^ 64 ∧ w.toNat + 8 * size ≤ 2 ^ 64
  apart : Apart w (8 * size) (s.reg A64.spLoc - 32) (32 + 8 * (args.length + 1))
  aligned : (s.reg A64.spLoc).toNat % 16 = 0

/-- As `Performs`, for pointers and numbers as arguments. -/
def Serves (env : Env) (p : Program) (label : String) (m : ℕ) (unit : String) : Prop :=
  ∃ entry, p.labels.lookup label = some entry ∧ ∃ T : List W → W → List ℕ → List ℕ → List Event, ∀ ptrs nums t w s u, wordTask unit ptrs nums = some t →
    Given env p entry t.reach w (ptrs.map (fun i => w + .ofNat 64 (8 * i)) ++ nums.map (.ofNat 64)) s →
    ∃ k s', run env k u s = some (s', T (framedArm.shown s) w ptrs nums) ∧ framedArm.Back s s' ∧ t.Made m (word s.mem w) (word s'.mem w) ∧
      (∀ x, s'.mem x = s.mem x ∨ Among (s.reg A64.spLoc - 32) 24 x ∨ ∃ i ∈ t.written, Among (w + .ofNat 64 (8 * i)) 8 x) ∧
      ∀ e ∈ T (framedArm.shown s) w ptrs nums, framedArm.Touches env p t w (s.reg A64.spLoc) (ptrs.length + nums.length - 1) e

end NistP.GoSmall.Asm
