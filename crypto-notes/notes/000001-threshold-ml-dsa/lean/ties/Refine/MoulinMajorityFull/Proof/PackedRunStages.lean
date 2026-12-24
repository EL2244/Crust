import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedGivenCalls
import Refine.MoulinMajorityFull.Proof.PackedRunCoinDefs
import Refine.MoulinMajorityFull.Proof.PackedRunFlow
import Refine.MoulinMajorityFull.Proof.PackedShapeLayoutRead
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {Self S : Type} (C : Setting G Self S)

abbrev line2 (z : Self × packed.prepare.Flow) : Line := C.line z.1
abbrev line3 (z : Self × packed.prepare.Flow × Slice circuit.Coin) : Line := C.line z.1
abbrev Drawn (γ : ℕ → Broadcast G) (d : audit.Drawn) : Prop := Audit.DrawnIs d C.t (γ 3).audited (γ 3).rows

def Dealt2 (fl : packed.prepare.Flow) (x : Self) (γ : ℕ → Broadcast G) (s : S) : Prop := ∃ mw ms, Stage C 3 x s γ fl mw ms ∧
  Packed.Boardable fl.packed C.t C.party (C.V s) γ 3 mw ∧ fl.packed.wide.claims.val.length = 1 ∧ fl.packed.wide.received.val = 0 ∧
  ∀ e ∈ fl.packed.named.val, e.2.1.kind = .Square
def After4 (d : audit.Drawn × alloc.vec.Vec (Std.Array program.Masked 3#usize) × program.Wires) (z : Self × packed.prepare.Flow)
    (γ : ℕ → Broadcast G) (s : S) : Prop := ∃ mw ms, Stage C 5 z.1 s γ z.2 mw ms ∧ Drawn C γ d.1 ∧
  SumsAt C.t (C.V s) mw d.2.1.val ∧ BitsAt C.t (C.V s) mw d.2.2
def After6 (d : alloc.vec.Vec circuit.Coin × alloc.vec.Vec packed.prepare.Made) (z : Self × packed.prepare.Flow)
    (γ : ℕ → Broadcast G) (s : S) : Prop := ∃ mw ms, Stage C 7 z.1 s γ z.2 mw ms ∧ CoinsAt C.t (C.V s) 7 mw d.1.val ∧
  MadeAt C.t (C.V s) C.party (γ 3) (C.R.read s) z.2.packed.summed ms d.2.val
def After7 (made : List packed.prepare.Made) (d : alloc.vec.Vec program.Masked × alloc.vec.Vec field.Fq)
    (z : Self × packed.prepare.Flow × Slice circuit.Coin) (γ : ℕ → Broadcast G) (s : S) : Prop := ∃ mw ms,
  Stage C 8 z.1 s γ z.2.1 mw ms ∧ CoinsAt C.t (C.V s) 8 mw z.2.2.val ∧
  MadeAt C.t (C.V s) C.party (γ 3) (C.R.read s) z.2.1.packed.summed ms made ∧ UAt C.t (C.V s) γ ms d.1.val ∧
  Tab IsQ d.2.val (1536 * C.t.attempts) fun j => ((γ 7).word j).2
def After11 (made : List packed.prepare.Made) (u : List program.Masked) (d : alloc.vec.Vec (Usize × program.Wires))
    (z : Self × packed.prepare.Flow × Slice circuit.Coin) (γ : ℕ → Broadcast G) (s : S) : Prop := ∃ mw ms,
  Stage C 12 z.1 s γ z.2.1 mw ms ∧ Packed.Test C.t γ 11 ∧
  MadeAt C.t (C.V s) C.party (γ 3) (C.R.read s) z.2.1.packed.summed ms made ∧ UAt C.t (C.V s) γ ms u ∧
  GoodAt C.t (C.V s) γ z.2.1.packed.summed ms d.val
def Past (m : ℕ) (γ γ' : ℕ → Broadcast G) : Prop := ∀ e ≤ m, γ' e = γ e
end Refine.MoulinMajorityFull.PackedRun
