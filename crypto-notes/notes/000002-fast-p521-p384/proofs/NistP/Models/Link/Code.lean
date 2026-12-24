import NistP.Models.Link.Gather
import NistP.Models.Link.Picks
import NistP.Models.Link.Odd
import NistP.Models.Link.Build
import NistP.Models.Link.Laws
import NistP.Models.Specs.JacNDiff
import NistP.Models.Specs.JacNReframe
import NistP.Models.Specs.FrameAdd
import NistP.Models.Specs.FrameSub
import NistP.Models.Specs.FrameAddSym
import NistP.Models.Specs.FrameSubSym
import NistP.Models.Specs.JacJacN
import NistP.Models.Specs.JacNJac
import NistP.Models.Specs.JacNNeg
import NistP.Models.Specs.JacNOver
import NistP.Models.Specs.JacNXyzz
/-!
# A core as a list of steps, with the rules for sums over common denominators
-/
namespace NistP.Link
open NistP.Sched

/-- What the code contributes: its steps and results, the stages that run programs, rules for the other stages,
and facts about the inputs. -/
structure Code where
  steps : List Arith.Net.FStep
  res : List Arith.Net.Lin
  progs : List (Nat × Slp)
  extra : List Rule
  init : List Pat := []

/-- Rules 0 to 10. -/
def common : List Rule :=
  [Specs.jacN_diff.rule, Specs.jacN_reframe.rule, Specs.frame_add.rule, Specs.frame_sub.rule, Specs.frame_add_sym.rule,
    Specs.frame_sub_sym.rule, Specs.jac_jacN.rule, Specs.jacN_jac.rule, Specs.jacN_neg.rule, Specs.jacN_over.rule,
    Specs.jacN_xyzz.rule]

def sums : Act := .auto { over := Id.jacN, diff := 0, lift := 1, plus := 2, minus := 3, addSym := 4, subSym := 5 }

def commonEntries (C : Curve) (H : C.Point) : List (Entry C) :=
  [E.jac C, E.jacN C, E.xyzz C, E.tag C, E.base C H]

theorem common_sound (C : Curve) (H : C.Point) (more : List (Entry C)) (x : Nat) (R) :
    ∀ r ∈ common, r.Sound (interp (commonEntries C H ++ more)) x R :=
  List.forall_iff_forall_mem.1 ⟨Specs.jacN_diff.sound C _ x, Specs.jacN_reframe.sound C _ x, Specs.frame_add.sound C _ x,
    Specs.frame_sub.sound C _ x, Specs.frame_add_sym.sound C _ x, Specs.frame_sub_sym.sound C _ x,
    Specs.jac_jacN.sound C _ x, Specs.jacN_jac.sound C _ x, Specs.jacN_neg.sound C _ x, Specs.jacN_over.sound C _ x,
    Specs.jacN_xyzz.sound C _ x⟩

/-- The common rules, those of the routine, those of the code. -/
def Code.cfg (c : Code) (P : Params) (own : List Rule) (fin : List Nat) (tables : List Table) : Cfg where
  m := P.p
  n := P.n
  rules := common ++ own ++ c.extra
  progs := c.progs
  fin := fin
  tables := ⟨1, []⟩ :: tables

/-- The uses of the code's rules for stage `id`. -/
def Code.uses (c : Code) (own : List Rule) (id : Nat) : List Use :=
  c.extra.zipIdx.filterMap fun e =>
    match e.1 with
    | .real j _ => if j = id then some { rule := common.length + own.length + e.2 } else none
    | _ => none

/-- The stages do what the code says of them, for the recoded scalar `x`. -/
structure Code.Sound {C : Curve} (c : Code) (I : Interp C.Point C.F) (x : Nat)
    (R : Nat → List C.F → List C.F → Prop) : Prop where
  progs : ∀ e ∈ c.progs, ∀ a b, R e.1 a b → e.2.eval a = b
  extra : ∀ r ∈ c.extra, r.Sound I x R

theorem Code.Sound.cfg {C : Curve} {c : Code} {H more x R} (h : c.Sound (interp (commonEntries C H ++ more)) x R)
    {own : List Rule} (ho : ∀ r ∈ own, r.Sound (interp (commonEntries C H ++ more)) x R) (fin t) :
    (c.cfg C.toParams own fin t).Sound (interp (commonEntries C H ++ more)) x R :=
  ⟨fun r hr => (List.mem_append.1 hr).elim
    (fun hr => (List.mem_append.1 hr).elim (common_sound C H more x R r) (ho r)) (h.extra r), h.progs⟩

/-- Local values by their numbers. -/
def at' (l : List Nat) : List (Option Expr) := l.map fun i => some (.var i)

end NistP.Link
