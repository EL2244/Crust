import TCB.Modes
import Proof.Code.EdgeX86
import Proof.Code.EdgeA64
/-! # The entry and exit code -/
namespace PQ.Edge
open Isa Isa.Sym PQ.Code
open Isa.Core
open Isa.X86

def job (p : Program) (name : String) (a64 : Bool) (ins outs : List Loc) : Job :=
  let c := contract a64 ins [] p.data.length ((p.labels.lookup name).getD 0)
  { entry := c.entry, regions := c.regions, aligns := c.aligns, pre := c.pre, pub := c.pub, outs := outs.map .reg,
    nArg := ins.length, steps := 0, uses := [] }

theorem Leaf.intro {p name a64 ins post P f} {j : Job} {c : Contract} {fn : Fn}
    (ok : check p j = some (c, fn)) (uses : j.uses = []) (label : p.labels.lookup name = some c.entry)
    (same : contract a64 ins post p.data.length c.entry = { c with post := (contract a64 ins post p.data.length c.entry).post })
    (loose : c.coarser (contract a64 ins post p.data.length c.entry).post = true)
    (h : ∀ x, P x → fn.Pre noCalls x ∧ f x = fn.eval noCalls x) : Leaf p name a64 ins post P f :=
  ⟨c.entry, label, fun _ hl => meets_iff.2 <| same ▸
    ((check_sound hl ok (uses ▸ uses_nil)).mono (fun x hx => (h x hx).1) fun x hx => (h x hx).2).weaken loose⟩

segment enter edge_x86 (job edge_x86 "fastpq_edge_enter_x86" false [Loc.mxcsr] [rax]) until ret
segment leave0 edge_x86 (job edge_x86 "fastpq_edge_leave_sse2" false [7, 6] [rax, Loc.mxcsr]) until ret
segment leave2 edge_x86 (job edge_x86 "fastpq_edge_leave_avx2" false [7, 6] [rax, Loc.mxcsr]) until ret
segment leave5 edge_x86 (job edge_x86 "fastpq_edge_leave_avx512" false [7, 6] [rax, Loc.mxcsr]) until ret
segment dit edge_a64 (job edge_a64 "fastpq_edge_enter_dit" true [A64.ditLoc] [A64.ret]) until ret
segment ditSb edge_a64 (job edge_a64 "fastpq_edge_enter_dit_sb" true [A64.ditLoc] [A64.ret]) until ret
segment leaveDit edge_a64 (job edge_a64 "fastpq_edge_leave_dit" true [A64.argReg 0, A64.argReg 1] [A64.ret, A64.ditLoc]) until ret
segment leaveNeon edge_a64 (job edge_a64 "fastpq_edge_leave_neon" true [A64.argReg 1] [A64.ret]) until ret

macro "leaf " N:ident : tactic =>
  `(tactic| refine Leaf.intro $(Lean.mkIdent (N.getId ++ `ok)) rfl (by decide +kernel) (by kernel_rfl) (by decide +kernel) fun x hx => ?_)

macro "words" : tactic =>
  `(tactic| simp [Fn.Pre, Ok, Stmt.Ok, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, catEval, catNat, W.ext, Op.eval, W.ofBool, List.range_succ])

theorem enter_x86 : EntersX86 edge_x86 "fastpq_edge_enter_x86" := by
  leaf enter; rw [show enter.fn = ⟨1, [.cat [⟨.n 0, 0, 16⟩]], [.n 1]⟩ by kernel_rfl]; words

def leaveFn : Fn := ⟨2, [.cat [⟨.n 0, 16, 16⟩], .op .eqz (.n 2) (.c 0) (.c 0), .assert (.n 3), .cat [⟨.n 1, 0, 32⟩],
  .cat [⟨.c 63, 0, 6⟩, ⟨.n 0, 6, 26⟩]], [.n 4, .n 5]⟩

theorem leaveFn_spec (x : List W) (hx : (x.getD 0 0).toNat < 2 ^ 16) :
    leaveFn.Pre noCalls x ∧ [(x.getD 1 0).ext 0 32, x.getD 0 0 ||| 63] = leaveFn.eval noCalls x := by
  unfold leaveFn; words
  simp only [List.getD_eq_getElem?_getD] at hx
  generalize x[0]?.getD 0#64 = a at *
  have e : a.toNat >>> 16 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨by simp [e], BitVec.eq_of_toNat_eq ?_⟩
  have : a.toNat ||| 63 = 2 ^ 6 * (a.toNat / 2 ^ 6) + 63 := by
    rw [Nat.two_pow_add_eq_or_of_lt (by decide)]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_mul, show 63 = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      Nat.testBit_div_two_pow]
    by_cases h : i < 6
    · simp [h]
    · simp [h, Nat.le_of_not_lt h]
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show 63 % 2 ^ 64 = 63 from rfl, this]
  omega

theorem leave_sse2 : LeavesX86 edge_x86 "fastpq_edge_leave_sse2" clearedSse2 := by
  leaf leave0; rw [show leave0.fn = leaveFn by kernel_rfl]; exact leaveFn_spec _ ‹_›

theorem leave_avx2 : LeavesX86 edge_x86 "fastpq_edge_leave_avx2" clearedAvx2 := by
  leaf leave2; rw [show leave2.fn = leaveFn by kernel_rfl]; exact leaveFn_spec _ ‹_›

theorem leave_avx512 : LeavesX86 edge_x86 "fastpq_edge_leave_avx512" clearedAvx512 := by
  leaf leave5; rw [show leave5.fn = leaveFn by kernel_rfl]; exact leaveFn_spec _ ‹_›

def ditFn : Fn := ⟨1, [.cat [⟨.c 0, 0, 24⟩, ⟨.n 0, 0, 40⟩]], [.n 1]⟩

theorem ditFn_spec (x : List W) : ditFn.Pre noCalls x ∧ [x.getD 0 0 <<< 24] = ditFn.eval noCalls x := by
  unfold ditFn; words
  refine BitVec.eq_of_toNat_eq ?_
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem enter_dit : EntersA64 edge_a64 "fastpq_edge_enter_dit" := by
  leaf dit; rw [show dit.fn = ditFn by kernel_rfl]; exact ditFn_spec _

theorem enter_dit_sb : EntersA64 edge_a64 "fastpq_edge_enter_dit_sb" := by
  leaf ditSb; rw [show ditSb.fn = ditFn by kernel_rfl]; exact ditFn_spec _

theorem leave_dit : LeavesDit edge_a64 "fastpq_edge_leave_dit" := by
  leaf leaveDit; rw [show leaveDit.fn = ⟨2, [.cat [⟨.n 1, 0, 32⟩], .cat [⟨.n 0, 24, 1⟩]], [.n 2, .n 3]⟩ by kernel_rfl]; words

theorem leave_neon : LeavesNeon edge_a64 "fastpq_edge_leave_neon" := by
  leaf leaveNeon; rw [show leaveNeon.fn = ⟨1, [.cat [⟨.n 0, 0, 32⟩]], [.n 1]⟩ by kernel_rfl]; words

/-- The order of fences and writes of the mode, as stated in Challenge.lean. -/
theorem fences :
    (text edge_x86 "fastpq_edge_enter_x86").dropWhile (· != .v .ldmxcsr) = [.v .ldmxcsr, .s .mov, .s .lfence] ∧
    (∀ n ∈ ["fastpq_edge_leave_sse2", "fastpq_edge_leave_avx2", "fastpq_edge_leave_avx512"],
      ((text edge_x86 n).dropWhile (· != .s .lfence)).take 2 = [.s .lfence, .v .ldmxcsr] ∧ (text edge_x86 n).count (.v .ldmxcsr) = 1) ∧
    (text edge_a64 "fastpq_edge_enter_dit").drop 2 = [.a (.msrImm .dit 1), .a (.barrier .dsb), .a (.barrier .isb)] ∧
    (text edge_a64 "fastpq_edge_enter_dit_sb").drop 2 = [.a (.msrImm .dit 1), .a (.barrier .sb)] := by decide +kernel

end PQ.Edge
