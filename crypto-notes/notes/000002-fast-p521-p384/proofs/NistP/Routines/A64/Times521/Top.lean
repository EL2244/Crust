-- Split by tools-kernel/intree.py.
import NistP.Routines.A64.Times521.Times
import NistP.Routines.A64.Times521.Look
import NistP.Arith.NetFind
import NistP.Cores.Common.Scaled
import NistP.Routines.A64.Times521.TopData
import NistP.Routines.A64.Times521.Topx0
import NistP.Routines.A64.Times521.Topx1
import NistP.Routines.A64.Times521.Topx2
import NistP.Routines.A64.Times521.Topx3
import NistP.Routines.A64.Times521.Topx4
import NistP.Routines.A64.Times521.Topx5
import NistP.Routines.A64.Times521.Topx6
import NistP.Routines.A64.Times521.Topx7
/-! # [k]P on P-521 for AArch64: the whole routine -/
namespace NistP.Routines.A64.Times521
open Isa Isa.Sym NistP.Arith NistP.Arith.Net NistP.Word Isa.Word NistP.Link NistP.Models NistP.Cores
open NistP.Models.P521A64 (doubling twice finishActs tableOneActs)

set_option maxRecDepth 8000

theorem stages_meet : ∀ id i o, sides[id]? = some (i, o) → Meets params521.p i o (means.fn id) (R id) := by
  have z : ∀ f, Meets params521.p none'.1 none'.2 f fun _ _ => True := fun _ _ _ => ⟨⟨nothing, nothing, nothing, nothing⟩, trivial⟩
  intro id i o h
  match id, h with
  | 0, h | 2, h | 7, h | 8, h | 9, h => cases h; exact z _
  | 1, h => cases h; rw [fn_eq (f := code.table.fn) rfl]; exact (table.refines _).meets
  | 3, h => cases h; rw [fn_eq (f := code.begin.fn) rfl]; exact (begin.refines _).meets
  | 4, h => cases h; rw [fn_eq (f := code.double.fn) rfl]; exact (double.refines _).meets
  | 5, h => cases h; rw [fn_eq (f := code.double_add.fn) rfl]; exact (double_add.refines _).meets
  | 6, h => cases h; rw [fn_eq (f := code.finish.fn) rfl]; exact (finish.refines _).meets
  | 10, h => cases h; exact picks
  | _ + 11, h => cases h

theorem net_ok : (sameFn (pickTable (9 ≤ ·) wide 0) 2 code.core_2.fn flat &&
    checkFn params521.p sides «found».2.2 (scaledIn params521.p params521.n fmt521) (looseOut 3 fmt521) flat «found».1 «found».2.1 &&
    steps.any fun s => s.id == 10 && s.args.head? == some (.var 0)) = true := by cert_decide

theorem model_ok : (model.progsOne && model.stepsOne steps «found».2.1 false && model.stepsOne steps «found».2.1 true) = true := by
  cert_decide

/-- STATUS: the word function of fastp521_core_mul_a64_v2 gives Jacobian coordinates of [k]P, in loose limbs, for Jacobian coordinates
of a point P of P-521 in canonical limbs and 1 ≤ k < n. -/
theorem coreMul : CoreScaled P521 fmt521 (code.core_2.fn.eval means) := by
  have n := net_ok
  have m := model_ok
  simp only [Bool.and_eq_true] at n m
  rw [funext (sameFn_sound (has.inlines _) n.1.1)]
  refine (checkFn_sound n.1.2 stages_meet).mono ?_
  rintro a b ha - ⟨v, hv, hf, hb⟩ P hP
  have hs := n.2
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨s, ms, e1, e2⟩ := hs
  have k := (show R 10 _ _ from e1 ▸ (show R s.id _ _ from hf s ms)).1
  have a0 : a.getD 0 0 = (s.args.map (·.eval v)).getD 0 0 := by
    rw [hv, show a.length = 4 from ha, List.getD_eq_getElem?_getD (l := s.args.map _), List.getElem?_map, ← List.head?_eq_getElem?, e2]
    exact (Lin.eval_var v 0).symm
  exact MulStages.soundOne (g := model) (R := R) m.1.1 (fun τ => by cases τ; exacts [m.1.2, m.2])
    ⟨fun _ _ h => h.2, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩ ha ⟨v, hv, hf, hb⟩ (a0 ▸ k.1) (a0 ▸ k.2) hP

-- CERT fastp521_core_mul_a64_v2 whole correct,constant-time,safe,abi NistP.Routines.A64.Times521.layer
/-- STATUS: fastp521_core_mul_a64_v2, called by the procedure call standard of AArch64, touches only its buffers, its stack and
its constants, runs in constant time, and writes Jacobian coordinates of [k]P.
The result is stated for 1 ≤ k < n and canonical Jacobian coordinates of finite points of the curve. Buffers that are written overlap no other buffer. -/
theorem layer : Isa.A64.Layer prog "fastp521_core_mul_a64_v2" code.core.sig false Shell.P521.CoreMulScaled :=
  code.core.layer (F := means) (impl rfl) (impl rfl) (impl rfl) (impl rfl) (impl rfl) (impl rfl) (impl rfl)
    (fun x => (has 8 _ rfl x).2.1 (has.pre_all wide_ok.1 wide_ok.2 (fun _ h _ => by rw [means, (close_open _ _ _ h).2]; trivial) 8 x))
    (Shell.P521.coreScaled coreMul)

end NistP.Routines.A64.Times521
