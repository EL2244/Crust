import Gyre.Async.Proof.Keys.MapOneAlg
import Gyre.Async.Proof.Keys.TrueEval
import Gyre.Async.Proof.Model.OutputKey
import Gyre.Async.Witness.Keys.Val
open Gyre.Async.Arith.Forms Gyre.Async.Coupling Common
noncomputable section
namespace Gyre.Async.Game.Wit
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Gyre.Async.Coupling Classical
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48
variable [Pick] {s : Sid ℕ U} {D : Stmts ℕ U}
attribute [local irreducible] ctx

theorem keygen_vals (h : Flat s D) (hg : s.hd.kind = .keygen) (k : ℕ) :
    ctx.newVal s (shape1 ctx s D) (both s D) (JoinRun.trueW ctx s D) k = chunks K48 material k := by
  have hk : s.hd.kind ≠ .sign := by simp [hg]
  have h1 := h.ones hk
  set η := ctx.shape .none s 1 D
  set x := JoinRun.trueW ctx s D
  have isOne (n : ℕ) (h0 : 11280 ≤ n) (hn : n < 11292) : at0 η (Coupling.scal quiet (onFirst x)) n = 1 :=
    (ev_own _ n).symm.trans ((h1 n (by
      have := head_count quiet hg
      simp only [Plan.Sizes.count1] at this
      simp only [Plan.Sizes.own, if_neg hk]; omega)).trans (if_neg fun e => by omega))
  have hy : keyVals quiet η (both s D) (Coupling.scal quiet (onFirst x)) = some (material.s1, material.s2) := by
    refine Eq.trans ?_ (Sg.keyOf_roots Pick.slot)
    rw [keyVals]
    congr 1 <;> funext i
    · exact (ev_own _ _).symm.trans (slot_vals hk h1 hg i).1
    · rw [opened0, slot_opened ctx_circ hk h1 hg (v0 := both s D) rfl, show at0 η (Coupling.scal quiet (onFirst x)) (2 * i + 1) = 1 from
        (ev_own _ _).symm.trans (slot_vals hk h1 hg i).2, sub_add_cancel]
    · rw [cubes, slot_cube ctx_circ hk h1 hg (v0 := first s D) (vals := both s D) rfl rfl, Pick.cube]
  rw [shape1_eq', newVal_keygen ctx_circ hg x hy, chunks]
  refine congrArg vec (funext fun i => ?_)
  rw [blankVals, List.map_congr_left (g := fun _ => (1 : Fq)) fun g hg => isOne _ (by omega) (by have := List.mem_range.1 hg; omega),
    Blank.chunk, List.map_const', List.length_range, show material.ω = fun _ => 1 from rfl, List.ofFn_const 12]
theorem key_next {σ : State ℕ U} {pids xs s0 D0 vals} (hS : Setting ctx σ s pids xs fun k => shareOf ctx s0 D0 vals (k + 1))
    (ht : s0.hd.target = r4) (hn : s.chunks = s0.chunks')
    (hc : Ctx.counted .none s 1 D = [1, 2, 3, 4].map fun i => (i, hdOf ctx s i 0 (shareOf ctx s0 D0 vals (i - 1 + 1)))) {k : ℕ}
    (hk : k < s.chunks) : JoinRun.trueW ctx s D (.key k) = ctx.newVal s0 (shape1 ctx s0 D0) vals (JoinRun.trueW ctx s0 D0) k := by
  have hr0 : ctx.committeeOk s.committee = true := by rw [hS.committee]; exact ctx_committee
  rw [← Output.newChunk_zero]
  refine Output.key_eq (G := fun j => (ctx.newChunk s0 _ vals _ k j).1) hr0 hk (by rw [hc]; simp [Sid.t, hS.committee]) (fun d hd => ?_) ?_
  · rw [hc] at hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    have hv := Values.share_mem_layout ctx hk
    refine (((honestWith hr0 hS 0 hi).truePt ctx_good hv 0).trans (Dealing.dealPt_zero hr0 (four_nOk hS.four hi) _)).trans ?_
    have : i - 1 + 1 = i := (position_facts i hi).2
    simp only [Ctx.dealTot, this, shareOf, Ctx.newShare]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hn ▸ hk)]
    rfl
  · have := Output.isPoly_newChunk ctx s0 (shape1 ctx s0 D0) vals (JoinRun.trueW ctx s0 D0) k
    rwa [show s0.d' = s.d by simp [Sid.d', Sid.d, ht, hS.committee, r4]] at this
end Gyre.Async.Game.Wit
