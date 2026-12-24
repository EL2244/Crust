import Gyre.Async.Proof.Fallback.MapMStepProof
import Gyre.Async.Proof.Keys.MapMStepCols
import Gyre.Async.Proof.Keys.MapStepProof
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Hiding Classical Gyre.Async.Base.Gap Gyre.Async.Both Gyre.Async.Game
open Gyre.Async.Fallback (dealtOf pubM dealsM mul_meets MulSame veiled_veiled weightOn)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω ω' : Ω I} {σ : State ℕ (V L)} {a : Foe L} {n : ℕ}
variable {s : Sd L} {k j : ℕ} {pub : Pub ℕ (V L)} {m : Rec L} {pf : Proof ℕ (V L)}

theorem c_weight (E : Env L) (ω : Ω I) : (E.c ω).weight = fun s ds st j hs => weightOn ω.υ s ds st j (E.p.veiled s j hs) := rfl
theorem reads_veiled {ys hs hs'} (e : E.p.veiled s j hs' = E.p.veiled s j hs) : ReadAlike (E.c ω) (E.box ω) s ys pub k j hs hs' :=
  ⟨by rw [c_weight]; exact congrArg (weightOn ω.υ s pub.deals (.pre k) j) e,
    congrArg (fun v ts b => (diag (nth (ω.υ ⟨s, pub.deals, .pre k, j, 1, ⟨none, v, ts, []⟩⟩) b) : V L)) e,
    congrArg (fun v ts => chain fun last w => ω.υ ⟨s, pub.deals, .pre k, j, if last then 3 else 2, ⟨none, v, ts, w⟩⟩) e⟩
section Fields
variable (p : Game.Setup L) (w : Public) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L)
  (circ : Circ Fq (V L) ℕ)
theorem own_mulMasked (s ys pub st j hs ts) : (p.own w τ τ' υ π circ).mulMasked s ys pub st j hs ts =
    mulMaskedP (p.own w τ τ' υ π circ) (boxOf p τ υ circ) s ys pub st j hs ts := rfl
theorem own_mulForms (s ys pub st j pf e) : (p.own w τ τ' υ π circ).mulForms s ys pub st j pf e =
    if pf.masked.length = 2 * (boxOf p τ υ circ).rounds s ys st 2 + 2 then
      mulFormsP (p.own w τ τ' υ π circ) (boxOf p τ υ circ) s ys pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩ := rfl
theorem own_weight : (p.own w τ τ' υ π circ).weight = fun s ds st j hs => weightOn υ s ds st j (p.veiled s j hs) := rfl
theorem box_mul (p : Game.Setup L) (τ₁ circ₁) : (boxOf p τ υ circ).mulCalls = (boxOf p τ₁ υ circ₁).mulCalls ∧
    (boxOf p τ υ circ).mulTheta = (boxOf p τ₁ υ circ₁).mulTheta := ⟨rfl, rfl⟩
theorem at_mu (Δ D j) : (E.at ω ω' Δ m s D j).circ.mu = (E.c ω).circ.mu ∧ (E.at ω ω' Δ m s D j).circ.zero = (E.c ω).circ.zero :=
  ⟨rfl, rfl⟩
end Fields
theorem at_weight (hυ : ω'.υ = ω.υ) (Δ D j) : (E.at ω ω' Δ m s D j).weight = (E.c ω).weight := by
  rw [Env.at, Env.own, own_weight, hυ, c_weight]

namespace MulAt
variable (h : MulAt E ω σ s k pub)
include h
theorem keep (hf : proofM E σ s k j = some pf) (hj : j ∈ s.members) (hh : (E.c ω).honest s j = true)
    (e3 : mulMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts (E.pt ω s pub j) = pf.masked) :
    mulMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts (E.pt' ω Θ σ s pub j) = pf.masked ∧
      ∀ e < 2, (mulFormsP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf e).ev (E.pt' ω Θ σ s pub j) =
        (mulFormsP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf e).ev (E.pt ω s pub j) := by
  obtain ⟨a, ha⟩ := h.lag_unit hj hh
  have e4 : pf.masked.length = 2 * (E.box ω).rounds s ((E.c ω).shapes .none s pub.deals) (.pre k) 2 + 2 := by
    rw [← e3]; exact chainMasked_length ..
  have key := chain_keep (half (E.c ω)) _ _
    ((E.box ω).mulCalls s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts).zeta
    _ _ (mulSum (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts) _
    (fun v => (mulCalls_in E ω _ _ _ _ _ _ _ v).2.2.2) _ (E.pt' ω Θ σ s pub j) e3 rfl rfl fun n hn => by
      have ht := h.attempts_sim (Θ := Θ) j
      rw [ListAt.moved] at ht
      have hx := fun t => triple_reads (ω := ω) (vals := pub.vals) (k := k) ht t
      simp only [Ctx.shapeOn] at hx
      have hi : ∀ y : V L, E.p.lag s j • (Ring.inverse (algebraMap Fq (V L) (E.p.lag s j)) * y) = y := fun y => by
        have : IsUnit (algebraMap Fq (V L) (E.p.lag s j)) := (IsUnit.of_mul_eq_one a ((mul_comm ..).trans ha)).map _
        rw [Algebra.smul_def, ← mul_assoc, Ring.mul_inverse_cancel _ this, one_mul]
      conv_lhs => rw [Env.pt', Pi.add_apply, Pi.smul_apply, h.moves_mask hj hn]
      simp only [Env.later, h.pub, hf, Env.mmask, if_pos hh, hi, c_mulForms, if_pos e4, mulFormsP, map_smul, (hx _).1, (hx _).2]
  refine ⟨key.1, fun i hi => ?_⟩
  simp only [mulFormsP]
  interval_cases i
  exacts [key.2.1, key.2.2]
def Lin (E : Env L) (ω : Ω I) (Θ : One L) (σ : State ℕ (V L)) (s : Sd L) (k : ℕ) (pub : Pub ℕ (V L)) (j : ℕ) (pf : Proof ℕ (V L)) : Prop :=
  ∀ e < 3, (mulFormsP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf e).lin (E.moves ω Θ σ s pub) =
    if e < 2 then 0 else mulEndGap (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub k j pf
      (mulGap (E.c ω) (E.box ω) (E.gap ω Θ s pub k) s ((E.c ω).shapes .none s pub.deals) pub k j pf.hashes pf.ts)
theorem lin_honest (hf : proofM E σ s k j = some pf) (hj : j ∈ s.members) (hh : (E.c ω).honest s j = true)
    (ht : pf.ts = tsOf s.f ((E.c ω).weight s pub.deals (.pre k) j pf.hashes) (E.cols ω s pub k j).1 (E.cols ω s pub k j).2)
    (e3 : mulMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts (E.pt ω s pub j) = pf.masked) :
    Lin E ω Θ σ s k pub j pf := by
  obtain ⟨a, ha⟩ := h.lag_unit hj hh
  obtain ⟨k1, k2⟩ := h.keep (Θ := Θ) hf hj hh e3
  have l1 : (E.c ω).preVals s (.first ((E.c ω).shapes .none s pub.deals)) pub.vals k (E.pt ω s pub j) = E.list ω s pub k j :=
    h.list_eq j
  have l2 := h.shift_list (Θ := Θ) j
  rw [ListAt.moved, Ctx.shapeOn] at l2
  refine mul_honest_lin _ _ ha _ _ pf (mul_meets (show 2 ≤ 256 by omega) (box_fits E ω) (h.mul _) _ pf (by rw [l1]; exact ht) e3)
    (mul_meets (show 2 ≤ 256 by omega) (shift_fits _ _ _ _ (box_fits E ω))
      (h.mul (.first ((E.c ω).shapes .none s pub.deals))) _ pf ?_ ?_) k2
  · rw [l2]
    exact ht.trans (h.ts_keep hf hj hh).symm
  · rw [shift_mulMasked]
    exact k1
theorem lin_corrupt (hf : proofM E σ s k j = some pf) (hj : j ∈ s.members) (hh : ¬ (E.c ω).honest s j = true) :
    Lin E ω Θ σ s k pub j pf := by
  refine mul_held_lin _ _ _ _ _ _ _ _ (two_half _ (show 2 ≤ 256 by omega)) pf
    (fun v => (mulCalls_in E ω _ _ _ _ _ _ _ v).2.2.2) _ fun n hn => ?_
  have hx := fun t => triple_lin (ω := ω) (vals := pub.vals) (k := k) (h.attempts_moves (Θ := Θ)) t
  simp only [Ctx.shapeOn] at hx
  have hl : (listOf (E.c ω) s (.first ((E.c ω).shapes .none s pub.deals)) pub.vals (.pre k)).length = E.len ω s pub k :=
    List.length_map _
  have hs : linL (E.moves ω Θ σ s pub) (mulSum (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts) =
      linL (E.first ω Θ s pub.deal) (thirdSum (mulW (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts)
        (listOf (E.c ω) s (.first ((E.c ω).shapes .none s pub.deals)) pub.vals (.pre k))) -
      ∑ q ∈ Finset.range (((listOf (E.c ω) s (.first ((E.c ω).shapes .none s pub.deals)) pub.vals (.pre k)).length + s.f) / (s.f + 1)),
        ∑ g ∈ Finset.range s.f, ∑ i ∈ Finset.range s.f, (E.c ω).weight s pub.deals (.pre k) j pf.hashes q *
          omegaAt (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts (g + 1) * (j : V L) ^ (1 + i) *
            E.zerosOf ω Θ s pub k q (g + 1) (1 + i) := by
    simp only [mulSum, thirdSum, map_sub, map_add, map_sum, map_smul, linL_const, linL_proj, (hx _).2.2, smul_eq_mul]
    rw [Finset.sum_eq_zero fun g hg => ?_, zero_sub, neg_add_eq_sub]
    · refine congrArg _ (Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun i hi => ?_)
      have hg := Finset.mem_range.1 hg
      have hi := Finset.mem_range.1 hi
      rw [h.moves_zero (by rw [hl] at hq; exact Finset.mem_range.1 hq) (by omega) (by omega) (by omega) (by omega)]
    · rw [h.moves_mu hj (Nat.le_of_lt_succ (Finset.mem_range.1 hg))]
      simp only [Env.later, h.pub, hf, if_neg hh, sub_zero, mul_zero]
  rw [h.moves_mask hj hn]
  simp only [Env.later, h.pub, hf, Env.mmask, if_neg hh, hs, map_smul, (hx _).1, (hx _).2.1]
  rfl
theorem at_same (hw : E.Wants ω m s pub (.pre k)) (hk : Keeps E ω Θ s pub k) (hυ : ω'.υ = ω.υ) (j : ℕ) : ∃ circ,
    E.at ω ω' (E.shift ω Θ σ) m s pub.deal j = E.p.own E.u ω'.τ ω'.τ' ω'.υ ω'.π circ ∧
    MulSame (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)) (E.p.own E.u ω'.τ ω'.τ' ω'.υ ω'.π circ) (E.box ω)
      (boxOf E.p ω'.τ ω'.υ circ) s ((E.c ω).shapes .none s pub.deals) pub k := by
  obtain ⟨circ, hc⟩ : ∃ circ, E.at ω ω' (E.shift ω Θ σ) m s pub.deal j = E.p.own E.u ω'.τ ω'.τ' ω'.υ ω'.π circ := ⟨_, by rw [Env.at]⟩
  have h1 := at_weight (E := E) (m := m) (s := s) hυ (E.shift ω Θ σ) pub.deal j
  have h2 := h.at_list (ω' := ω') hw hk j
  have h3 := at_mu (E := E) (ω := ω) (ω' := ω') (m := m) (s := s) (E.shift ω Θ σ) pub.deal j
  rw [hc] at h1 h2 h3
  refine ⟨circ, hc, box_rounds _ _ _ _ _ _ _, ?_, ?_, funext (box_masks _ _ _ _ _ _ _), h1, h2,
    (own_nodes _ _ _ _ _ _ _).trans (c_nodes E ω).symm, h3.1, h3.2⟩
  · rw [hυ]; exact (box_mul _ _ _ _ _ _).1
  · rw [hυ]; exact (box_mul _ _ _ _ _ _).2
theorem at_masked (hw : E.Wants ω m s pub (.pre k)) (hk : Keeps E ω Θ s pub k) (hυ : ω'.υ = ω.υ) (j i hs ts) :
    (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).mulMasked s ((E.c ω).shapes .none s pub.deals) pub (.pre k) i hs ts =
      mulMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) i hs ts := by
  obtain ⟨circ, hc, hm⟩ := h.at_same hw hk hυ j
  rw [hc, own_mulMasked, hm.masked, shift_mulMasked]
theorem at_forms (hw : E.Wants ω m s pub (.pre k)) (hk : Keeps E ω Θ s pub k) (hυ : ω'.υ = ω.υ) (j i pf e) :
    (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).mulForms s ((E.c ω).shapes .none s pub.deals) pub (.pre k) i pf e =
      if pf.masked.length = 2 * (E.box ω).rounds s ((E.c ω).shapes .none s pub.deals) (.pre k) 2 + 2 then
        mulFormsP (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) i pf e
      else ⟨0, if e = 2 then 1 else 0⟩ := by
  obtain ⟨circ, hc, hm⟩ := h.at_same hw hk hυ j
  rw [hc, own_mulForms, hm.rounds, hm.forms]
end MulAt
end Gyre.Async.Coupling
