import Gyre.Async.Proof.Keys.MapMStepProof
import Gyre.Async.Proof.Keys.MapOneMove
open Common
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Hiding Classical Gyre.Async.Base.Gap Gyre.Async.Both Gyre.Async.Game
open Gyre.Async.Fallback (dealtOf pubM dealsM veiled_veiled)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω ω' : Ω I} {σ : State ℕ (V L)} {a : Foe L} {n : ℕ}
variable {s : Sd L} {k j : ℕ} {pub : Pub ℕ (V L)} {m : Rec L} {pf : Proof ℕ (V L)}

theorem at_shapes {ω' : Ω I} (Δ m s' D j s ds) : (E.at ω ω' Δ m s' D j).shapes .none s ds = (E.c ω).shapes .none s ds := rfl
theorem kept_calls : (Φ E a n ω).υ = ω.υ := rfl
theorem veil_reads (ys) : ReadAlike (E.c ω) (E.box ω) s ys pub k j pf.hashes (E.p.veil s j pf).hashes :=
  reads_veiled (veiled_veiled ..)

namespace MulAt
variable (h : MulAt E ω σ s k pub)
include h
theorem parts {salts} (e : pf = (E.c ω).proofOn .none s pub (.pre k) j ((E.c ω).truePt s j) salts) : pf.dg = none ∧
    pf.hashes = (s.positions.map fun l => (Ctx.vecFor (E.cols ω s pub k j).1 (E.cols ω s pub k j).2 l, salts.getD (l - 1) 0)) ∧
    pf.ts = tsOf s.f ((E.c ω).weight s pub.deals (.pre k) j pf.hashes) (E.cols ω s pub k j).1 (E.cols ω s pub k j).2 ∧
    mulMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf.hashes pf.ts (E.pt ω s pub j) = pf.masked := by
  rw [Ctx.proofOn, Ctx.colsOn, h.list_eq] at e
  subst e
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem veil_parts {salts} (e : pf = (E.c ω).proofOn .none s pub (.pre k) j ((E.c ω).truePt s j) salts) :
    let z := E.p.veil s j pf
    z.ts = tsOf s.f ((E.c ω).weight s pub.deals (.pre k) j z.hashes) (E.cols ω s pub k j).1 (E.cols ω s pub k j).2 ∧
    mulMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j z.hashes z.ts (E.pt ω s pub j) = z.masked := by
  obtain ⟨-, -, p3, p4⟩ := h.parts e
  have r := veil_reads (E := E) (ω := ω) (s := s) (pub := pub) (k := k) (j := j) (pf := pf) ((E.c ω).shapes .none s pub.deals)
  exact ⟨by rw [r.weight]; exact p3, by rw [r.masked]; exact p4⟩
theorem proof (hw : E.Wants ω m s pub (.pre k)) (hk : Keeps E ω Θ s pub k) (hυ : ω'.υ = ω.υ) (hf : proofM E σ s k j = some (E.p.veil s j pf))
    (hj : j ∈ s.members) (hh : (E.c ω).honest s j = true)
    (e : pf = (E.c ω).proofOn .none s pub (.pre k) j ((E.c ω).truePt s j) (s.positions.map fun l => ω.ς (s, .pre k, j, l))) :
    (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).proofOn .none s pub (.pre k) j (E.moved ω (E.shift ω Θ σ) s j)
      (s.positions.map fun l => E.p.open ω.ς (s, .pre k, j, l)) = (E.move ω (E.shift ω Θ σ)).proof s (.pre k) j pf := by
  obtain ⟨p1, p2, p3, -⟩ := h.parts e
  obtain ⟨-, q4⟩ := h.veil_parts e
  have hm := at_mu (E := E) (ω := ω) (ω' := ω') (m := m) (s := s) (E.shift ω Θ σ) pub.deal j
  have c1 : (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).colsOn .none s pub (.pre k) j (E.moved ω (E.shift ω Θ σ) s j) =
      (E.cols' ω Θ σ s pub k j).1 := by
    rw [Ctx.colsOn, h.list'_eq hw hk, h.at_wires, ListAt.moved, at_shapes, Ctx.mulCols, hm.2]
    rfl
  have c2 : (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).masksOn .none s pub (.pre k) j (E.moved ω (E.shift ω Θ σ) s j) =
      (E.cols' ω Θ σ s pub k j).2 := by
    rw [Ctx.masksOn, h.at_wires, ListAt.moved, at_shapes, Ctx.mulMasks, hm.1]
    rfl
  have hs := h.hashes_keep (Θ := Θ) hf hj hh
  rw [← p2] at hs
  have r : ReadAlike (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub k j (E.p.veil s j pf).hashes
      ((E.move ω (E.shift ω Θ σ)).hashes s (.pre k) j pf.hashes) :=
    reads_veiled ((veiled_hashes (E.move_names ω _) ..).trans (veiled_veiled ..).symm)
  have ht := h.ts_keep (Θ := Θ) hf hj hh
  rw [(veil_reads ((E.c ω).shapes .none s pub.deals)).weight, ← p3, ← (veil_reads ((E.c ω).shapes .none s pub.deals)).weight,
    ← r.weight, tsOf] at ht
  rw [Ctx.proofOn, c1, c2, h.at_wires, ListAt.moved, at_shapes, Ctx.mkProof]
  simp only [hs, at_weight hυ, ht, h.at_masked hw hk hυ, r.masked]
  rw [Move₂.proof, ← p1]
  exact congrArg _ (h.keep hf hj hh q4).1
theorem ends (hw : E.Wants ω m s pub (.pre k)) (hk : Keeps E ω Θ s pub k) (hυ : ω'.υ = ω.υ) {i : ℕ} (hl : Lin E ω Θ σ s k pub i (E.p.veil s i pf)) (j : ℕ) :
    (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).endsOn .none s pub (.pre k) 2 i ((E.move ω (E.shift ω Θ σ)).proof s (.pre k) i pf)
      (E.moved ω (E.shift ω Θ σ) s j) = (E.c ω).endsOn .none s pub (.pre k) 2 i pf ((E.c ω).truePt s j) := by
  have r : ReadAlike (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub k i (E.p.veil s i pf).hashes
      ((E.move ω (E.shift ω Θ σ)).hashes s (.pre k) i pf.hashes) :=
    reads_veiled ((veiled_hashes (E.move_names ω _) ..).trans (veiled_veiled ..).symm)
  have f1 : mulFormsP (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) i
      ((E.move ω (E.shift ω Θ σ)).proof s (.pre k) i pf) = mulFormsP (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)) (E.box ω) s
        ((E.c ω).shapes .none s pub.deals) pub (.pre k) i (E.p.veil s i pf) :=
    ReadAlike.forms (pf := E.p.veil s i pf) ⟨r.weight, r.theta, r.calls⟩
  have f2 : mulFormsP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) i (E.p.veil s i pf) =
      mulFormsP (E.c ω) (E.box ω) s ((E.c ω).shapes .none s pub.deals) pub (.pre k) i pf := (veil_reads _).forms
  have e0 : ((E.move ω (E.shift ω Θ σ)).proof s (.pre k) i pf).masked = pf.masked := rfl
  rw [Ctx.endsOn, Ctx.endsOn, if_neg (by decide), if_neg (by decide), h.at_wires, at_shapes, Ctx.endVals, Ctx.endVals]
  refine List.map_congr_left fun e he => ?_
  rw [h.at_forms hw hk hυ, c_mulForms, e0]
  split_ifs
  · rw [ListAt.moved, f1, ← f2]
    exact mul_ends_of_lin _ _ _ _ _ _ _ _ _ _ _ (hl e (List.mem_range.1 he)) _
  · rfl
  · rfl
end MulAt

theorem linked_proof (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s k pub m j pf,
    (realAt E ω a n).st.Had (.used s (.pre k) 2 pub) → E.Wants ω m s pub (.pre k) → (realAt E ω a n).st.Had (.proved s (.pre k) 2 j pf) →
    (E.at ω (Φ E a n ω) (E.chg a n ω) m s pub.deal j).proofOn .none s pub (.pre k) j (E.moved ω (E.chg a n ω) s j)
      (s.positions.map fun l => E.p.open ω.ς (s, .pre k, j, l)) = (E.move ω (E.chg a n ω)).proof s (.pre k) j pf := by
  intro s k pub m j pf hu hw hpf
  have hi := inside (ω := ω) (a := a) hE n
  obtain ⟨hh, hj, e⟩ := proved_mul hE hi hF.luck hu hpf
  exact (mulAt hE hi hF.luck hu).proof hw (keeps hE hi hF.luck hu) kept_calls (proofM_eq hE hi hF.luck (.inl hpf)) hj hh e
theorem linked_king (hE : E.Fit) (hF : Fine E ω a n) : ∀ s k pub l js, (realAt E ω a n).st.Had (.used s (.pre k) 2 pub) →
    positionSet s.n js → js.length = 2 * s.f + 1 →
    ∀ g < Whole.ncols s.f ((E.c ω).stepVals .none s pub (.pre k) 0).length,
      nodes.interp js (fun j => if E.p.pair s j l then (E.chg a n ω).vec s (.pre k) j l g else 0) 0 = 0 := by
  intro s k pub l js hu hjs hlen g hg
  have h := mulAt hE (inside (ω := ω) (a := a) hE n) hF.luck hu
  refine h.king l hjs hlen (hg.trans_eq (congrArg _ ?_))
  show ((E.c ω).preVals s ((E.c ω).shapeOn .none s pub) pub.vals k _).length = _
  rw [Ctx.preVals, if_pos (h.mul _), List.length_map, Env.len]
theorem ends_two (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s k pub m h pf,
    (realAt E ω a n).st.Had (.used s (.pre k) 2 pub) → E.Wants ω m s pub (.pre k) →
    (realAt E ω a n).st.Had (.proofHeld s (.pre k) 2 h pf) → ∀ j,
    (E.at ω (Φ E a n ω) (E.chg a n ω) m s pub.deal j).endsOn .none s pub (.pre k) 2 h ((E.move ω (E.chg a n ω)).proof s (.pre k) h pf)
      (E.moved ω (E.chg a n ω) s j) = (E.c ω).endsOn .none s pub (.pre k) 2 h pf ((E.c ω).truePt s j) := by
  intro s k pub m i pf hu hw hh j
  have hi := inside (ω := ω) (a := a) hE n
  have h := mulAt hE hi hF.luck hu
  have hf := proofM_eq hE hi hF.luck (.inr hh)
  obtain ⟨hj, hon⟩ := held_mul hE hi hF.luck hh
  refine h.ends hw (keeps hE hi hF.luck hu) kept_calls ?_ j
  by_cases hc : (E.c ω).honest s i = true
  · obtain ⟨-, -, e⟩ := proved_mul hE hi hF.luck hu (hon hc)
    exact h.lin_honest hf hj hc (h.veil_parts e).1 (h.veil_parts e).2
  · exact h.lin_corrupt hf hj hc
theorem honest_ends_two (hE : E.Fit) (hF : Fine E ω a n) (hu : pubM (realAt E ω a n).st s k = some pub)
    (hf : proofM E (realAt E ω a n).st s k j = some pf) (hj : (E.c ω).honest s j = true) : ∀ e < 2,
    ((E.c ω).mulForms s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf e).ev
        ((E.c ω).wires .none s pub (E.moved ω (E.chg a n ω) s j)) =
      ((E.c ω).mulForms s ((E.c ω).shapes .none s pub.deals) pub (.pre k) j pf e).ev
        ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) := by
  have hi := inside (ω := ω) (a := a) hE n
  have hu := pubM_had hu
  have h := mulAt hE hi hF.luck hu
  obtain ⟨pf', hp, rfl⟩ := proofM_had hf
  obtain ⟨-, hm, e⟩ := proved_mul hE hi hF.luck hu (hp.elim id fun k => (held_mul hE hi hF.luck k).2 hj)
  intro i h2
  rw [c_mulForms]
  split_ifs
  · rw [ListAt.moved]
    exact (h.keep hf hm hj (h.veil_parts e).2).2 i h2
  · rfl
  · rfl
end Gyre.Async.Coupling
