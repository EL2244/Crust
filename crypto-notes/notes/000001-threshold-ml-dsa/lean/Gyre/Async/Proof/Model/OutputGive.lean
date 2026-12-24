import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Proof.Model.OpeningAlg
import Gyre.Async.Proof.Model.OutputFacts
import Gyre.Async.Proof.Model.OutputInv
import Gyre.Async.Proof.Model.OutputOpen

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable {c : Ctx K A P} {F : Faults} {σ : State P A} {s : Sid P A}

theorem counted_prev {sts : Stmts P A} {d : ℕ × Header P A} (h : d ∈ Ctx.counted Faults.none s 1 sts) :
    d.2.prev = [] := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 h
  obtain ⟨H, hH, rfl⟩ := Option.map_eq_some_iff.1 hi
  have := List.find?_some hH
  simp only [Bool.and_eq_true] at this
  have hb : H.prev.length + 1 = 1 := of_decide_eq_true this.1
  exact List.length_eq_zero_iff.1 (by simpa using hb)

theorem positionSet_of_members {js : List ℕ} (h : memberSet s js = true) : positionSet s.n js = true := by
  simp only [memberSet, positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun j hj => ?_⟩
  have := List.mem_range'_1.1 (List.mem_of_mem_filter (h.2 j hj))
  omega

theorem presc_give_kind {pub : Pub P A} (h : c.Prescribed F σ s .give pub) : s.hd.kind ≠ .sign := by
  have h1 := h.2.2.2.2.1
  simp only [Ctx.hasStep, Step.attemptNo, ne_eq, not_true_eq_false, reduceCtorEq, or_self, false_and, decide_false,
    Bool.and_false, Bool.or_false, decide_eq_true_eq, true_and] at h1
  refine h1.elim (fun k => ?_) id
  obtain ⟨k, hk⟩ := steps_none k rfl
  cases hk

theorem give_true (hI : Inv c σ) (hU : c.UsedPrescribed Faults.none σ) (hF : c.OneFamily Faults.none σ)
    {y : Ev P (P × Msg P A)} (hy : y ∈ σ.net) {j : ℕ} {v : Share A} (hm : y.x.2 = .give s j v) :
    σ.Joined s ∧ s.party' j = some y.x.1 ∧ ∃ i pub, s.party i = some y.p ∧ c.Prescribed Faults.none σ s .give pub ∧
      v = c.giveVals Faults.none s pub j (c.truePt s i) := by
  obtain ⟨x, hx, hp, hok⟩ := hI.net y hy
  obtain ⟨pid, p, q, m⟩ := y
  cases hm
  obtain ⟨hq, i, sh, pub, pt, hj, hu, hv, hpts⟩ := hok
  have hxm := List.mem_of_getElem? hx
  have hP : c.Prescribed Faults.none σ s .give pub := by
    rcases hU s .give 1 pub ⟨x, hxm, hu⟩ with k | k
    · exact k.2
    · cases k.1
  refine ⟨⟨i, sh, x, hxm, hj⟩, hq, i, pub, hp ▸ (hI.facts pid x hx _ hj).1, hP, ?_⟩
  rw [hv]
  unfold Ctx.giveVals Ctx.wires
  rw [Values.wire_congr (pt' := c.truePt s i)]
  rw [presc_deals hP] at hpts ⊢
  intro b d hd w hw
  cases b with
  | succ b => simp [Ctx.countedAll] at hd
  | zero =>
    have hd' : d ∈ Ctx.counted Faults.none s 1 pub.deal := hd
    obtain ⟨xs, k1, k2⟩ := hpts _ (by simp [Ctx.countedAll]) d hd'
    rw [k2, (hF s 1 _ (held_log hI (presc_held hP)).1 d hd').2 x hxm i sh xs hj k1, counted_prev hd']
    have hl : (c.layout s []).idxOf w < (c.layout s []).length := List.idxOf_lt_length_of_mem hw
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_idxOf]

theorem polyList_trueGive (pub : Pub P A) (j : ℕ) :
    Opening.PolyList K s.f (fun h => flat (c.giveVals F s pub j (c.truePt s h))) :=
  polyList_newShare c s _ _ (isPoly_shareWires c s _ F (Opening.isPoly_pi fun w => Values.wire_isPoly c s _ _
    (fun i H v => (interp_isPoly c.I _ _).mono (by simp only [List.length_take]; omega)) w)) j

end Output

namespace Ctx

open Gyre.Async.Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem noLuck_givesTrue (c : Ctx K A P) (hU : c.AlwaysNoLuck (c.UsedPrescribed Faults.none))
    (hF : c.AlwaysNoLuck (c.OneFamily Faults.none)) : c.AlwaysNoLuck (c.GivesTrue Faults.none) :=
  fun hG σ hR hL _ hy _ _ _ hm => (give_true (inv_reach c hR) (hU hG σ hR hL) (hF hG σ hR hL) hy hm).2

theorem noLuck_sharesDecoded (c : Ctx K A P) (hJ : c.Always c.JoinedOk) (hD : c.Always State.OneDecision)
    (hU : c.AlwaysNoLuck (c.UsedPrescribed Faults.none)) (hF : c.AlwaysNoLuck (c.OneFamily Faults.none)) :
    c.AlwaysNoLuck (c.SharesDecoded Faults.none) := by
  intro hG σ hR hL x hx s v hv
  have hI := inv_reach c hR
  obtain ⟨pid, hpid⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨js, vec, hjs, hl, hon, rfl, hvec⟩ := hI.facts pid x hpid _ hv
  have hset := positionSet_of_members hjs
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 ∈ js := List.exists_mem_of_length_pos (by omega)
  obtain ⟨q0, g0, -, hg0, -⟩ := hvec h0 hh0
  have hr : c.committeeOk s.committee = true := (hI.facts pid x hpid _ hg0).1
  have key : ∀ h ∈ js, c.honest s h = true → σ.Joined s ∧ ∃ j pub, s.party' j = some x.party ∧
      c.Prescribed Faults.none σ s .give pub ∧ vec h = flat (c.giveVals Faults.none s pub j (c.truePt s h)) := by
    intro h hh hc
    obtain ⟨q, g, hq, hg, e⟩ := hvec h hh
    obtain ⟨-, j, hj, k | ⟨y, hy, rfl, hm⟩⟩ := hI.facts pid x hpid _ hg
    · simp [Ctx.honest, hq, k] at hc
    · obtain ⟨k0, -, i, pub, hi, hP, rfl⟩ := give_true hI (hU hG σ hR hL) (hF hG σ hR hL) hy hm
      cases party_inj (committeeOk_spec c hr).1 hi hq
      exact ⟨k0, j, pub, hj, hP, e⟩
  obtain ⟨h1, hh1, p, hp, hc⟩ := exists_honest c hr hset (show s.f < js.length by omega)
  obtain ⟨hjo, j, pub, hj, hP, -⟩ := key h1 hh1 (by simp [Ctx.honest, Sid.party, hp, hc])
  have hnd := (committeeOk_spec c ((hJ hG σ hR s hjo).2.1 (presc_give_kind hP))).1
  refine ⟨j, pub, hj, hP, ?_⟩
  rw [Opening.atZero_honest c hr (polyList_trueGive pub j) hset hl (fun h hh hc => ?_) hon]
  · exact pairsAt_newShare c s _ _ _ j
  · obtain ⟨-, j', pub', hj', hP', e⟩ := key h hh hc
    cases party_inj hnd hj' hj
    rw [e, giveVals_same hG (hD hG σ hR) hP' hP]

end Ctx

end Gyre.Async
