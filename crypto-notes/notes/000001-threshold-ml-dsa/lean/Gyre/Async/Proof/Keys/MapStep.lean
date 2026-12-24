import Gyre.Async.Proof.Keys.MapOneMove
import Gyre.Async.Proof.Keys.MapStepPad
import Gyre.Async.Proof.Keys.MapStepProof
import Gyre.Async.Proof.Signing.MapStep
open Common
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Hiding Gyre.Async.Game Classical Gyre.Async.Base.Gap
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω : Ω I} {a : Foe L} {n : ℕ}

theorem at_shape {ω' : Ω I} (Δ m D j s s' pub) : (E.at ω ω' Δ m s D j).shapeOn .none s' pub = (E.c ω).shapeOn .none s' pub := rfl
theorem rest_off (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) (x : Place (V L))
    (hx : ∀ s b i l κ u, x ≠ .stream s b i l κ u) : (Φ E a n ω).τ x = ω.τ x :=
  linked_rest hE hp hS hF x fun _ _ _ _ _ _ => hx _ _ _ _ _ _
theorem wires_moved (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) {s D}
    (hD : (realAt E ω a n).st.Had (.held (.deal s 1 D))) (j : ℕ) :
    onFirst ((E.c ω).wires .none s (pub0 D) (E.moved ω (E.chg a n ω) s j)) =
      E.real ω s D j + (E.p.lag s j : Fq) • E.eff ω s D (E.chg a n ω) := by
  rw [wires_move]
  exact ((onFirstL (K := Fq)).map_add ..).trans (congrArg _ ((onFirstL (K := Fq)).map_smul ..))
theorem linked_parts (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s k pub m, (realAt E ω a n).st.Had (.used s (.pre k) 1 pub) → (E.c ω).modeOn .none s pub (.pre k) = .mul →
    E.Wants ω m s pub (.pre k) → ∀ king, ∀ j ∈ groupOf s.f (Ctx.dealersOn .none s pub) king, (E.c ω).honest s j →
    let c := E.c ω; let c' := E.at ω (Φ E a n ω) (E.chg a n ω) m s pub.deal j; let key := c.trueKey .none s pub.deal
    c'.partVals .none s (.pre k) (Ctx.dealersOn .none s pub) king j (c'.stepVals .none s pub (.pre k) (E.moved ω (E.chg a n ω) s j)) key =
      c.partVals .none s (.pre k) (Ctx.dealersOn .none s pub) king j (c.stepVals .none s pub (.pre k) (c.truePt s j)) key := by
  intro s k pub m hu hm hw king j hj _
  have h := stepAt hE (inside hE n) hF.luck hu hm
  have hk : Keeps E ω (E.oneAt a n ω) s pub k := keeps hE (inside hE n) hF.luck hu
  dsimp only
  rw [h.list'_eq hw hk j, h.list_eq j]
  obtain ⟨circ, hc⟩ : ∃ circ, E.at ω (Φ E a n ω) (E.chg a n ω) m s pub.deal j =
    E.p.own E.u (Φ E a n ω).τ (Φ E a n ω).τ' (Φ E a n ω).υ (Φ E a n ω).π circ := ⟨_, by rw [Env.at]⟩
  have key := h.pads (fun st => padsOf (E.c ω) s st ((E.c ω).trueKey .none s pub.deal))
    (fun st => padsOf (E.c ω) s st ((E.c ω).trueKey .none s pub.deal) + E.pads ω (E.oneAt a n ω) s pub k) rfl king
    ((E.c ω).trueKey .none s pub.deal) j hj
  rw [partVals_eq _ s _ _ king j (E.list' ω (E.oneAt a n ω) s pub k), partVals_eq _ s _ _ king j (E.list ω s pub k)] at key
  rw [hc, partVals_eq _ s _ _ king j (E.list' ω (E.oneAt a n ω) s pub k), partVals_eq _ s _ _ king j (E.list ω s pub k), own_nodes]
  refine Eq.trans (List.map_congr_left fun v hv => part_congr hj fun i hi l hl hil => ?_) key
  have hpos : 0 < (Ctx.dealersOn .none s pub).length := by
    have := h.held.counts.trans_eq (List.length_map (fun d : ℕ × Header ℕ (V L) => d.1)).symm
    exact Nat.lt_of_lt_of_le (Nat.succ_pos _) this
  refine pad_moved hE hp hS hF hu hm circ (group_mem hpos hi) (group_mem hpos hl) hil ?_
  have h1 := List.mem_range.1 (List.mem_of_mem_filter hv)
  rw [h.lists.len'] at h1
  exact h1.trans_le (((inside hE n).sizes hE hF.luck h.held.joined).2.2.2.2.2.1 ..)
theorem linked_check (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s k pub m dg, (realAt E ω a n).st.Had (.used s (.pre k) 1 pub) → (E.c ω).modeOn .none s pub (.pre k) = .mul →
    E.Wants ω m s pub (.pre k) → (realAt E ω a n).st.Had (.digestHeld dg) → dg.sid = s → dg.st = .pre k → ∀ j ∈ s.members, (E.c ω).honest s j →
    (∃ pf, (realAt E ω a n).st.Had (.proved s (.pre k) 1 j pf)) →
    (E.at ω (Φ E a n ω) (E.chg a n ω) m s pub.deal j).checkOn .none s pub (.pre k) j dg (E.moved ω (E.chg a n ω) s j) =
      (E.c ω).checkOn .none s pub (.pre k) j dg ((E.c ω).truePt s j) := by
  intro s k pub m dg hu hm hw hd hs ht j hj hh ⟨pf, hpf⟩
  have hi := inside (ω := ω) (a := a) hE n
  have h := stepAt hE hi hF.luck hu hm
  have hτ := rest_off hE hp hS hF
  have hk : Keeps E ω (E.oneAt a n ω) s pub k := keeps hE hi hF.luck hu
  obtain ⟨-, -, hf, dg', hd', -, e⟩ := proved_true hE hi hF.luck hu hpf
  have hd := digOf_eq hE hi hd hs ht
  obtain rfl : dg = dg' := Option.some.inj (hd.symm.trans hd')
  have hu' : (E.at ω (Φ E a n ω) (E.chg a n ω) m s pub.deal j).chkOn .none s pub (.pre k) j dg
      (E.moved ω (E.chg a n ω) s j) = (E.c ω).chkOn .none s pub (.pre k) j dg ((E.c ω).truePt s j) := by
    rw [← h.point hd j, Ctx.chkOn, h.list'_eq hw hk, h.at_wires, at_shape, Ctx.chkPoint, Ctx.chkPoint, at_digestW hτ, at_nu]
  rw [Ctx.checkOn, hu', h.at_wires, at_shape, Ctx.checkOn, Ctx.mkCheck, Ctx.mkCheck]
  split_ifs with hpr
  · rw [Ctx.checkOn, Ctx.mkCheck, if_pos hpr, c_chkMasked] at e
    rw [h.at_masked hτ hw hk, (h.keep hd hf hj hh hpr e).1, c_chkMasked, e]
  · rfl
theorem ends_one (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) : ∀ s k pub m h pf, (realAt E ω a n).st.Had (.used s (.pre k) 1 pub) → (E.c ω).modeOn .none s pub (.pre k) = .mul →
    E.Wants ω m s pub (.pre k) → (realAt E ω a n).st.Had (.proofHeld s (.pre k) 1 h pf) → ∀ j ∈ s.members, (E.c ω).honest s j →
    (E.at ω (Φ E a n ω) (E.chg a n ω) m s pub.deal j).endsOn .none s pub (.pre k) 1 h pf (E.moved ω (E.chg a n ω) s j) =
      (E.c ω).endsOn .none s pub (.pre k) 1 h pf ((E.c ω).truePt s j) := by
  intro s k pub m i pf hu hm hw hh j _ _
  have hi := inside (ω := ω) (a := a) hE n
  have h := stepAt hE hi hF.luck hu hm
  obtain ⟨hmem, hpr, hf, ⟨dg, hd, -, e⟩, hon⟩ := held_proof hE hi hF.luck hu hh
  have hl := fun e he => if hc : (E.c ω).honest s i = true then (by
      obtain ⟨-, -, -, dg', hd', -, e'⟩ := proved_true hE hi hF.luck hu (hon hc)
      exact h.lin_honest (Θ := E.oneAt a n ω) hd' hf hmem hc hpr e' e he) else h.lin_corrupt hd hf hmem hc hpr ‹_› e he
  rw [Ctx.endsOn, Ctx.endsOn, if_pos rfl, if_pos rfl, h.at_wires, at_shape, Ctx.chkEnds, Ctx.chkEnds]
  refine List.map_congr_left fun e he => ?_
  rw [h.at_forms (rest_off hE hp hS hF) hw (keeps hE hi hF.luck hu), c_chkForms]
  split_ifs
  · rw [ListAt.moved]
    exact ends_of_lin _ _ _ _ _ _ _ _ _ _ _ (hl e (List.mem_range.1 he)) _
  · rfl
  · rfl
theorem honest_ends (hE : E.Fit) (hp : Plain a) (hS : Enough E I a) (hF : Fine E ω a n) {s D k j pub dg pf}
    (hu : pubOf (realAt E ω a n).st s k = some pub) (hd : digOf (realAt E ω a n).st s k = some dg)
    (hf : proofOf (realAt E ω a n).st s k j = some pf) (hD : heldOf (realAt E ω a n).st s = some D)
    (hl : E.p.counts.Live1 s (E.p.counts.tau s ((E.c ω).shape .none s 1 D)) ((E.c ω).shape .none s 1 D).proved (.mask k j 0))
    (hj : (E.c ω).honest s j = true) : ∀ e < 2,
    ((E.c ω).chkForms s ((E.c ω).shapeOn .none s pub) pub (.pre k) j pf e).ev
        ((E.c ω).wires .none s pub (E.moved ω (E.chg a n ω) s j)) =
      ((E.c ω).chkForms s ((E.c ω).shapeOn .none s pub) pub (.pre k) j pf e).ev
        ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) := by
  have hi := inside (ω := ω) (a := a) hE n
  have hu := pubOf_had hu
  have hm : (E.c ω).modeOn .none s pub (.pre k) = .mul := mode_mul hl.2.1
  have h := stepAt hE hi hF.luck hu hm
  obtain rfl : pub.deal = D := Option.some.inj (h.held.held.symm.trans hD)
  have hpr : ((E.c ω).shapeOn .none s pub).proved = true := h.shape ▸ hl.2.2.1
  have hpf : (realAt E ω a n).st.Had (.proved s (.pre k) 1 j pf) := by
    unfold proofOf at hf
    split at hf
    · next hx =>
      obtain rfl := Option.some.inj hf
      exact hx.choose_spec.elim id fun k => (held_proof hE hi hF.luck hu k).2.2.2.2 hj
    · cases hf
  obtain ⟨-, hmem, -, dg', hd', -, e⟩ := proved_true hE hi hF.luck hu hpf
  rw [Ctx.checkOn, Ctx.mkCheck, if_pos hpr, c_chkMasked] at e
  intro i h2
  rw [c_chkForms]
  split_ifs
  · exact (h.keep hd' hf hmem hj hpr e).2 i h2
  · rfl
  · rfl
end Gyre.Async.Coupling
