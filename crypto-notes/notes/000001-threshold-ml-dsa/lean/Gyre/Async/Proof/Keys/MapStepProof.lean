import Gyre.Async.Proof.Keys.MapStepK
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Hiding Gyre.Async.Game Classical Gyre.Async.Base.Gap
open Gyre.Async.Fallback (dealtOf pubM dealsM)
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} {E : Env L} {ω ω' : Ω I} {σ : State ℕ (V L)}
variable {s : Sd L} {k j : ℕ} {pub : Pub ℕ (V L)} {m : Rec L} {dg : Digest ℕ (V L)} {pf : Proof ℕ (V L)}

theorem box_fits (E : Env L) (ω : Ω I) : (E.box ω).Fits (E.c ω) :=
  Plan.boxP_fits (c_fits E ω) (dealClaims_le _) masks_fit
theorem box_unit (s η pub st j dg ts v) : IsUnit (1 - ((E.box ω).chkCalls s η pub st j dg ts).zeta v) :=
  (chain_in (fun last v => ω.τ (.check s st j last ⟨dg, [], ts, v⟩)) v).2.2.2
section Fields
variable (p : Game.Setup L) (w : Public) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L)
  (circ : Circ Fq (V L) ℕ)
theorem own_chkMasked (s η pub st j dg u) : (p.own w τ τ' υ π circ).chkMasked s η pub st j dg u =
    chkMaskedP (p.own w τ τ' υ π circ) (boxOf p τ υ circ) s η pub st j dg u := rfl
theorem own_chkForms (s η pub st j pf e) : (p.own w τ τ' υ π circ).chkForms s η pub st j pf e =
    if pf.masked.length = 2 * (boxOf p τ υ circ).rounds s [η] st 1 + 2 then
      chkFormsP (p.own w τ τ' υ π circ) (boxOf p τ υ circ) s η pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩ := rfl
theorem own_nodes : (p.own w τ τ' υ π circ).I = nodes := rfl
theorem box_rounds (s ys st run) : (boxOf E.p τ υ circ).rounds s ys st run = (E.box ω).rounds s ys st run := rfl
theorem box_masks (s ys st run j) : (boxOf E.p τ υ circ).mask s ys st run j = (E.box ω).mask s ys st run j := rfl
theorem at_nu (Δ D j) : (E.at ω ω' Δ m s D j).circ.nu = (E.c ω).circ.nu := rfl
end Fields
theorem pack_inj {η u u'} (h : Packed E s η u) (h' : Packed E s η u')
    (e : E.p.counts.places1 s η u = E.p.counts.places1 s η u') : u = u' := by
  have hq : Plan.placeIn 1 η.eta (E.p.counts.start1 s (E.p.counts.tau s η) η.proved u + 0) ∈ E.p.counts.places1 s η u :=
    List.mem_map.2 ⟨0, List.mem_range.2 (h.count ▸ (E.p.X (degree s.committee)).dim_pos), rfl⟩
  exact Plan.places1_apart h.1 h'.1 hq (e ▸ hq)
theorem moves_pack {D} (h : HeldAt E ω σ s D) {u} (hu : Packed E s ((E.c ω).shape .none s 1 D) u) :
    E.moves ω Θ σ s (pub0 D) (.pk (2 + E.p.counts.e s) (E.p.counts.places1 s ((E.c ω).shape .none s 1 D) u)) =
      E.target ω Θ σ s D (.pk (2 + E.p.counts.e s) (E.p.counts.places1 s ((E.c ω).shape .none s 1 D) u)) := by
  refine Eq.trans (if_pos fun q hq => ?_).symm (eff_pack h hu)
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
  rfl

namespace ListAt
variable (h : ListAt E ω σ s k pub)
include h
theorem live_step : k < E.p.counts.nsteps s ∧ E.p.counts.isMul s k = true :=
  ⟨h.lt, h.isMul⟩
theorem nu_packed {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ s.f) : Packed E s ((E.c ω).shape .none s 1 pub.deal) (.nu k i) :=
  ⟨⟨h.live_step.1, h.live_step.2, h1, h2⟩, .inl ⟨k, i, rfl⟩⟩
theorem lag_unit (hj : j ∈ s.members) (hh : (E.c ω).honest s j = true) : ∃ a : Fq, a * E.p.lag s j = 1 := by
  have hs := (positions_positions s).le j (List.mem_of_mem_filter hj)
  obtain ⟨u, hu⟩ := lag_inv nodes (zeros_positions h.held.committee).1 (j := j) (fun hz => by
    rcases List.mem_append.1 hz with hz | hz
    · have := (List.mem_filter.1 hz).2
      unfold Ctx.honest at hh
      rcases hq : s.party j with _ | q <;> simp_all [c_cor]
    · have := (List.mem_range'_1.1 hz).1; omega) (by have := h.positions_le.1; show _ ≤ 256; omega)
  exact ⟨u, (mul_comm ..).trans hu⟩
theorem at_list (hw : E.Wants ω m s pub (.pre k)) (hk : Keeps E ω Θ s pub k) (j : ℕ) :
    listOf (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j) s ((E.c ω).shapeOn .none s pub) pub.vals (.pre k) =
    listOf (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)) s ((E.c ω).shapeOn .none s pub) pub.vals (.pre k) := by
  simp only [listOf, h.prods hw hk j]
end ListAt

section At
variable (hτ : ∀ x, (∀ s b i l κ u, x ≠ .stream s b i l κ u) → ω'.τ x = ω.τ x)
include hτ
theorem at_digestW (Δ D) (j : ℕ) : (E.at ω ω' Δ m s D j).digestW = (E.c ω).digestW := by
  funext dg
  show bitProd 28 (fun b => diag (nth (ω'.τ (.kings dg)) b)) = _
  rw [hτ (.kings dg) fun _ _ _ _ _ _ h => by cases h]
  rfl
theorem at_calls (υ circ η st i dg ts) :
    (boxOf E.p ω'.τ υ circ).chkCalls s η pub st i dg ts = (E.box ω).chkCalls s η pub st i dg ts :=
  congrArg chain (funext₂ fun last v => hτ (.check s st i last ⟨dg, [], ts, v⟩) fun _ _ _ _ _ _ h => by cases h)
end At

namespace StepAt
variable (h : StepAt E ω σ s k pub)
include h
theorem moves_eq : E.moves ω Θ σ s pub = E.moves ω Θ σ s (pub0 pub.deal) := h.wires _
theorem moves_nu {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ s.f) : E.moves ω Θ σ s pub
    ((E.c ω).circ.nu s ((E.c ω).shapeOn .none s pub) (.pre k) i) =
      E.second ω Θ σ s pub.deal ((E.c ω).circ.nu s ((E.c ω).shapeOn .none s pub) (.pre k) i) := by
  rw [h.moves_eq, h.shape, c_nu, moves_pack h.held (h.nu_packed h1 h2)]
  unfold Env.target
  refine dif_neg fun ⟨k', j, n, hl, e⟩ => ?_
  cases pack_inj (h.nu_packed h1 h2) ⟨hl, .inr ⟨k', j, n, rfl⟩⟩ (Wire.pk.inj e).2
theorem second_nu (hd : digOf σ s k = some dg) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ s.f) : E.second ω Θ σ s pub.deal
    ((E.c ω).circ.nu s ((E.c ω).shapeOn .none s pub) (.pre k) i) = E.nus ω Θ s pub k dg i := by
  rw [h.shape]
  have hx : ∃ k' i', E.p.counts.Live1 s (E.p.counts.tau s ((E.c ω).shape .none s 1 pub.deal))
      ((E.c ω).shape .none s 1 pub.deal).proved (.nu k' i') ∧ (E.c ω).circ.nu s ((E.c ω).shape .none s 1 pub.deal) (.pre k) i =
        (E.c ω).circ.nu s ((E.c ω).shape .none s 1 pub.deal) (.pre k') i' := ⟨k, i, (h.nu_packed h1 h2).1, rfl⟩
  obtain ⟨e1, e2⟩ := hx.choose_spec.choose_spec
  obtain ⟨f1, f2⟩ := Plan.Use1.nu.inj (pack_inj (h.nu_packed h1 h2) ⟨e1, .inl ⟨_, _, rfl⟩⟩ (Wire.pk.inj e2).2)
  unfold Env.second
  refine (dif_pos hx).trans ?_
  rw [← f2, ← f1, h.pub, hd]
theorem moves_mask (hd : digOf σ s k = some dg) (hf : proofOf σ s k j = some pf) (hj : j ∈ s.members)
    (hp : ((E.c ω).shapeOn .none s pub).proved = true) {n : ℕ}
    (hn : n < 2 * (E.box ω).rounds s [(E.c ω).shapeOn .none s pub] (.pre k) 1 + 4) :
    E.moves ω Θ σ s pub ((E.box ω).mask s [(E.c ω).shapeOn .none s pub] (.pre k) 1 j n) = E.kmask ω Θ σ s pub k dg j pf n := by
  rw [h.moves_eq]
  rw [h.shape] at hp hn ⊢
  have hu : Packed E s ((E.c ω).shape .none s 1 pub.deal) (.mask k j n) :=
    ⟨⟨h.live_step.1, h.live_step.2, hp, hj, hn⟩, .inr ⟨k, j, n, rfl⟩⟩
  have hx : ∃ k' j' n', E.p.counts.Live1 s (E.p.counts.tau s ((E.c ω).shape .none s 1 pub.deal))
      ((E.c ω).shape .none s 1 pub.deal).proved (.mask k' j' n') ∧ Plan.mask1 E.p.counts s ((E.c ω).shape .none s 1 pub.deal) k j n =
        Plan.mask1 E.p.counts s ((E.c ω).shape .none s 1 pub.deal) k' j' n' := ⟨k, j, n, hu.1, rfl⟩
  obtain ⟨e1, e2⟩ := hx.choose_spec.choose_spec.choose_spec
  obtain ⟨f1, f2, f3⟩ := Plan.Use1.mask.inj (pack_inj hu ⟨e1, .inr ⟨_, _, _, rfl⟩⟩ (Wire.pk.inj e2).2)
  refine (moves_pack h.held hu).trans ?_
  show E.target ω Θ σ s pub.deal (Plan.mask1 E.p.counts s ((E.c ω).shape .none s 1 pub.deal) k j n) = _
  unfold Env.target
  refine (dif_pos hx).trans ?_
  rw [← f3, ← f2, ← f1, h.pub, hd, hf]
theorem point (hd : digOf σ s k = some dg) (j : ℕ) : (E.c ω).chkPoint s ((E.c ω).shapeOn .none s pub) (.pre k) j dg
    (E.list' ω Θ s pub k j) ((E.c ω).wires .none s pub (E.moved ω (E.shift ω Θ σ) s j)) =
      (E.c ω).chkOn .none s pub (.pre k) j dg ((E.c ω).truePt s j) := by
  rw [Ctx.chkOn, h.list_eq]
  refine h.nus dg (digOf_sid σ hd) j _ _ fun i h1 h2 => ?_
  rw [ListAt.moved, Pi.add_apply, Pi.smul_apply, h.moves_nu h1 h2, h.second_nu hd h1 h2]
theorem keep (hd : digOf σ s k = some dg) (hf : proofOf σ s k j = some pf) (hj : j ∈ s.members)
    (hh : (E.c ω).honest s j = true) (hp : ((E.c ω).shapeOn .none s pub).proved = true) {u : V L}
    (e : pf = ⟨some dg, [], [u], chkMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j dg u
      ((E.c ω).wires .none s pub ((E.c ω).truePt s j))⟩) :
    chkMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j dg u
        ((E.c ω).wires .none s pub (E.moved ω (E.shift ω Θ σ) s j)) = pf.masked ∧
      ∀ e < 2, (chkFormsP (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j pf e).ev
          ((E.c ω).wires .none s pub (E.moved ω (E.shift ω Θ σ) s j)) =
        (chkFormsP (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j pf e).ev
          ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) := by
  obtain ⟨a, ha⟩ := h.lag_unit hj hh
  have e1 : pf.dg = some dg := by rw [e]
  have e2 : pf.ts = [u] := by rw [e]
  have e3 : chkMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j dg u
      ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) = pf.masked := by rw [e]
  have e4 : pf.masked.length = 2 * (E.box ω).rounds s [(E.c ω).shapeOn .none s pub] (.pre k) 1 + 2 := by
    rw [← e3]; exact chainMasked_length ..
  have key := chain_keep (half (E.c ω)) _ _ ((E.box ω).chkCalls s ((E.c ω).shapeOn .none s pub) pub (.pre k) j (some dg) [u]).zeta
    _ _ (chkSum (E.c ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j (some dg) u) _
    (box_unit _ _ _ _ _ _ _) _ ((E.c ω).wires .none s pub (E.moved ω (E.shift ω Θ σ) s j)) e3 rfl rfl fun n hn => by
      have hx := fun t => triple_reads (ω := ω) (vals := pub.vals) (k := k) (h.attempts_sim (Θ := Θ) j) t
      have hi : ∀ y : V L, E.p.lag s j • (Ring.inverse (algebraMap Fq (V L) (E.p.lag s j)) * y) = y := fun y => by
        have : IsUnit (algebraMap Fq (V L) (E.p.lag s j)) := (IsUnit.of_mul_eq_one a ((mul_comm ..).trans ha)).map _
        rw [Algebra.smul_def, ← mul_assoc, Ring.mul_inverse_cancel _ this, one_mul]
      conv_lhs => rw [ListAt.moved, Pi.add_apply, Pi.smul_apply, h.moves_mask hd hf hj hp hn]
      simp only [Env.kmask, if_pos hh, hi, c_chkForms, if_pos e4, chkFormsP, e1, e2, map_smul, (hx _).1, (hx _).2]
      rfl
  refine ⟨key.1, fun i hi => ?_⟩
  simp only [chkFormsP, e1, e2]
  interval_cases i
  exacts [key.2.1, key.2.2]
theorem lin_honest (hd : digOf σ s k = some dg) (hf : proofOf σ s k j = some pf) (hj : j ∈ s.members)
    (hh : (E.c ω).honest s j = true) (hp : ((E.c ω).shapeOn .none s pub).proved = true)
    (e : pf = (E.c ω).checkOn .none s pub (.pre k) j dg ((E.c ω).truePt s j)) : ∀ e < 3,
    (chkFormsP (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j pf e).lin (E.moves ω Θ σ s pub) =
      if e < 2 then 0 else endGap (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub k j pf
        (gapSum (E.c ω) (E.gap ω Θ s pub k) s ((E.c ω).shapeOn .none s pub) pub.vals k pf.dg) := by
  obtain ⟨a, ha⟩ := h.lag_unit hj hh
  rw [Ctx.checkOn, Ctx.mkCheck, if_pos hp, c_chkMasked] at e
  obtain ⟨k1, k2⟩ := h.keep (Θ := Θ) hd hf hj hh hp e
  have hu := h.point (Θ := Θ) hd j
  rw [← h.shift_list, ListAt.moved] at hu
  rw [ListAt.moved] at k1 k2
  exact honest_lin (E.c ω) (E.box ω) _ _ (show 2 ≤ 256 by omega) (box_fits E ω) (h.mul _) hp ha _ _ dg rfl hu e
    (k1.trans (congrArg Proof.masked e)) k2
theorem lin_corrupt (hd : digOf σ s k = some dg) (hf : proofOf σ s k j = some pf) (hj : j ∈ s.members)
    (hh : ¬ (E.c ω).honest s j = true) (hp : ((E.c ω).shapeOn .none s pub).proved = true) (e : pf.dg = some dg) : ∀ e < 3,
    (chkFormsP (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j pf e).lin (E.moves ω Θ σ s pub) =
      if e < 2 then 0 else endGap (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub k j pf
        (gapSum (E.c ω) (E.gap ω Θ s pub k) s ((E.c ω).shapeOn .none s pub) pub.vals k pf.dg) := by
  refine ends_shift_gap _ _ _ _ _ _ _ _ (two_half _ (show 2 ≤ 256 by omega)) (box_unit _ _ _ _ _ _ _) pf.masked _ _
    fun n hn => ?_
  have ht : OnAttempts E s ((E.c ω).shapeOn .none s pub) (E.moves ω Θ σ s pub) (E.second ω Θ σ s pub.deal) :=
    ⟨fun u hu => (h.attempts_moves.1 u hu).trans (second_flat E ω σ s _ fun _ _ h => by cases h).symm,
      fun k => (h.attempts_moves.2 k).trans (second_flat E ω σ s _ fun _ _ h => by cases h).symm⟩
  have hx := fun t => triple_lin (ω := ω) (vals := pub.vals) (k := k) ht t
  have hs : linL (E.moves ω Θ σ s pub) (chkSum (E.c ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j (some dg) (pf.ts.getD 0 0)) =
      linL (E.second ω Θ σ s pub.deal) (chkSum (E.c ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) j (some dg) (pf.ts.getD 0 0)) := by
    simp only [chkSum, thirdSum, map_sub, map_add, map_sum, map_smul, linL_const, linL_proj, (hx _).2.2]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [h.moves_nu (by omega) (by have := Finset.mem_range.1 hi; omega)]
  rw [h.moves_mask hd hf hj hp hn]
  simp only [Env.kmask, if_neg hh, e, hs, map_smul, (hx _).1, (hx _).2.1]
  rfl

variable (hτ : ∀ x, (∀ s b i l κ u, x ≠ .stream s b i l κ u) → ω'.τ x = ω.τ x) (hw : E.Wants ω m s pub (.pre k))
  (hk : Keeps E ω Θ s pub k)
include hτ hw hk
theorem at_masked (j i dg u) : (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).chkMasked s ((E.c ω).shapeOn .none s pub) pub
    (.pre k) i dg u = chkMaskedP (E.c ω) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) i dg u := by
  rw [← shift_chkMasked (E.c ω) (E.box ω) (E.p.lag s j) (E.gap ω Θ s pub k)]
  obtain ⟨circ, hc⟩ : ∃ circ, E.at ω ω' (E.shift ω Θ σ) m s pub.deal j = E.p.own E.u ω'.τ ω'.τ' ω'.υ ω'.π circ := ⟨_, by rw [Env.at]⟩
  have h1 := at_digestW (E := E) (m := m) (s := s) hτ (E.shift ω Θ σ) pub.deal j
  have h2 := h.at_list (ω' := ω') hw hk j
  rw [hc] at h1 h2 ⊢
  rw [own_chkMasked]
  exact chkMaskedP_congr (c := shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)) (B := E.box ω)
    (box_rounds _ _ _ _ _ _ _) (at_calls hτ _ _ _ _ _) (box_masks _ _ _ _ _ _ _ _) h1 h2 dg u
theorem at_forms (j i pf e) : (E.at ω ω' (E.shift ω Θ σ) m s pub.deal j).chkForms s ((E.c ω).shapeOn .none s pub) pub
    (.pre k) i pf e = if pf.masked.length = 2 * (E.box ω).rounds s [(E.c ω).shapeOn .none s pub] (.pre k) 1 + 2 then
      chkFormsP (shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k)) (E.box ω) s ((E.c ω).shapeOn .none s pub) pub (.pre k) i pf e
    else ⟨0, if e = 2 then 1 else 0⟩ := by
  obtain ⟨circ, hc⟩ : ∃ circ, E.at ω ω' (E.shift ω Θ σ) m s pub.deal j = E.p.own E.u ω'.τ ω'.τ' ω'.υ ω'.π circ := ⟨_, by rw [Env.at]⟩
  have h1 := at_digestW (E := E) (m := m) (s := s) hτ (E.shift ω Θ σ) pub.deal j
  have h2 := h.at_list (ω' := ω') hw hk j
  have h3 := at_nu (E := E) (ω := ω) (ω' := ω') (m := m) (s := s) (E.shift ω Θ σ) pub.deal j
  rw [hc] at h1 h2 h3 ⊢
  rw [own_chkForms, box_rounds (ω := ω), chkFormsP_congr (c := shiftCtx (E.c ω) (E.p.lag s j) (E.gap ω Θ s pub k))
    (B := E.box ω) (box_rounds _ _ _ _ _ _ _) (at_calls hτ _ _ _ _ _) (box_masks _ _ _ _ _ _ _ _) h1 h2
    ((own_nodes _ _ _ _ _ _ _).trans (c_nodes E ω).symm) h3 pf]
end StepAt
end Gyre.Async.Coupling
