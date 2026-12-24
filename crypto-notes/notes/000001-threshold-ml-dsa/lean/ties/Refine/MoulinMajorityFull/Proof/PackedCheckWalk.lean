import Refine.MoulinMajorityFull.Proof.PackedCheckBridgeListed
import Refine.MoulinMajorityFull.Proof.PackedCheckFieldsOk
import Refine.MoulinMajorityFull.Proof.PackedCheckFlow
import Refine.MoulinMajorityFull.Proof.PackedCheckGated
import Refine.MoulinMajorityFull.Proof.PackedCheckWalkBase
import Refine.MoulinMajorityFull.Proof.PackedRunCheckGate
open Common MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

set_option maxHeartbeats 4000000 in
theorem check_packed_walk {I : prep.Running Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {member : Bool} (ht : Packed.Ok t) (laws : ring.HeldLaws X)
    (hL : CheckLaws I line p At t i member) {x : Self} {s : S} (hx : At 12 x s)
    {c : packed.program.Packed} {v : Dealt} {vq : ℕ → Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hv : member = true → v = vals t i (p.own s))
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hq : member = true → ∀ n < (count t true).2, vq n = (Packed.points t i (p.own s) true n).2)
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) :
    Meets X.toTables (fun z : Self × packed.program.Packed => line z.1) endKind (packed.check.check_packed I x c)
      ((earlyP p (Packed.check t i l l')).run s) (line x) fun r z v => r = .Ok () ∧ v.1 = .done () ∧ At 18 z.1 v.2 := by
  rw [Frame.check_eq_to]
  unfold packed.check.check_packed
  obtain ⟨cA, ecA, hcA⟩ := hL.group 12 x s hx
  simp only [ecA, bind_tc_ok]
  have hb := bounds ht
  have hsz : Check.Sized (plan t) := ⟨by simp only [plan]; apply lt_max_of_lt_right; omega,
    by have := products_le ht; omega⟩
  have hcl : alloc.sync.Arc.Insts.CoreCloneClone.clone alloc.alloc.Global.Insts.CoreAllocAllocatorClone cA = ok cA := rfl
  have hdr : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global cA = ok cA.val := rfl
  simp only [hcl, hdr, bind_tc_ok]
  have hck : cA.val.k.val = t.slots := by rw [hcA.k, if_neg (by omega)]
  refine Check.meets_step (packed_products_spec c.layout.attempts cA.val.k hc.layout.attempts hck (by omega) (by omega) (by omega))
    fun pr hpr => ?_
  refine Check.meets_step (Check.pieces_spec pr hpr hsz) fun a1 ⟨k1, k2, ea1, hk1, hk2⟩ => ?_
  have g0 : a1.index_usize 0#usize ⦃ z => z = k1 ⦄ := by step as ⟨z, hz⟩; simpa [ea1] using hz
  have g1 : a1.index_usize 1#usize ⦃ z => z = k2 ⦄ := by step as ⟨z, hz⟩; simpa [ea1] using hz
  refine Check.meets_step g0 ?_
  intro z0 hz0
  rw [hz0]
  refine Check.meets_step g1 ?_
  intro z1 hz1
  rw [hz1]
  refine Check.meets_step (taken_spec (R2 := fun _ c' => AfterClose c' c t) (take_check_spec ht hc _ _ hk1 hk2)
    fun r hr => close_spec ht hc hr.2.2.2.2.2.2) ?_
  rintro ⟨⟨own, pair, rq⟩, packed2⟩ ⟨r, hr, er, hcl⟩
  have hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hr
    have e1 : own = r.1.1 := congrArg (·.1) er
    have e2 : pair = r.1.2.1 := congrArg (·.2.1) er
    have e3 : rq = r.1.2.2 := congrArg (·.2.2) er
    subst e1 e2 e3
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, hcl⟩
  obtain ⟨fs, efs, hfs⟩ := spec_imp_exists first_coins_thin
  simp only [efs, bind_tc_ok]
  obtain ⟨o, eo, ho⟩ := hL.link 12 x s hx
  simp only [eo, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
  let xf12 : PartyState G → Vals := fun o => cat (8, 0) (MoulinMajority.narrow (ch t (vals t i o) true 0, 0))
    (MoulinMajority.narrow (ch t (vals t i o) true 8, (wide (skip (0, 2816 * t.candidates + 16) (Packed.points t i o true))).2))
  obtain ⟨hd12, hc12⟩ := listed_data' ht hL hx eo hv hq hT.own hT.rq 0#usize (by decide)
  refine Check.meets_step hd12 fun data hd => ?_
  rw [Frame.to12]
  refine meets_round_proj (hL.first x s fs data xf12 hx efs hfs hc12 hd) ?_ ?_
  · intro d x' r l₁ s' ⟨h13, hown, hC⟩
    show Meets _ _ _ (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok d)
      _) _ _ _
    simp only [Check.branch_ok, bind_tc_ok]
    obtain ⟨hcut1, hC0, hC1, hC2⟩ := hC
    refine Check.meets_step (opened_first_spec hC0 hC1 hC2) fun r1 hr1 => ?_
    by_cases hcols : (Check.Cols G.point t.dealers t.f 8 fun j g => (l₁ j g).1) ∧
        (Check.Cols G.point t.dealers t.f 8 fun j g => (l₁ j (8 + g)).1) ∧ (Check.Cols G.point t.dealers t.f 16 fun j g => (l₁ j g).2)
    · rw [if_pos hcols] at hr1
      have h12 := fit12 ht hcut1
      rw [if_pos hcols] at h12
      obtain ⟨c0, hfit, hwide, hq4⟩ := h12
      simp only [hfit, Option.elim]
      by_cases hz : Check.quadAt (zp t l₁ 8) 0 ≠ 0
      · rw [if_pos hz] at hr1
        obtain ⟨a, b, q, rfl, ha, hb', hq8⟩ := hr1
        simp only [Check.branch_ok, bind_tc_ok]
        have hreq : (require (quad (c0 0) 8 ≠ 0) : PreCommit G Unit) = .done () := if_pos (by rw [hq4]; exact hz)
        rw [hreq]
        show Meets _ _ _ (do
          let factors ← packed.weights.slot_factors b cA.val.k
          _) _ _ _
        refine Check.meets_step (slot_factors_spec b hb'.1 cA.val.k) fun factors hfac => ?_
        obtain ⟨o1, eo1, ho1⟩ := hL.link 13 x' s' h13
        simp only [eo1, bind_tc_ok]
        let y13 : Course := ⟨l, l', wide (c0 0), quad (c0 0) 8, 0, 0, 0, 0⟩
        let xf13 : PartyState G → ℕ → Kp := fun o => field2 t y13 (vals t i o) i
        have hv1 : member = true → v = vals t i (p.own s') := fun h => by rw [hown]; exact hv h
        have hq1 : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s') true m).2 := fun h => by
          rw [hown]; exact hq h
        have ha13 : Check.Is4 a y13.r₀.1 := by show Check.Is4 a (wide (c0 0)).1; rw [hwide]; exact ha
        have hb13 : Check.Is4 b y13.σ := by show Check.Is4 b (quad (c0 0) 8); rw [hq4]; exact hb'
        have hσ13 : y13.σ ≠ 0 := by show quad (c0 0) 8 ≠ 0; rw [hq4]; exact hz
        obtain ⟨⟨⟨lists, data⟩, packed3⟩, ef13, hsd⟩ := spec_imp_exists (sums13' ht laws hL hc hl hT h13 hv1 hq1 eo1 hk1 hk2 hck
          (y := y13) rfl rfl ha13 hb13 hσ13)
        simp only [ef13, bind_tc_ok]
        show Meets _ _ _ (do
          let i ← 2#usize * k1
          _) _ _ _
        have hk1b : (plan t).k1 ≤ 2 ^ 16 := hsz.bounds.2.1
        have hk1p : 0 < (plan t).k1 := hsz.bounds.1
        refine Check.meets_step (m := 2#usize * k1) (Q := fun z : Usize => z.val = 2 * (plan t).k1) (by
          step as ⟨z, hz⟩; rw [hz, hk1]) fun i2 hi2 => ?_
        refine Check.meets_step (m := i2 - 2#usize) (Q := fun z : Usize => z.val = 2 * (plan t).k1 - 2) (by
          step as ⟨z, hz⟩; rw [hz, hi2]) fun i3 hi3 => ?_
        obtain ⟨fs13, efs13, hfs13⟩ := spec_imp_exists (summed_thin i3 (by rw [hi3]; omega))
        simp only [efs13, bind_tc_ok]
        rw [Frame.to13]
        refine meets_round_proj (hL.sum 13 x' s' i3 (16 * (plan t).k1 - 16) fs13 data xf13 h13 (.inl rfl)
          (by rw [hi3]; omega) (by simp) efs13 hfs13 hsd) ?_ ?_
        · intro d2 x2 r2 l2 s2 ⟨h14, hown2, hS2⟩
          show Meets _ _ _ (do
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok d2)
            _) _ _ _
          simp only [Check.branch_ok, bind_tc_ok]
          obtain ⟨fs14, efs14, hfs14⟩ := spec_imp_exists coin_thin
          simp only [efs14, bind_tc_ok]
          obtain ⟨o2, eo2, ho2⟩ := hL.link 14 x2 s2 h14
          simp only [eo2, bind_tc_ok]
          let y14 : Course := { y13 with τ₂ := fun e => quad r2.sum (8 * e) }
          let xf14 : PartyState G → Vals := fun o => MoulinMajority.narrow (ch t (vals t i o) true 16, 0)
          have hv2 : member = true → v = vals t i (p.own s2) := fun h => by rw [hown2, hown]; exact hv h
          have hq2 : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s2) true m).2 := fun h => by
            rw [hown2, hown]; exact hq h
          obtain ⟨hd14, hc14⟩ := listed_data' ht hL h14 eo2 hv2 hq2 hT.own hT.rq 1#usize (by decide)
          refine Check.meets_step hd14 fun data14 hd => ?_
          rw [Frame.to14]
          refine meets_round_proj (hL.coin 14 x2 s2 fs14 data14 xf14 h14 (.inl rfl) efs14 hfs14 hc14 hd) ?_ ?_
          · intro d3 x3 r3 l3 s3 ⟨h15, hown3, hL3⟩
            show Meets _ _ _ (do
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok d3)
              _) _ _ _
            simp only [Check.branch_ok, bind_tc_ok]
            refine Check.meets_step (Check.listed_p hL3.2) fun r4 hr4 => ?_
            by_cases hcol4 : Check.Cols G.point t.dealers t.f 8 fun j g => (l3 j g).1
            · rw [if_pos hcol4] at hr4
              obtain ⟨w4, rfl, hw4⟩ := hr4
              have h14 := fit14 ht hL3.1
              rw [if_pos hcol4] at h14
              obtain ⟨c1, hfit1, hw1⟩ := h14
              simp only [hfit1, Option.elim, Check.branch_ok, bind_tc_ok]
              obtain ⟨o3, eo3, ho3⟩ := hL.link 15 x3 s3 h15
              simp only [eo3, bind_tc_ok]
              refine Check.meets_step hS2 fun v12 hv12 => ?_
              let y15 : Course := { y14 with r₁ := (wide (c1 0)).1 }
              let xf15 : PartyState G → ℕ → Kp := fun o => field4 t y15 (vals t i o) i
              have hw4' : Check.Is4 w4 y15.r₁ := by show Check.Is4 w4 (wide (c1 0)).1; rw [hw1]; exact hw4
              have hv3 : member = true → v = vals t i (p.own s3) := fun h => by rw [hown3, hown2, hown]; exact hv h
              have hq3 : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s3) true m).2 := fun h => by
                rw [hown3, hown2, hown]; exact hq h
              obtain ⟨⟨folded, data15⟩, es15, hsd15⟩ := spec_imp_exists (sums15' ht laws hL hc hl hT h13 eo1 hk1 hk2 hck
                (y := y15) rfl rfl ha13 hb13 hσ13 ef13 h15 (by rw [hown3, hown2]) hv3 hq3 eo3 hv12 (fun e => rfl) hw4')
              simp only [es15, bind_tc_ok]
              show Meets _ _ _ (do
                let i ← 2#usize * k2
                _) _ _ _
              have hk2b : (plan t).k2 ≤ 2 ^ 24 := hsz.bounds.2.2.2.1
              refine Check.meets_step (m := 2#usize * k2) (Q := fun z : Usize => z.val = 2 * (plan t).k2) (by
                step as ⟨z, hz⟩; rw [hz, hk2]) fun i5 hi5 => ?_
              obtain ⟨fs15, efs15, hfs15⟩ := spec_imp_exists (summed_thin i5 (by rw [hi5]; omega))
              simp only [efs15, bind_tc_ok]
              rw [Frame.to15]
              refine meets_round_proj (hL.sum 15 x3 s3 i5 (16 * (plan t).k2) fs15 data15 xf15 h15 (.inr rfl)
                (by rw [hi5]; omega) (by simp) efs15 hfs15 hsd15) ?_ ?_
              · intro d4 x4 r4' l4 s4 ⟨h16, hown4, hS4⟩
                show Meets _ _ _ (do
                  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok d4)
                  _) _ _ _
                simp only [Check.branch_ok, bind_tc_ok]
                obtain ⟨o4, eo4, ho4⟩ := hL.link 16 x4 s4 h16
                simp only [eo4, bind_tc_ok]
                let y16 : Course := { y15 with τ₄ := fun e => quad r4'.sum (8 * e) }
                let xf16 : PartyState G → Vals := fun o => MoulinMajority.narrow (ch t (vals t i o) true 24, 0)
                have hv4 : member = true → v = vals t i (p.own s4) := fun h => by
                  rw [hown4, hown3, hown2, hown]; exact hv h
                have hq4' : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s4) true m).2 := fun h => by
                  rw [hown4, hown3, hown2, hown]; exact hq h
                obtain ⟨hd16, hc16⟩ := listed_data' ht hL h16 eo4 hv4 hq4' hT.own hT.rq 2#usize (by decide)
                refine Check.meets_step hd16 fun data16 hd => ?_
                rw [Frame.to16]
                refine meets_round_proj (hL.coin 16 x4 s4 fs14 data16 xf16 h16 (.inr rfl) efs14 hfs14 hc16 hd) ?_ ?_
                · intro d5 x5 r5 l5 s5 ⟨h17, hown5, hL5⟩
                  show Meets _ _ _ (do
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok d5)
                    _) _ _ _
                  simp only [Check.branch_ok, bind_tc_ok]
                  have hlay3 : packed3.layout.attempts.val = t.attempts := by
                    have hl2 : packed2.layout = c.layout := congrArg (·.layout) hT.closed.shape
                    have hfl := first_left ht laws hL hc hl hT h13 hv1 hq1 eo1 hk1 hk2 hck (y := y13) rfl rfl ha13 hb13 hσ13
                    rw [ef13, spec_ok] at hfl
                    dsimp only at hfl
                    obtain ⟨o', eo', hiso⟩ := hL.link 13 x' s' h13
                    rw [eo1] at eo'
                    obtain rfl : o' = o1 := (Result.ok_injective eo').symm
                    cases o' with
                    | none =>
                      rw [first_step_none] at ef13
                      have e23 : packed2 = packed3 := congrArg Prod.snd (Result.ok_injective ef13)
                      rw [← e23, hl2]; exact hc.layout.attempts
                    | some L =>
                      have hm : member = true := by simpa using hiso.symm
                      obtain ⟨c1, hac, hk⟩ := hfl.1 hm
                      have h1 : c1.layout = c.layout := congrArg (·.layout) hac.shape
                      rcases hk with ⟨-, e3⟩ | ⟨-, e3, -⟩
                      · rw [e3, h1]; exact hc.layout.attempts
                      · have h3 : packed3.layout = c1.layout := congrArg (·.layout) e3
                        rw [h3, h1]; exact hc.layout.attempts
                  have hD : Check.Apart t.dealers t.f := Check.apart_dealers ht.setup ht.task
                  refine Check.meets_step (second_fold_spec hsz rfl packed3.layout.attempts cA.val.k hlay3 hck (by omega)
                    (by omega) (by omega) hD hL5.1 hL5.2) fun r7 hr7 => ?_
                  cases e5 : fit G.point t.dealers.toFinset t.f l5 with
                  | none =>
                    have hco : Check.coinOf t l5 = none := by simp [Check.coinOf, e5]
                    rw [hco] at hr7
                    dsimp only at hr7
                    rw [hr7]
                    simp only [Option.elim, Check.branch_err, Check.residual_err, bind_tc_ok]
                    exact Check.meets_fail (x := .CoinDegree) (by simp) (x5, packed3) s5
                  | some c2 =>
                    have hco : Check.coinOf t l5 = some (wide (c2 0)) := by simp [Check.coinOf, e5]
                    rw [hco] at hr7
                    dsimp only at hr7
                    simp only [Option.elim]
                    by_cases hne : ∀ e ∈ Icc 1 (plan t).k2, (wide (c2 0)).1 ≠ (e : Kp)
                    · rw [if_pos hne] at hr7
                      obtain ⟨w6, rfl, hw6⟩ := hr7
                      simp only [Check.branch_ok, bind_tc_ok]
                      have hreq6 : (require (∀ e ∈ Icc 1 (plan t).k2, (wide (c2 0)).1 ≠ (e : Kp)) : PreCommit G Unit) = .done () :=
                        if_pos hne
                      rw [hreq6]
                      let y17 : Course := { y16 with r₂ := (wide (c2 0)).1 }
                      refine Check.meets_step hS4 fun v19 hv19 => ?_
                      have hq8' : Check.Is8 q y17.r₀.2 := by show Check.Is8 q (wide (c0 0)).2; rw [hwide]; exact hq8
                      have hw6' : Check.Is4 w6 y17.r₂ := hw6
                      have hv5 : member = true → v = vals t i (p.own s5) := fun h => by
                        rw [hown5, hown4, hown3, hown2, hown]; exact hv h
                      have hq5 : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s5) true m).2 :=
                        fun h => by rw [hown5, hown4, hown3, hown2, hown]; exact hq h
                      obtain ⟨hd17, hc17⟩ := gate17' ht laws hL hc hl hT h13 eo1 hk1 hk2 hck (y := y17) rfl rfl ha13 hq8' hb13 hσ13
                        ef13 h15 eo3 hv12 (fun e => rfl) hw4' es15 h17 (by rw [hown5, hown4, hown3, hown2]) (by rw [hown3, hown2]) hv5 hq5 hv19
                        (fun e => rfl) hw6'
                      refine Check.meets_step hd17 fun data17 hdat17 => ?_
                      obtain ⟨fs17, efs17, hfs17⟩ := spec_imp_exists gate_thin
                      simp only [efs17, bind_tc_ok]
                      rw [Frame.to17]
                      refine meets_round_proj (hL.gate x5 s5 fs17 data17 (gate t y17 i) h17 efs17 hfs17 hc17 hdat17) ?_ ?_
                      · intro d6 x6 r6 l6 s6 ⟨h18, hg6⟩
                        show Meets _ _ _ (do
                          let cf8 ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok d6)
                          _) _ _ _
                        simp only [Check.branch_ok, bind_tc_ok]
                        have hcr6 : QuorumIs d6.quorum.val t := hg6.2.2.2.2.2.2
                        have hcd : link.received.Received.impl.quorum d6 = ok d6.quorum.val := by
                          obtain ⟨r0', er0, hr0⟩ := spec_imp_exists (landed_quorum_spec d6); rw [er0, hr0]
                        have hf17 : Check.Tab Check.Is4 (alloc.vec.Vec.deref factors).val t.slots fun s => y17.σ ^ (s + 1) := by
                          have hσb : kpOf b = y17.σ := by
                            show kpOf b = quad (c0 0) 8; rw [hq4]; exact hb'.2
                          rw [← hck]; exact Check.Tab.deref (hfac.congr fun s _ => by rw [hσb])
                        refine Check.meets_step (gated_spec ht hcd hcr6 hg6 cA.val.k hck (alloc.vec.Vec.deref factors) hf17)
                          fun r9 hr9 => ?_
                        by_cases hgh : GateHolds t y17.σ l6
                        · rw [if_pos hgh] at hr9
                          subst hr9
                          obtain ⟨p6, w7, hp6, hw7, heq⟩ := hgh
                          simp only [hp6, hw7, Option.elim]
                          have hreq7 : (require (∑ s ∈ range t.slots, y17.σ ^ (s + 1) * (quad (curve (deg t) p6 (slotAt s)) 0 *
                              quad (curve (deg t) p6 (slotAt s)) 8) + quad (w7 0) 0 * quad (w7 0) 8 =
                              quad (w7 0) 16) : PreCommit G Unit) = .done () := if_pos heq
                          rw [hreq7]
                          exact Check.meets_done ⟨rfl, rfl, h18⟩
                        · rw [if_neg hgh] at hr9
                          obtain ⟨xe, hxe, rfl⟩ := hr9
                          cases hp6 : fit G.point t.parties (deg t) (fun j => cut (24, 0) (l6 j)) with
                          | none =>
                            simp only [Option.elim]
                            exact Check.meets_fail hxe (x6, packed3) s6
                          | some p6 =>
                            cases hw7 : fit G.point t.signers t.f (fun j => skip (24, 0) (l6 j)) with
                            | none =>
                              simp only [Option.elim]
                              exact Check.meets_fail hxe (x6, packed3) s6
                            | some w7 =>
                              simp only [Option.elim]
                              have hreq7 : (require (∑ s ∈ range t.slots, y17.σ ^ (s + 1) * (quad (curve (deg t) p6 (slotAt s)) 0 *
                                  quad (curve (deg t) p6 (slotAt s)) 8) + quad (w7 0) 0 * quad (w7 0) 8 =
                                  quad (w7 0) 16) : PreCommit G Unit) = .fail := if_neg fun heq => hgh ⟨p6, w7, hp6, hw7, heq⟩
                              rw [hreq7]
                              exact Check.meets_fail hxe (x6, packed3) s6
                      · intro e L'
                        exact ⟨(L', packed3), by simp, rfl⟩
                    · rw [if_neg hne] at hr7
                      rw [hr7]
                      simp only [Check.branch_err, Check.residual_err, bind_tc_ok]
                      have hreq6 : (require (∀ e ∈ Icc 1 (plan t).k2, (wide (c2 0)).1 ≠ (e : Kp)) : PreCommit G Unit) = .fail :=
                        if_neg hne
                      rw [hreq6]
                      exact Check.meets_fail (x := .CoinRange) (by simp) (x5, packed3) s5
                · intro e L'
                  exact ⟨(L', packed3), by simp, rfl⟩
              · intro e L'
                exact ⟨(L', packed3), by simp, rfl⟩
            · rw [if_neg hcol4] at hr4
              rw [hr4]
              have hfit1 : fit G.point t.dealers.toFinset t.f l3 = none := by
                have h14 := fit14 ht hL3.1
                rwa [if_neg hcol4] at h14
              simp only [hfit1, Option.elim, Check.branch_err, Check.residual_err, bind_tc_ok]
              exact Check.meets_fail (x := .CoinDegree) (by simp) (x3, packed3) s3
          · intro e L'
            exact ⟨(L', packed3), by simp, rfl⟩
        · intro e L'
          exact ⟨(L', packed3), by simp, rfl⟩
      · rw [if_neg hz] at hr1
        rw [hr1]
        simp only [Check.branch_err, Check.residual_err, bind_tc_ok]
        have hreq : (require (quad (c0 0) 8 ≠ 0) : PreCommit G Unit) = .fail := if_neg (by rw [hq4]; exact hz)
        rw [hreq]
        exact Check.meets_fail (x := .CoinRange) (by simp) (x', packed2) s'
    · rw [if_neg hcols] at hr1
      rw [hr1]
      have hfit : fit G.point t.dealers.toFinset t.f l₁ = none := by
        have h12 := fit12 ht hcut1
        rwa [if_neg hcols] at h12
      simp only [hfit, Option.elim, Check.branch_err, Check.residual_err, bind_tc_ok]
      exact Check.meets_fail (x := .CoinDegree) (by simp) (x', packed2) s'
  · intro e L'
    exact ⟨(L', packed2), by simp, rfl⟩
end Refine.MoulinMajorityFull.Packed
