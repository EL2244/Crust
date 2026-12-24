import Refine.MoulinMajorityFull.Proof.BatchEarlyFiveFacts
import Refine.MoulinMajorityFull.Proof.BatchEarlyFiveLand
import Refine.MoulinMajorityFull.Proof.BatchEarlyFourAudit
import Refine.MoulinMajorityFull.Proof.BatchEarlyFourFacts
import Refine.MoulinMajorityFull.Proof.BatchEarlyOut
import Refine.MoulinMajorityFull.Proof.BatchEarlyStages
import Refine.MoulinMajorityFull.Proof.BatchRun
import Refine.MoulinMajorityFull.Proof.KeyRunOnMap
open Common MoulinMajority
open _root_.Rust moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

set_option maxHeartbeats 1000000 in
theorem early_five {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {Rel : Self → S → Prop}
    {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
    {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop}
    {Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop} {Shown : program.Program → S → Bytes → Prop}
    {At : ℕ → Self → S → Prop} {Mid : Received → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {o2 : PartyState G}
    {c : params.Params} {tries : Usize} {hub : Option batch.CoordinatorPart} {key : Option fips.PublicKey}
    {nuOf : S → Bytes} {DyAt : S → (ℕ → Fq) → Prop} {rOf : S → Broadcast G} {wordOf : S → Vals}
    (hC : EarlyCtx I line p Rel ridOf taskOf member Flight Out Shown At Mid t i o2 c tries hub key nuOf DyAt rOf wordOf)
    {o : PartyState G} {sz : dealt.Sizes} {pts0 points : dealt.Points} {x : Self} {s : S}
    {r3 r4 : Broadcast G} {val2 : Received} {c8 : program.Program} {drawn : audit.Drawn}
    {dy : alloc.vec.Vec field.Fq} {lw mw : program.Wires} {circ : batch.Circuit}
    {e : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)}
    (hF : FourFacts p At t i member DyAt rOf wordOf o sz pts0 points x s r3 r4 val2 c8 drawn dy lw mw circ e) :
    Meets X.toTables line endKind (earlyAfterAudit I c tries drawn dy lw circ mw points val2 x c8)
      ((earlyP p (e.bind fun z => .done (z.1, z.2.1, z.2.2, r3))).run s) (line x)
      (EarlyPost p At t i member DyAt rOf wordOf) := by
  obtain ⟨hat5, hown, hr, hword, ⟨dyv, hdyAt, hdyTab⟩, hdrawn, himages, hrun, hdealt, hhub, ⟨c0, hmade⟩, hsz⟩ := hF
  obtain ⟨c5, c7, m7, made, pq, cx, vm, hc5, hfine, hroot, hidle, hsigns, hpre, hfit, hspare, hholds, hwent, hw7, hcirc,
    hlwW, hnw, hlwH, hlwG, hcxV, hst7, hc8, hext78, hmwW, hvm, hA⟩ := hrun
  rw [earlyP_bind_done]
  apply meets_map
  unfold earlyAfterAudit
  obtain ⟨img, eimg, himg⟩ := spec_imp_exists himages
  rw [eimg, bind_tc_ok]
  simp only [core.mem.drop, bind_tc_ok]
  obtain ⟨S₀, kr, htb⟩ := hC.hbatch
  obtain ⟨hK4, hK0, hK32, htries⟩ := hC.htries
  have hp : Key.ptsG t i o false = rd' (Key.plainTw t i o).p := by funext n; simp [Key.ptsG]
  have hk : Key.ptsG t i o true = rd' (Key.keptTw t i o).p := by funext n; simp [Key.ptsG]
  have hrr := run_room htb ⟨hK4, hK0, hK32⟩ hsz hwent (hst7 0 t.row (Key.ptsG t i o true) (candidateOf t r3))
    (landedSums m7.waiting r4)
  obtain ⟨u0, d0, l0, w0, p0, f0, o0⟩ := fourModel_more sz pts0 (Key.ptsG t i o) t.attempts r3
  obtain ⟨hv4, hcl4, hld4, hct4, htf4, htt4, -⟩ := fourModel_facts sz pts0 (Key.ptsG t i o) t.attempts r3
  have hsame := hwent.grows.same
  have hkp : sz.kept.val = 6130 * t.attempts + 2816 := by rw [hsz.2.2.1, htb]; rfl
  have hsg : sz.signs.val = t.plan.signs := hsz.1
  have hpre : m7.PreLand (landedSums m7.waiting r4) := by
    have hsh := hwent.fine.shown
    show m7.values.length + (landedSums m7.waiting r4).length = m7.count
    rw [show (landedSums m7.waiting r4).length = m7.waiting by simp [landedSums]]
    unfold Prog.waiting; omega
  have hf8 := Prog.Fine.land hwent.fine hpre
  have hr8 : (m7.land (landedSums m7.waiting r4)).Rooted := by
    refine Prog.Rooted.land (hroot.grows hwent.grows) ?_ _
    intro e
    have := hrr.1
    simp [Prog.land, Prog.count, e] at this
    omega
  have hroom := lw_room (sz := sz) (pts0 := pts0) (pt := Key.ptsG t i o) (K := t.attempts) rfl hwent (lw_wire hlwG hcxV)
    (live_facts (k_two htb) hdrawn.card hdrawn.within).2 (by simp [sizesDealt, hkp]; omega) (landedSums m7.waiting r4)
  have hfol : member = true → i ∈ t.dealers → (m7.land (landedSums m7.waiting r4)).follows = false := by
    intro hm hi
    show m7.follows = false
    rw [hsame.1]
    exact threeB_follows (hdealt hm) hi (by rw [htb]; simp only [Task.plan]; omega) _ _ _
  have hmh : (m7.land (landedSums m7.waiting r4)).Has vm 2816 fun _ g => Key.ptsG t i o true (5632 * t.attempts + g) := by
    have hf8d : (m7.land (landedSums m7.waiting r4)).first true = sizesDealt sz false := by
      show (if true = true then m7.dealt false else 0) = _
      rw [if_pos rfl, hsame.2.2.1, d0]
    have e1 : vm = Wv.run ((m7.land (landedSums m7.waiting r4)).first true + 5632 * t.attempts) 2816 := by
      rw [hvm, hf8d]; unfold startOf; split <;> simp [Prog.take, Prog.start, Prog.first, Function.update, Wv.run]
    have hd := hf8.has_dealt true (a := 5632 * t.attempts) (n := 2816) (by
      show 5632 * t.attempts + 2816 ≤ m7.dealt true
      rw [hsame.2.2.1, d0]; simp [sizesDealt, hkp]; omega)
    rw [e1]
    exact hd.1
  rw [← bind_pure ((earlyP p e).run s)]
  refine meets_bind_gen (circuit_run_meets hC.hE.shows htb hK4 hK0 hp hk hA hat5 hown hc8 hf8 hr8
    (hcirc.land _) hC.hcls (hlwW.ext hext78) (hlwH.land _) (Prog.ready_land _ _) hroom.1 hroom.2 (fun _ => rfl) hfol hmwW hmh
    hrr.2.2.2.2) ?_ ?_
  · rintro r6 ⟨x5, c9⟩ ⟨b, σ⟩ ⟨h11, hown11, hword11, hdy11, hr11, hv⟩
    rcases b with ⟨out, seen, n⟩ | mm
    · obtain ⟨hn, shown, m'', a6, c6, c10, a11, c11, rfl, his, hext9, hfine'', hfol'', hdealt'', htf'', htt'', hld'', hvl'',
        hct'', hpr'', hval'', hall⟩ := hv
      obtain ⟨-, o', hend, hR, hSL, hTry, hpast⟩ := hall 0
      have hkept : points.kept = pts0.kept ∧ points.kept_q = pts0.kept_q := by
        by_cases hp0 : (pts0.plain : alloc.vec.Vec field.Fp).val = []
        · rw [(hmade.1 hp0).2]; exact ⟨rfl, rfl⟩
        · obtain ⟨-, -, -, h3, h4⟩ := hmade.2 hp0; exact ⟨h3, h4⟩
      have hlv := live_facts (k_two htb) hdrawn.card hdrawn.within
      have hl : Audit.Tab (fun (x : Usize) n => x.val = n) drawn.live.val t.attempts (candidateOf t r3) := by
        have e : nats drawn.live.val = (List.range (2 * t.attempts)).filter (· ∉ r3.audited) := cands_two (k_two htb) ▸ hdrawn.live
        refine ⟨?_, fun k hk => ?_⟩
        · have := congrArg List.length e; simp only [nats, List.length_map] at this; rw [this, hlv.1]
        · have := congrArg (·[k]?) e
          simp only [nats, List.getElem?_map] at this
          rw [List.getElem?_eq_getElem hk] at this
          simp only [Option.map_some] at this
          simp only [candidateOf, cands_two (k_two htb)]
          rw [List.getD_eq_getElem?_getD, ← this]; rfl
      have own_eq : ∀ o', (if member then some o else none) = some o' → member = true ∧ o' = o := by
        intro o' h; cases member
        · simp at h
        · simp at h; exact ⟨rfl, h.symm⟩
      have own_none : (if member then some o else none) = none → member = false := by
        intro h; cases member
        · rfl
        · simp at h
      have hdy' : Audit.Tab IsQ dy.deref.val (if (if member then some o else none).isSome then 0 else 5632 * t.attempts) dyv := by
        rw [Audit.deref_val]; cases member <;> simpa using hdyTab
      obtain ⟨outs, eo, ho⟩ := spec_imp_exists (show batch.outputs c9 points drawn.live.deref img.deref dy.deref shown.deref tries
          ⦃ outs => OutputsIs t i outs out r3 r4.word (fun τ k => dyv (2816 * candidateOf t r3 τ + k)) (if member then some o else none) ⦄ from
        outputs_spec his htb hK32 (kv := Key.ptsG t i o true)
        (fun o' ho' => by
          obtain ⟨hm, rfl⟩ := own_eq o' ho'
          obtain ⟨a1, a2, -⟩ := hdealt hm
          rw [hkept.1, hkept.2]
          refine ⟨a1, a2, fun k hk => ?_⟩
          simp [Key.ptsG, Key.keptTw, Key.rd_tab, hk])
        (fun h0 => by
          have hm := own_none h0
          rw [hkept.1, hkept.2]; exact ⟨(hhub hm).2.1, (hhub hm).2.2⟩)
        (by rw [Audit.deref_val]; exact hl) (fun τ hτ => hlv.2.1 τ hτ) (by rw [Audit.deref_val]; exact himg) hdy'
        (congrArg Outputs.revealed hR)
        (fun o' ho' x k => by
          obtain ⟨-, rfl⟩ := own_eq o' ho'
          rw [← hR]; rfl)
        (endOf_m hend) (by rw [Audit.deref_val]; exact hSL.1)
        (fun s' hs' => by
          rw [Audit.deref_val] at hs'
          have := hTry s' hs'
          have hd8 : (m7.land (landedSums m7.waiting r4)).dealt true = t.plan.kept := by
            show m7.dealt true = _; rw [hwent.grows.same.2.2.1, d0]; rw [htb] at hkp ⊢; simp [sizesDealt, hkp]; rfl
          rwa [hd8] at this)
        (by rw [Audit.deref_val]; exact hSL.2.2) hpast htries)
      refine meets_pure (t := .Ok (c9, points, outs)) (L' := x5) (by simp [core.result.Result.Insts.CoreOpsTry.branch, eo]) rfl ?_
      have sdf : sizesDealt sz false = 66697 * t.attempts := by
        have e1 : sz.signs.val = 62716 * t.attempts := by rw [hsz.1, htb]; rfl
        have e2 : sz.masks.val = 3981 * t.attempts := by rw [hsz.2.1, htb]; rfl
        simp [sizesDealt, e1, e2]; ring
      have sdt : sizesDealt sz true = 6130 * t.attempts + 2816 := by simp [sizesDealt, hkp]
      have hd8 : (m7.land (landedSums m7.waiting r4)).dealt = sizesDealt sz := hwent.grows.same.2.2.1.trans d0
      simp only [EarlyPost, Last.map]
      have hclosed : m''.Closed := by
        refine ⟨hvl'', ?_⟩
        funext b
        cases b
        · rw [htf'', hdealt'', hrr.2.2.1, hd8, sdf]; ring
        · rw [htt'', hdealt'', hrr.2.2.2.1, hd8, sdt]; ring
      have hprod : m''.products = t.plan.products := by
        have hP : t.plan.products = 72329 * t.attempts := by
          rw [show t.plan.products = (Task.batch S₀ kr t.attempts : MoulinMajority.Task G).plan.products from by rw [← htb]]; rfl
        rw [hpr'', hrr.2.1, hP]; ring
      have hsm : t.plan.signs + t.plan.masks = sizesDealt sz false := by simp [sizesDealt, hsz.1, hsz.2.1]
      refine ⟨h11, hn, hr11.trans hr, c9, points, outs, rfl, ⟨m'', his, hclosed, hprod⟩, fun hm => ⟨?_, ?_⟩, dyv,
        hdy11 dyv hdyAt, ?_⟩
      ·
        rw [hown11]
        obtain ⟨a1, a2, a3⟩ := hdealt hm
        have c1 : (t.plan.count t true).1 = t.plan.kept + 8 ∧ (t.plan.count t true).2 = t.plan.keptModQ + 16 := by
          rw [htb]; exact ⟨rfl, rfl⟩
        refine ⟨by rw [hkept.1, ← c1.1]; exact a1, by rw [hkept.2, ← c1.2]; exact a2, ?_⟩
        split_ifs at a3 ⊢ with hi
        · have cP : ∀ P : Plan, P.count t false = (P.signs + P.masks + 32 + 16 * P.k1 + 16 * P.k2, 16) := by
            intro P; rw [htb]; rfl
          have c0 : (t.plan.count t false).1 = t.plan.signs + t.plan.masks + (32 + 16 * t.plan.k1 + 16 * t.plan.k2) ∧
              (t.plan.count t false).2 = 16 := by
            rw [cP]; constructor <;> simp only; ring
          have hne : (pts0.plain : alloc.vec.Vec field.Fp).val ≠ [] := by
            intro e; rw [e] at a3; have h1 := a3.1.1; rw [List.length_nil, c0.1] at h1
            revert h1; generalize t.plan.k1 = a; generalize t.plan.k2 = b; generalize t.plan.signs = c
            generalize t.plan.masks = d; intro h1; omega
          obtain ⟨-, hpl, hpq, -, -⟩ := hmade.2 hne
          refine ⟨?_, by rw [hpq, ← c0.2]; exact a3.2⟩
          rw [show (points.plain : alloc.vec.Vec field.Fp).val = _ from hpl, ← hsm]
          have := a3.1.drop (t.plan.signs + t.plan.masks)
          rw [c0.1, Nat.add_sub_cancel_left] at this
          exact this.congr fun k _ => rfl
        · rw [(hmade.1 a3).2]; exact a3
      ·
        rw [hown11]
        refine ⟨m'', his, hclosed, hprod, fun hi => ⟨by rw [hfol'']; exact hfol hm hi, by rw [hdealt'', hd8, ← hsm], 0,
          (hall 0).1.symm, fun n hn' => ?_⟩⟩
        have hn2 : n < 66697 * t.attempts := by rw [hsm, sdf] at hn'; exact hn'
        have hw8 : n < (m7.land (landedSums m7.waiting r4)).wires := by
          have := hf8.one; simp only [Prog.one, hd8, sdf, sdt] at this; omega
        rw [hval'' n hw8, (hf8.dealt n (by simp only [Prog.one, hd8, sdf, sdt]; omega)).2]
        simp only [Prog.dealtVal, hd8, show n < sizesDealt sz false by rw [sdf]; exact hn2, if_true, Key.ptsG,
          Bool.false_eq_true, if_false, Key.plainTw, Key.rd_tab]
        have cP : ∀ P : Plan, P.count t false = (P.signs + P.masks + 32 + 16 * P.k1 + 16 * P.k2, 16) := by
          intro P; rw [htb]; rfl
        have hle : t.plan.signs + t.plan.masks ≤ (t.plan.count t false).1 := by
          rw [cP]; simp only; generalize t.plan.k1 = a; generalize t.plan.k2 = b; omega
        rw [if_pos (lt_of_lt_of_le hn' hle)]
      · rw [hword11, hword, hown11]; exact ho
    · exact absurd hv id
  · rintro r6 ⟨x5, c9⟩ h hk
    obtain ⟨err, rfl⟩ := endKind_err hk
    refine ⟨.Err err, x5, ?_, rfl, ?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · cases err with
      | Failed y => cases y <;> exact hk
      | _ => exact hk
end Refine.MoulinMajorityFull.Batch
