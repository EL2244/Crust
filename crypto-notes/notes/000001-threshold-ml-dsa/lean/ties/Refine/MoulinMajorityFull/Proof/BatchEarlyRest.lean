import Refine.MoulinMajorityFull.Proof.BatchEarlyFive
import Refine.MoulinMajorityFull.Proof.BatchEarlyFour
import Refine.MoulinMajorityFull.Proof.BatchEarlyFourSquares
import Refine.MoulinMajorityFull.Proof.BatchEarlyFourStep
open Common MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

theorem early_rest3 {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {Rel : Self → S → Prop}
    {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
    {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop}
    {Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop} {Shown : program.Program → S → Bytes → Prop}
    {At : ℕ → Self → S → Prop} {Mid : Received → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {o2 : PartyState G}
    {c : params.Params} {tries : Usize} {hub : Option batch.CoordinatorPart} {key : Option fips.PublicKey}
    {nuOf : S → Bytes} {DyAt : S → (ℕ → Fq) → Prop} {rOf : S → Broadcast G} {wordOf : S → Vals}
    (hC : EarlyCtx I line p Rel ridOf taskOf member Flight Out Shown At Mid t i o2 c tries hub key nuOf DyAt rOf wordOf)
    {o : PartyState G} {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) {pts0 pts : dealt.Points} {prog : program.Program}
    {count : Usize} {x : Self} {s : S} {r3 : Broadcast G} {ld3 : Received} {c4 : program.Program}
    {a2 nu : Std.Array U8 64#usize} {cx mw : program.Wires}
    (hF : ThreeFacts I p At t i member ridOf nuOf DyAt rOf o sz pts0 pts prog count x s r3 ld3 c4 a2 nu cx mw) :
    Meets X.toTables line endKind (earlyAfterThree I c (fOf t) tries hub key a2 nu cx mw pts (.Ok ld3) x c4)
      ((earlyP p (Key.rest3 t i r3)).run s) (line x) (EarlyPost p At t i member DyAt rOf wordOf) := by
  obtain ⟨hat4, hown, hr, hcut, ⟨hrid, hridv⟩, hnu, hmade, hdealt, hhub, hcount, hprog, hdr, hdy⟩ := hF
  obtain ⟨hc4, hcxW, hmwW⟩ := hprog
  have hsg : sz.signs.val = t.plan.signs := hsz.1
  obtain ⟨hv3, hs3, hk3⟩ := three_facts sz pts0 (Key.ptsG t i o) count.val t.plan.signs r3
  rw [hsg] at hs3
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (Prog.test_squares_spec hc4 hk3 (by rw [hs3, hv3]; simp [landedSums])
    (by rw [hs3]; obtain ⟨⟨S₀, kr, htb⟩, ⟨-, -, hK32, -⟩⟩ := And.intro hC.hbatch hC.htries; rw [htb]; simp [Task.plan]; omega))
  rcases hz with ⟨hok2, hz1, hz2, hz3⟩ | ⟨hnot, hz1, hz2⟩
  ·
    rcases z with ⟨z1, c5⟩
    simp only at hz1 hz2 hz3
    subst hz1
    obtain ⟨S₀, kr, htb⟩ := hC.hbatch
    obtain ⟨hK4, hK0, hK32, htries⟩ := hC.htries
    have hsqr : ∀ n < t.plan.signs, (r3.sum n).1 ≠ 0 ∧ IsSquare (r3.sum n).1 := by
      have := (three_squaresOk sz pts0 (Key.ptsG t i o) count.val r3).1 (by rw [hsg]; exact hok2)
      rwa [hsg] at this
    obtain ⟨dr, hdr1, hserved, haud, hrows⟩ := hdr
    rw [← hridv] at hserved haud hrows
    obtain ⟨d0, -, hd0⟩ := spec_imp_exists (Audit.new_spec (k_two htb) a2 dr tries htries hK32 hserved)
    dsimp only at hd0
    rw [← haud] at hd0
    have hcond : (∀ n < t.plan.signs, (r3.sum n).1 ≠ 0 ∧ IsSquare (r3.sum n).1) ∧ #r3.audited = t.attempts ∧
        r3.audited ⊆ range (2 * t.attempts) := ⟨hsqr, hd0.card.trans (audits_two (k_two htb)), cands_two (k_two htb) ▸ hd0.within⟩
    have hr3eq : Key.rest3 t i r3 = (Key.eshows t i r3).bind fun z => .done (z.1, z.2.1, z.2.2, r3) := by
      simp only [Key.rest3, require, if_pos hcond]
      rfl
    rw [hr3eq, earlyAfterThree_ok I c _ tries hub key a2 nu cx mw pts ld3 x c4 c5 ez]
    have hpts : Key.DealtAt t i o pts0 ∨ (pts0.plain : alloc.vec.Vec field.Fp).val = [] := by
      cases hm : member
      · exact .inr (hhub hm).1
      · exact .inl (hdealt hm)
    have hM : ((afterTakes (startOf sz pts0 (Key.ptsG t i o)) count.val).land (landedSums t.plan.signs r3)).testSquares =
        threeB sz pts0 (Key.ptsG t i o) (5632 * t.attempts) r3 := by rw [hcount, threeB, hsg]
    rw [hM] at hz2
    obtain ⟨hF3, hR3, -⟩ := threeB_facts htb ⟨hK0, hK32⟩ hsz hpts r3
    have hcx5 : IsW c5 cx ((startOf sz pts0 (Key.ptsG t i o)).take true (5632 * t.attempts)).1 := by
      rw [← hcount]; exact hcxW.ext hz3
    obtain ⟨hidle, hs4, hpre, hfit, hspare, hx4⟩ := four_ready htb ⟨hK0, hK32⟩ hsz hpts r3 hcx5
    obtain ⟨hd, dyv, hheld, hDy, hloop⟩ := hdy
    have hlen : key.isSome → (if member then 0 else 5632 * t.attempts) = 5632 * t.attempts := by
      intro hk
      have : member = false := by
        cases hm : member
        · rfl
        · have e := hC.hmem.1 hm
          rw [e] at hk
          simp at hk
      simp [this]
    have he : ∀ d, Audit.DrawnIs d t r3.audited r3.rows → ∃ o2 d7, I.openOpenerInst.prepRunningInst.link x = ok o2 ∧
        batch.entries_of o2 d c pts = ok d7 ∧ d7.val.length = 2 := fun d hd =>
      hC.hE.entriesOf x s d sz pts0 prog pts hat4 (by rw [hr]; exact hd) hsz hmade (fun hm => hown ▸ hdealt hm)
    obtain ⟨z4, ez4, hz4⟩ := spec_imp_exists (round4_spec (I := I.openOpenerInst.prepRunningInst) (cls := c) htries (k_two htb)
      ⟨hK4, hK0, hK32⟩ hC.hkey hdr1 hserved haud hrows hlen hheld hloop hz2 hF3 hR3 hidle hs4 hpre hfit hspare hx4 he)
    rcases z4 with ⟨drawn, dy, lw, circ, c7, more, data⟩
    obtain ⟨hdn, hdyT, ⟨m7, made, pq, hwent, hw7, hca, hlwI, hlwR, hlwH, hst7, hlwG⟩, hmore, hthin, o2', d7, images, v9, hl2,
      he2, hd72, hi2, hv92, hdata2⟩ := hz4
    rw [ez4, bind_tc_ok]
    have hptsS : Key.DealtAt t i o pts0 ∨
        ((pts0.plain : alloc.vec.Vec field.Fp).val = [] ∧ ∀ n, (t.plan.points t i o false n).1 = 0) := by
      cases hm : member
      · exact .inr ⟨(hhub hm).1, (hhub hm).2.2.2⟩
      · exact .inl (hdealt hm)
    obtain ⟨s4, κ4, hes, hsum, hA5⟩ := shows_init_batch htb ⟨hK4, hK0, hK32⟩ hsz hptsS r3 hcut
      (M' := m7) (made := made) (pq := pq) (fun ys => hst7 ys t.row _ _)
      ⟨hwent.grows.same.2.2.2.1, hwent.grows.same.2.2.2.2⟩
    obtain ⟨hf1, hf2, hf3, hf4, hbody, hsf⟩ := eshows_shape t i r3 s4 κ4 hes
    rw [hes]
    obtain ⟨-, -, -, hvl3, hl3, -⟩ := threeB_facts htb ⟨hK0, hK32⟩ hsz hpts r3
    have hsame := hwent.grows.same
    have hfol7 : member = true → i ∈ t.dealers → m7.follows = false := fun hm hi => by
      rw [hsame.1]
      exact threeB_follows (hdealt hm) hi (by rw [htb]; simp only [Task.plan]; omega) _ _ _
    have hland7 : m7.landed = m7.values.length := by rw [hsame.2.2.2.1, hsame.2.2.2.2, hl3, hvl3]
    have hridMid : ∀ ld x' s', Mid ld x' s' → ridOf s' = ridOf s → I.openOpenerInst.prepRunningInst.rid x' = ok a2 := by
      intro ld x' s' hmid hrs
      obtain ⟨r', hr', hvb'⟩ := hC.hI.sid x' s' (hC.hE.relMid ld x' s' hmid)
      have : r' = a2 := Aeneas.Std.Array.ext _ _ (Rust.bytes_injective (hvb'.trans (hrs.trans hridv.symm)))
      rw [← this]; exact hr'
    have hb4 : member = true → s4.body (p.own s) = body4 t i (p.own s) r3 m7 := fun _ => by
      rw [hbody (p.own s), body4, showBody, hown, hsum]
    show Meets X.toTables line endKind _ ((earlyP p (.send s4 fun r l => (κ4 r l).bind fun z => .done (z.1, z.2.1, z.2.2, r3))).run s)
      (line x) _
    refine round4_meets hC.hE.beside4 hC.hE.audit4 hat4 hr.symm hdn hDy hdyT hwent.is hfol7 hland7 hw7 hmore hthin hl2 he2
      hd72 hi2 hv92 hdata2 hnu hridMid hC.hcls hsz hmade (fun hm => hown ▸ hdealt hm) ⟨hf1, hf2, hf3, hf4⟩ hb4 ?_
    intro x' s' c8 r4 l4 val2 h5 hown5 his8 hext8 hw8 hdy8 hr8 hvals
    have hmw8 : IsW c8 mw (((startOf sz pts0 (Key.ptsG t i o)).take true (5632 * t.attempts)).2.take true 2816).1 := by
      rw [← hcount]; exact ((hmwW.ext hz3).ext hwent.ext).ext hext8
    refine early_five hC (o := o) (sz := sz) (pts0 := pts0) (r4 := r4)
      ⟨h5, hown5.trans hown, hr8.trans hr, hw8, ⟨dyv, hdy8, hdyT⟩, hdn, hvals,
        ⟨c5, c7, m7, made, pq, cx, _, hz2, hF3, hR3, hidle, hs4, hpre, hfit, hspare, hx4, hwent, hw7, hca, hlwI, hlwR, hlwH,
          hlwG, hcx5.1.symm, hst7, his8, hext8, hmw8, rfl, hA5 r4 l4 (hsf r4 l4)⟩, hdealt, fun hm => ⟨(hhub hm).1, (hhub hm).2.1, (hhub hm).2.2.1⟩,
        ⟨prog, hmade⟩, hsz⟩
  ·
    have hcode : earlyAfterThree I c (fOf t) tries hub key a2 nu cx mw pts (.Ok ld3) x c4 = ok (.Err (.Failed .SquareOrBit), x) := by
      rcases z with ⟨z1, z2⟩
      simp only at hz1 hz2
      subst hz1 hz2
      simp [earlyAfterThree, ez]
    have hfail : Key.rest3 t i r3 = .fail := by
      simp only [Key.rest3, require]
      rw [if_neg]
      · rfl
      · rintro ⟨h1, -⟩
        apply hnot
        exact (three_squaresOk sz pts0 (Key.ptsG t i o) count.val r3).2 (by rw [hsg]; exact h1) |> fun h => by
          rw [hsg] at h; exact h
    rw [hcode, hfail]
    exact Check.meets_fail (by intro h; cases h) _ _
end Refine.MoulinMajorityFull.Batch
