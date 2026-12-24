import Refine.MoulinMajorityFull.Proof.KeyRunOnLateEnd
import Refine.MoulinMajorityFull.Proof.KeyRunOnLateFacts
import Refine.MoulinMajorityFull.Proof.KeyRunOnLateSixteen
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

theorem gmOf_congr {f g : ℕ → Fp} (h : ∀ j < 128, f j = g j) (k : ℕ) : gmOf f k = gmOf g k := by
  unfold gmOf below
  split_ifs
  · refine congrArg (fun F => intt F _) (funext fun j => h _ ?_)
    split_ifs <;> omega
  · rfl

theorem rr_small : roundsRoom 4 [22, 22, 22, 22] ≤ 10000 := by decide
theorem rs_eq : roundsSize 4 [22, 22, 22, 22] = 152 := by decide

variable [X : MoulinMajority.Rust.Ext] {Self S : Type}

theorem late_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G}
    (hL : ShowLaws p Rel nOf t i Flight Out Shown) {o : PartyState G} {pts : dealt.Points}
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 10) (ho : p.own s = o)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hf : m.Fine (ptsG t i o))
    {fourth : key.Fourth} {tied half : program.Masked} {e : ℕ → Fp} {tv hv : Ys → ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp} (hfx : FourthAt m fourth e pv)
    {primed sum : program.Wires} {sv : Ys → Fp}
    (hpr : m.Has (wv primed) 128 (fun ys i => ((t.row.sc1 : Fp) ^ 2)⁻¹ * gmOf (hv ys) i)) (hpl : (wv primed).listed = 0)
    (hsm : m.Has (wv sum) 1 (fun ys _ => sv ys)) (hsl : (wv sum).listed = 0)
    {bounds : circuit.Comparisons} {K : Ys → List (List (Fp × Fp))} (hK : ∀ ys, m.SegsAt ys (segsOf bounds) (K ys))
    (hfree : m.SegsFree (segsOf bounds)) (hlen : (segsOf bounds).map (·.length) = List.replicate 6 1)
    {cls : params.Params} (hcls : ClassReads cls (G.params t.committee))
    {e10 : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
      (keptTw t i o).p (fun ys => afterRounds t.row (ptsG t i o true) e (tv ys) (gmOf (hv ys), sv ys) (fun j => pv j ys) 0
        (fun j => (K ys).getD j [])) e10 m 10)
    (hmt : IsMasked c tied (wv tied.values, (5665, 10017), (42506, 46858)))
    (hmh : IsMasked c half (wv half.values, (10017, 10145), (46858, 46986)))
    (hkept : Check.Tab Check.IsP (pts.kept : alloc.vec.Vec field.Fp).val (t.plan.count t true).1
      (fun k => (t.plan.points t i o true k).1))
    (htf : m.taken false = 36983) (htt : m.taken true = 10145) (hcount : m.count = 47095) (hprod : m.products = 44149)
    (hdealt : m.dealt = sizesDealt dealt.Sizes.KEY) (hfit : m.Fits 100000) (hfol : i ∈ t.dealers → m.follows = false)
    (htv : ∀ ys k, k < 4352 → tv ys k = ptsG t i o true (5665 + k) + ys (42506 + k))
    (hhv : ∀ ys k, k < 128 → hv ys k = ptsG t i o true (10017 + k) + ys (46858 + k)) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind
      (afterFive I x c bounds fourth tied half primed sum cls) ((earlyP p e10).run s) (line x)
      fun r z v => Rel z.1 v.2 ∧ match v.1 with
        | .done (out, seen, n) => ∃ outs, r = .Ok outs ∧ n = 17 ∧ nOf v.2 = 17 ∧ p.own v.2 = o ∧
            OutputsAt t i o out outs pts z.2 ∧ Check.Ready t.plan t i seen o z.2
        | .last _ => False := by
  have hMl : m.values.length = m.count := hA.2.1
  refine ten_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf hL (by subst htask; simp [Task.rounds]) hx hn ho hc hfol hf hK hfree hlen
    (hfit.mono (by norm_num)) (by rw [hcount, hprod]; norm_num) hA ?_
  intro x1 s1 c1 m9 sums1 val e11 hR1 hn1 ho1 his1 hext1 hg9 hfine1 hcnt9 hprod9 htk9 hsl1 hbits hgood hval hA11
  have hv9 : m9.values = m.values := hg9.same.2.2.2.2
  have hM11v : (m9.land sums1).values = m.values ++ sums1 := by simp [Prog.land, hv9]
  have hval' : ∀ v, ∀ u < 2, (foundOf (zOf tv hv sv pv (yOf m.count) ((m9.land sums1).path v))).getD u 0 =
      (val.val[u]!).val ∧ (val.val[u]!).val < 6 := by
    intro v u hu
    rw [foundOf_zOf, goodIn_congr fun u' hu' => yOf_path sums1 hM11v hMl v (by omega)]
    have e1 := val_of_take hval hgood hu
    refine ⟨e1, ?_⟩
    rw [← e1, List.getD_eq_getElem _ _ (by omega)]
    exact goodIn_lt (List.getElem_mem _)
  have g9 := hg9.wires.2
  have l9 := hg9.lists.2
  refine eleven_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf hL (by subst htask; simp [Task.rounds])
    hR1 hn1 ho1 his1 (fun hd => by show m9.follows = false; rw [hg9.same.1]; exact hfol hd) hfine1 (fun _ => rfl)
    ((hfx.grows hg9).land sums1) ((hpr.grows hg9).land sums1) hpl ((hsm.grows hg9).land sums1) hsl hval' hcls
    ⟨by show m9.wires + 184 < _; have := hfit.1; omega, by show m9.lists.length + 184 < _; have := hfit.2; omega⟩
    ⟨by show m9.count + 2 < _; rw [hcnt9, hcount]; norm_num, by show m9.products < _; rw [hprod9, hprod]; norm_num⟩ hA11 ?_
  intro x2 s2 c12 c13 m11 sums2 m13 tests ow ov e12 hR2 hn2 ho2 hext2 hg11 hcnt11 hprod11 htk11 hsl2 hfine2 hadd hov hovs hseg
    hfree2 hA12
  have hq11 := hadd.adds.quiet
  have hg13 := hadd.adds.grows
  have hv11 : m11.values = m.values ++ sums1 := by rw [hg11.same.2.2.2.2, hM11v]
  have hM12v : (m11.land sums2).values = m.values ++ sums1 ++ sums2 := by simp [Prog.land, hv11]
  have hv13 : m13.values = m.values ++ sums1 ++ sums2 := by rw [hg13.same.2.2.2.2, hM12v]
  have hM11c : (m9.land sums1).count = m.count + 6 := hcnt9
  have htk13 : m13.taken = m.taken := by rw [hq11.2]; show m11.taken = _; rw [htk11]; exact htk9
  have hdl13 : m13.dealt = m.dealt := by rw [hg13.same.2.2.1]; show m11.dealt = _; rw [hg11.same.2.2.1]; exact hg9.same.2.2.1
  have hcnt13 : m13.count = m.count + 8 := by
    simp only [Prog.count] at hq11 ⊢; rw [hq11.1]; show m11.claims.length = _
    have := hcnt11; simp only [Prog.count] at this hM11c ⊢; omega
  have hprod13 : m13.products = m.products := by
    simp only [Prog.products] at hprod11 hprod9 ⊢; rw [hq11.1]; show (m11.claims.map _).sum = _; rw [hprod11]; exact hprod9
  have hoF : ∀ v, ∀ u < 2, below 2 (after (m9.land sums1).count ((m11.land sums2).path v)) u = ov u := by
    intro v u hu
    simp only [below, after, if_pos hu, Prog.path, hM12v, List.length_append, hMl, hsl1, hsl2, hM11c]
    rw [if_pos (by omega), List.getD_append_right _ _ _ _ (by simp; omega), hovs u hu]
    congr 1; simp; omega
  have hy12 : ∀ v, ∀ u < 6, yOf m.count ((m11.land sums2).path v) u 0 = sums1.getD u 0 := fun v u hu => by
    have := yOf_path (u := u) (sums1 ++ sums2) (by rw [hM12v, List.append_assoc]) hMl v (by simp [hsl1, hsl2]; omega)
    rw [this, List.getD_append _ _ _ _ (by omega)]
  have hA12' : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
      (keptTw t i o).p (testStage t.row (ptsG t i o true) (fun ys => below 2 (after (m9.land sums1).count ys))
        (zOf tv hv sv pv (yOf m.count)) 5
        (fun ys => testSegs e (fun u => (val.val[u]!).val) pv ov (fun u => if u = 0 then t.row.cap0 else t.row.cap1) ys 4))
      e12 m13 12 := by
    refine ShowsAt.adds (ShowsAt.congr hA12 fun v => ?_) hfine2 hadd.adds
    have ha' : ∀ u < 2, (foundOf (zOf tv hv sv pv (yOf m.count) ((m11.land sums2).path v))).getD u 0 =
        (val.val[u]!).val ∧ (val.val[u]!).val < 6 := by
      intro u hu
      rw [foundOf_zOf, goodIn_congr fun u' hu' => hy12 v u' hu']
      have e1 := val_of_take hval hgood hu
      refine ⟨e1, ?_⟩
      rw [← e1, List.getD_eq_getElem _ _ (by omega)]
      exact goodIn_lt (List.getElem_mem _)
    have hts := testSegs_eq t.row e (tv ((m11.land sums2).path v)) (gmOf (hv ((m11.land sums2).path v)), sv ((m11.land sums2).path v))
      (fun j => pv j ((m11.land sums2).path v)) pv (fun _ => rfl) (yOf m.count ((m11.land sums2).path v))
      (fun u => (val.val[u]!).val) ha' (below 2 (after (m9.land sums1).count ((m11.land sums2).path v)))
    rw [testSegs_congr _ _ _ _ _ (hoF v)] at hts
    refine keyTest_stage t.row _ e _ _ _ fun n hn => ?_
    rw [← getD_map_range4 (testSegsOf _ _ _) [] hn]
    exact congrArg (·.getD n []) hts
  have hlen22 : (segsOf tests).map (·.length) = [22, 22, 22, 22] := by
    rw [segsAt_lengths (hseg 0), testSegs_lengths]
  have g11 := hg11.wires.2
  have l11 := hg11.lists.2
  have g13 := hg13.wires.2
  have l13 := hg13.lists.2
  have hw13 : m13.wires ≤ m.wires + 190 := by
    have : (m11.land sums2).wires = m11.wires := rfl
    have : (m9.land sums1).wires = m9.wires := rfl
    omega
  have hl13 : m13.lists.length ≤ m.lists.length + 190 := by
    have : (m11.land sums2).lists = m11.lists := rfl
    have : (m9.land sums1).lists = m9.lists := rfl
    simp only [*] at g11 l11 g13 l13 ⊢
    omega
  have rr := rr_small
  refine tests_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf hL
    (fun j hj => by subst htask; interval_cases j <;> simp [Task.rounds, halved, joinCount])
    hR2 hn2 ho2 hadd.is (fun hd => by rw [hg13.same.1]; show m11.follows = false; rw [hg11.same.1]; show m9.follows = false; rw [hg9.same.1]; exact hfol hd) hadd.adds.fine hseg hfree2
    hlen22 (by unfold Prog.PreTake; rw [htk13, hdl13, hdealt, htf, rs_eq, key_dealt]; norm_num)
    ⟨by have := hfit.1; omega, by have := hfit.2; omega⟩
    ⟨by rw [hcnt13, hcount, rs_eq]; norm_num, by rw [hprod13, hprod, rs_eq]; norm_num⟩ hA12' ?_
  intro x3 s3 c16 m16 tests1 K' e16 hR3 hn3 ho3 his16 hext3 hfine3 hw3 hleft3 hK3 hfree3 htf3 htt3 hcnt3 hprod3 hwl3 hwr3
    hls3 hpre3 hvp3 hlen3 hval3 hkp3 hdl3 hfl3 hA16
  have hdl16 : m16.dealt = sizesDealt dealt.Sizes.KEY := by rw [hdl3, hdl13, hdealt]
  have htt16 : m16.taken true = 10145 := by rw [htt3, htk13, htt]
  have hoF16 : ∀ v, ∀ u < 2, below 2 (after (m9.land sums1).count (m16.path v)) u = ov u := by
    intro v u hu
    obtain ⟨rest, hrest⟩ := hvp3
    have hlt : (m9.land sums1).count + u < m13.values.length := by
      rw [hv13, hM11c]; simp only [List.length_append, hMl, hsl1, hsl2]; omega
    have e1 : m16.values.getD ((m9.land sums1).count + u) 0 = m13.values.getD ((m9.land sums1).count + u) 0 := by
      rw [← hrest, List.getD_append _ _ _ _ hlt]
    have e2 : m13.values.getD ((m9.land sums1).count + u) 0 = sums2.getD u 0 := by
      rw [hv13, hM11c, List.getD_append_right _ _ _ _ (by simp only [List.length_append, hMl, hsl1]; omega)]
      congr 1; simp only [List.length_append, hMl, hsl1]; omega
    have hlt' : (m9.land sums1).count + u < m16.values.length := by
      rw [← hrest, List.length_append]; omega
    simp only [below, after, if_pos hu, Prog.path]
    rw [if_pos hlt', e1, e2, hovs u hu]
  refine sixteen_meets I line p Rel ridOf taskOf member Flight Out Shown hI nOf hL (by subst htask; simp [Task.rounds])
    hR3 hn3 ho3 his16 (fun hd => by rw [hfl3, hg13.same.1]; show m11.follows = false; rw [hg11.same.1]; show m9.follows = false; rw [hg9.same.1]; exact hfol hd) hfine3 hK3 hfree3 hlen3 hov
    hcls (by unfold Prog.PreTake; rw [htt16, hdl16, key_dealt]; norm_num)
    (fun k hk => by
      rw [add_assoc]
      exact hfine3.unused true _ (by omega) (by rw [hdl16, key_dealt]; simp; omega))
    ⟨by have := hfit.1; omega, by have := hfit.2; omega⟩
    ⟨by rw [hcnt3, hcnt13, hcount, rs_eq]; norm_num, by rw [hprod3, hprod13, hprod, rs_eq]; norm_num⟩ hoF16 hA16 ?_
  intro x4 s4 c' m15 sums4 g bitsF e17 hR4 hn4 ho4 his4 hext4 hg15 htt15 htf15 hcnt15 hprod15 hsl4 hfine4 hmb hhas hform hA17
  have hv15 : m15.values = m16.values := hg15.same.2.2.2.2
  have hl16 : m16.values.length = m16.count := hA16.2.1
  have hlen17 : (m15.land sums4).values.length = m16.count + 2 := by
    show (m15.values ++ sums4).length = _; rw [List.length_append, hv15, hl16, hsl4]
  have hc17 : (m15.land sums4).count = m16.count + 2 := hcnt15
  have hdl17 : (m15.land sums4).dealt = sizesDealt dealt.Sizes.KEY := by
    show m15.dealt = _; rw [hg15.same.2.2.1, hdl16]
  have hclosed : (m15.land sums4).Closed := by
    refine ⟨by rw [hlen17, hc17], ?_⟩
    rw [hdl17]
    funext b
    cases b
    · show m15.taken false = _; rw [htf15, htf3, htk13, htf, rs_eq, key_dealt]; rfl
    · show m15.taken true = _; rw [htt15, htt16, key_dealt]; rfl
  have hprod17 : (m15.land sums4).products = 44305 := by
    show m15.products = _; rw [hprod15, hprod3, hprod13, hprod, rs_eq]
  have hfol17 : i ∈ t.dealers → (m15.land sums4).follows = false := fun hd => by
    show m15.follows = _
    rw [hg15.same.1, hfl3, hg13.same.1]
    show m11.follows = _
    rw [hg11.same.1]
    show m9.follows = _
    rw [hg9.same.1]
    exact hfol hd
  have hE : Ext c c' := hext1.trans (hext2.trans (hadd.ext.trans (hext3.trans hext4)))
  have hcnt16 : m16.count = 47255 := by rw [hcnt3, hcnt13, hcount, rs_eq]
  refine end_meets htask hkept hR4 ho4 (nOf := nOf) hn4 his4 hfine4 hclosed hprod17 hdl17 hfol17 (IsMasked.ext hmt hE) (IsMasked.ext hmh hE)
    (Nb := m16.count) (by rw [htt16] at hmb; exact hmb) (by rw [hlen17]) (by rw [hlen17, hcnt16]; norm_num)
    (fun v k hk => htv _ k hk) (fun v k hk => gmOf_congr (fun j hj => hhv _ j hj) k)
    (fun v k hk => by rw [hform _ k hk, htt16]) hA17

end Refine.MoulinMajorityFull.Key
