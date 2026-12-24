import Gyre.Async.Proof.Keys.LuckDef
import Gyre.Async.Proof.Signing.LuckChk
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Luck Gyre.Async.Hiding Gyre.Async.Base Gyre.Async.Base.Luck
open Gyre.Async.Game (Lies field degree thetaIn zetaIn roundsIn sidOf inField Low sixQ share_theta_in share_first_in share_zeta_in div_le_six)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L]

variable {E : EnvU L} {H : Bytes → Common.Out} {τ τ' : Tb L} {σ : State ℕ (V L)}
theorem core_eq (c : Ctx Fq (V L) ℕ) (w w') : withW (noChk (pr E τ (withW c w))) w' = withW (noChk { c with
    masked := (pr E τ (withW c w)).masked, forms := (pr E τ (withW c w)).forms
    mulMasked := (pr E τ (withW c w)).mulMasked, mulForms := (pr E τ (withW c w)).mulForms }) w' := by
  simp only [withW, noChk, chkSwap, pr, Ctx.withBoxPOn, Ctx.withBoxP]
theorem proved_off (c : Ctx Fq (V L) ℕ) (w w') (h : ∀ s i n y, τ' (.deal s i n y) = τ (.deal s i n y)) :
    withW (noChk (pr E τ' (withW c w))) w' = withW (noChk (pr E τ (withW c c.digestW))) w' := by
  have e1 : (pr E τ' (withW c w)).masked = (pr E τ (withW c c.digestW)).masked := by
    rw [proved_masked, proved_masked, claims_withW, claims_withW]
    funext s i prev N ro
    simp only [Whole.dealMasked, Whole.dealW, box, box₂, Plan.boxP, h]
  have e2 : (pr E τ' (withW c w)).forms = (pr E τ (withW c c.digestW)).forms := by
    funext s i prev N ro ms e
    rw [proved_forms, proved_forms, claims_withW, claims_withW]
    simp only [Whole.dealForms, Whole.dealW, Whole.half, box, box₂, Plan.boxP, withW, h]
  have e3 : (pr E τ' (withW c w)).mulMasked = (pr E τ (withW c c.digestW)).mulMasked := by
    simp only [withW, pr, Ctx.withBoxPOn, Ctx.withBoxP]
    rfl
  have e4 : (pr E τ' (withW c w)).mulForms = (pr E τ (withW c c.digestW)).mulForms := by
    simp only [withW, pr, Ctx.withBoxPOn, Ctx.withBoxP]
    rfl
  rw [core_eq, core_eq c c.digestW, e1, e2, e3, e4]
theorem inner_off (h : ∀ s b i l k u, τ' (.stream s b i l k u) = τ (.stream s b i l k u))
    (h' : ∀ s b i l, τ' (.offset s b i l) = τ (.offset s b i l)) (hd : ∀ s i n y, τ' (.deal s i n y) = τ (.deal s i n y)) :
    inner E H τ' = withW (inner E H τ) (inner E H τ').digestW := by
  simp only [withW, inner, bare, inner₃, Setup.bare, h, h', hd]
theorem core_off {cls : Place (V L) → Prop} (h : OffBy cls τ τ') (hc : ∀ y, cls y → isG y ∨ isK y) (w) :
    withW (noChk (cx E H τ')) w = withW (noChk (cx E H τ)) w := by
  have e : ∀ y, ¬ isG y → ¬ isK y → τ' y = τ y := fun y h1 h2 => h y fun hy => (hc y hy).elim h1 h2
  rw [cx_eq, cx_eq, inner_off (fun _ _ _ _ _ _ => e _ id id) (fun _ _ _ _ => e _ id id) fun _ _ _ _ => e _ id id]
  exact proved_off _ _ _ fun _ _ _ _ => e _ id id
theorem cx_digestW (dg : Digest ℕ (V L)) (v : ℕ) :
    (cx E H τ).digestW dg v = algebraMap L _ (digestWeight 28 (thetaOf 28 (τ (.kings dg))) v) := by
  rw [cx_eq, proved_digestW]
  simp only [inner, bare, inner₃, Setup.bare, Whole.bitProd, digestWeight, thetaOf, diag, map_prod, apply_ite (algebraMap L (V L)), map_one]
  exact (Fin.prod_univ_eq_prod_range (fun b => if v.testBit b then algebraMap L (V L) (nth (τ (.kings dg)) b) else 1) 28).symm
theorem cx_digestIn (hτ : Lies sidOf τ) (dg : Digest ℕ (V L)) (v : ℕ) : (cx E H τ).digestW dg v =
    algebraMap (field L (degree dg.sid.committee)) _ (digestWeight 28 (thetaIn _ 28 (τ (.kings dg))) v) := by
  rw [cx_eq, proved_digestW]
  have e : ∀ b, diag (nth (τ (.kings dg)) b) = algebraMap (field L (degree dg.sid.committee)) (V L) (nth (down _ (τ (.kings dg))) b) :=
    hτ.theta (.kings dg)
  simp only [inner, bare, inner₃, Setup.bare, Whole.bitProd, digestWeight, thetaOf, e, map_prod,
    apply_ite (algebraMap (field L (degree dg.sid.committee)) (V L)), map_one]
  exact (Fin.prod_univ_eq_prod_range (fun b => if v.testBit b then
    algebraMap (field L (degree dg.sid.committee)) (V L) (nth (down _ (τ (.kings dg))) b) else 1) 28).symm
theorem noChk_off (h : OffBy isK τ τ') : noChk (cx E H τ') = noChk (cx E H τ) := by
  have e : (cx E H τ').digestW = (cx E H τ).digestW := by
    funext dg v
    rw [cx_digestW, cx_digestW, h _ id]
  rw [noChk_withW, noChk_withW (cx E H τ), e]
  exact core_off h (fun _ => Or.inr) _
theorem proved_circ (c : Ctx Fq (V L) ℕ) : (noChk (pr E τ c)).circ = c.circ ∧ (noChk (pr E τ c)).I = c.I := by
  simp only [noChk, chkSwap, pr, Ctx.withBoxPOn, Ctx.withBoxP, and_self]
theorem cx_circ : (noChk (cx E H τ)).circ = E.p.circuit E.u H ∧ (noChk (cx E H τ)).I = nodes := proved_circ _
theorem cx_pre : PreReadsPre (noChk (cx E H τ)) := fun s η k r hr => by
  rw [cx_circ.1] at hr
  exact reads_pre _ _ hr
theorem cx_half : 2 * Whole.half (noChk (cx E H τ)) = 1 := Whole.two_half _ (by rw [cx_circ.2]; decide)
theorem cx_prods (s η vals k) : ((noChk (cx E H τ)).circ.prods s η vals k).length ≤ E.p.counts.len s (E.p.counts.tau s η) k := by
  rw [cx_circ.1]
  exact prods_le ..
theorem len_le (_hE : E.Fit) (hσ : Ins E H τ σ) {s} (hs : σ.Joined s) (η k) : E.p.counts.len s (E.p.counts.tau s η) k ≤ 2 ^ 28 := by
  exact ((hσ.sizes s hs).1.len η k).trans (by norm_num)

variable [Fintype L]
def badG (E : EnvU L) (H : Bytes → Common.Out) (τ : Tb L) : Place (V L) → Set (V L)
  | .kings dg => {a | (dg.sums.length ≤ 2 ^ 28 ∧ Low E.p.eps dg.sid) ∧
      (withDigest (noChk (cx E H τ)) 28 (thetaIn (degree dg.sid.committee) 28 a)).LuckySums dg}
  | _ => ∅
def mK (E : EnvU L) (s : Sid ℕ (V L)) (η : Shape) (st : Step) : ℕ :=
  Plan.lg (E.p.counts.len s (E.p.counts.tau s η) (Plan.preNo st))
def badOn (E : EnvU L) (c : Ctx Fq (V L) ℕ) (τ : Tb L) : Place (V L) → Set (V L)
  | .check s st j last ⟨some dg, _, ts, v⟩ => let η := Chk.η c s dg; let m := mK E s η st
    let mk := Plan.maskWire E.p.counts s [η] (Plan.preNo st) 1 j
    let e := degree s.committee; let r := roundsIn e τ (fun w => .check s st j false ⟨some dg, [], ts, w⟩) v m
    {a | Low E.p.eps s ∧ if last then Own.End c s st j dg (ts.headD 0) mk v r (zetaIn e a)
      else ∃ k : Fin m, v.length = 2 * k.1 + 2 ∧ Own.Round c s st j dg (ts.headD 0) mk v r k (down e a 0)}
  | _ => ∅
def badK (E : EnvU L) (H : Bytes → Common.Out) (τ : Tb L) : Place (V L) → Set (V L) := badOn E (noChk (cx E H τ)) τ

theorem badG_loc (h : OffBy isG τ τ') (y : Place (V L)) : badG E H τ' y = badG E H τ y := by
  cases y with
  | kings dg =>
    have e : ∀ θ : Fin 28 → field L (degree dg.sid.committee),
        withDigest (noChk (cx E H τ')) 28 θ = withDigest (noChk (cx E H τ)) 28 θ := fun θ => by
      rw [show withDigest (noChk (cx E H τ')) 28 θ = withDigest (withW (noChk (cx E H τ')) 0) 28 θ from rfl,
        core_off h fun _ => Or.inl]
      rfl
    simp only [badG, e]
  | _ => rfl
theorem badG_drop (y : Place (V L)) (a : V L) (h : drop (degree (sidOf y).committee) a ∈ badG E H τ y) : a ∈ badG E H τ y := by
  cases y with
  | kings dg => simpa only [badG, sidOf, Set.mem_ofPred_eq, thetaIn, down_drop] using h
  | _ => exact h
theorem badK_drop (y : Place (V L)) (a : V L) (h : drop (degree (sidOf y).committee) a ∈ badK E H τ y) : a ∈ badK E H τ y := by
  rcases y with _ | _ | _ | ⟨s, st, j, last, _ | dg, hs, ts, v⟩ | _ | _
  all_goals simp only [badK, badOn, sidOf, Set.mem_ofPred_eq, zetaIn, down_drop, Set.mem_empty_iff_false] at h ⊢
  exact h
theorem badG_share (_hE : E.Fit) (y : Place (V L)) :
    (uY (V L)).toOuterMeasure (badG E H τ y) ≤ (28 * E.p.eps : ℕ) / sixQ := by
  cases y with
  | kings dg =>
    by_cases hl : dg.sums.length ≤ 2 ^ 28 ∧ Low E.p.eps dg.sid
    · simp only [badG, hl, true_and]
      exact (share_theta_in (by norm_num) (fun θ => (withDigest (noChk (cx E H τ)) 28 θ).LuckySums dg)
        (luckySums_share (L := field L (degree dg.sid.committee)) (noChk (cx E H τ)) cx_pre 28 dg hl.1)).trans (hl.2.div E.p E.dims le_rfl)
    · simp only [badG, hl, false_and, Set.ofPred_false, MeasureTheory.measure_empty, zero_le]
  | _ => simp [badG]
theorem sums_in {c : Ctx Fq (V L) ℕ} {dg : Digest ℕ (V L)} {e : ℕ} {θ : Fin 28 → field L e}
    (hw : ∀ v, c.digestW dg v = algebraMap (field L e) _ (digestWeight 28 θ v)) (h : c.LuckySums dg) :
    (withDigest (noChk c) 28 θ).LuckySums dg := Own.luckySums_dig (c := noChk c) hw h
theorem last_G (hE : E.Fit) (hσ : Ins E H τ σ) {dg} (h : σ.Had (.tookSums dg)) (hl : (cx E H τ).LuckySums dg) :
    τ (.kings dg) ∈ badG E H τ (.kings dg) := by
  have hj := Own.took_joined (s := dg.sid) σ hσ.reach _ h (Or.inl ⟨_, rfl⟩) rfl
  obtain ⟨-, η, vals, k, e⟩ := sums_noChk (cx_digestW dg) hl
  exact ⟨⟨e ▸ (cx_prods ..).trans (len_le hE hσ hj _ _), hσ.low hj⟩, sums_in (cx_digestIn hσ.lies dg) hl⟩
theorem badK_loc (h : OffBy isK τ τ') (y : Place (V L)) (hp : ∀ z ∈ preK y, τ' z = τ z) :
    badK E H τ' y = badK E H τ y := by
  rw [badK, badK, noChk_off h]
  rcases y with _ | _ | _ | ⟨s, st, j, last, _ | dg, hs, ts, v⟩ | _ | _
  any_goals rfl
  have e : roundsIn (degree s.committee) τ' (fun w => .check s st j false ⟨some dg, [], ts, w⟩) v =
      roundsIn _ τ (fun w => .check s st j false ⟨some dg, [], ts, w⟩) v := by
    funext m b
    unfold roundsIn
    split_ifs with hb
    · rw [hp _ (List.mem_map.2 ⟨b.1, List.mem_range.2 (by dsimp only; omega), rfl⟩)]
    · rfl
  simp only [badOn, e]
theorem badOn_share {c : Ctx Fq (V L) ℕ} (hR : PreReadsPre c) (h2 : 2 * Whole.half c = 1) (y : Place (V L)) :
    (uY (V L)).toOuterMeasure (badOn E c τ y) ≤ (4 * E.p.eps : ℕ) / sixQ := by
  rcases y with _ | _ | _ | ⟨s, st, j, last, _ | dg, hs, ts, v⟩ | _ | _
  all_goals simp only [badOn, MeasureTheory.measure_empty, zero_le]
  by_cases hP : Low E.p.eps s
  swap
  · simp only [hP, false_and, Set.ofPred_false, MeasureTheory.measure_empty, zero_le]
  simp only [hP, true_and]
  generalize roundsIn _ τ _ v _ = r
  generalize Plan.maskWire E.p.counts s _ _ 1 j = mk
  cases last with
  | true =>
    simp only [if_true]
    refine (share_zeta_in (k := 3) _ ((Nat.mul_le_mul_right _
      (Own.end_card s st j dg (ts.headD 0) mk v r hR h2)).trans ?_)).trans (hP.div E.p E.dims le_rfl)
    have := three_le_card (L := field L (degree s.committee))
    omega
  | false =>
    simp only [Bool.false_eq_true, if_false]
    by_cases hk : ∃ k : Fin (mK E s (Chk.η c s dg) st), v.length = 2 * k.1 + 2
    · obtain ⟨k, hk⟩ := hk
      refine le_trans (MeasureTheory.measure_mono fun a ha => ?_)
        ((share_first_in (k := 2) (Own.Round c s st j dg (ts.headD 0) mk v r k)
          (Own.round_card s st j dg (ts.headD 0) mk v r hR h2 k)).trans (hP.div E.p E.dims (by norm_num)))
      obtain ⟨k', h1, h2⟩ := ha
      obtain rfl : k' = k := Fin.ext (by omega)
      exact h2
    · refine le_trans (MeasureTheory.measure_mono (t := ∅) fun a ha => (hk (Exists.imp (fun _ e => e.1) ha)).elim) ?_
      simp only [MeasureTheory.measure_empty, zero_le]
theorem badK_share (_hE : E.Fit) (y : Place (V L)) :
    (uY (V L)).toOuterMeasure (badK E H τ y) ≤ (4 * E.p.eps : ℕ) / sixQ := badOn_share cx_pre cx_half y
theorem chkFormsP_noChk (c : Ctx Fq (V L) ℕ) (B) : Whole.chkFormsP c B = Whole.chkFormsP (noChk (pr E τ c)) B := by
  simp only [noChk, chkSwap, pr, Ctx.withBoxPOn, Ctx.withBoxP]
  rfl
theorem box_rounds (c : Ctx Fq (V L) ℕ) (s η st) : (box E τ c).rounds s [η] st 1 = mK E s η st := rfl
theorem cx_chkForms (s η pub st j pf e) : (cx E H τ).chkForms s η pub st j pf e =
    if pf.masked.length = 2 * mK E s η st + 2 then
      Whole.chkFormsP (noChk (cx E H τ)) (box E τ (inner E H τ)) s η pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩ := by
  rw [cx_eq, proved_chkForms, box_rounds, chkFormsP_noChk (E := E) (τ := τ)]
theorem lucky_badOn {c c₀ : Ctx Fq (V L) ℕ} {s st j dg hs ts v} (hτ : Lies sidOf τ) (h6 : Low E.p.eps s)
    (hf : ∀ η pub pf e, c.chkForms s η pub st j pf e = if pf.masked.length = 2 * mK E s η st + 2 then
      Whole.chkFormsP (noChk c) (box E τ c₀) s η pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩)
    (hp : ∀ η vals k, ((noChk c).circ.prods s η vals k).length ≤ E.p.counts.len s (E.p.counts.tau s η) k)
    (hm : mK E s (Chk.η (noChk c) s dg) st ≤ 28) (hl : c.LuckyCheck s st j ⟨some dg, hs, ts, v⟩) :
    let y := topK (s, st, j, some dg, ts, v)
    ∃ z ∈ preK y ++ [y], τ z ∈ badOn E (noChk c) τ z := by
  have hv : v.length = 2 * mK E s (Chk.η (noChk c) s dg) st + 2 := by
    by_contra hv
    obtain ⟨dg', vals, e, -, -, -, -, hmeet, -⟩ := hl
    cases e
    simp only [Ctx.endsOn, if_true, Ctx.chkEnds] at hmeet
    have hv' : ¬ v.length = 2 * mK E s (c.shape .none s 1 dg.deal) st + 2 := hv
    rw [shapeOn_one, endsMeet_range, hf, hf, hf] at hmeet
    simp [Form.ev, hv'] at hmeet
  let rp : List (V L) → Place (V L) := fun w => .check s st j false ⟨some dg, [], ts, w⟩
  have hy : topK (s, st, j, some dg, ts, v) = .check s st j true ⟨some dg, [], ts, v⟩ := if_pos (by omega)
  rw [hy]
  refine (Own.lucky_calls (c := noChk c) (m := mK E s (Chk.η (noChk c) s dg) st) (r := roundsIn (degree s.committee) τ rp v _)
    (mk := Plan.maskWire E.p.counts s [Chk.η (noChk c) s dg] (Plan.preNo st) 1 j)
    (ζ := zetaIn _ (τ (.check s st j true ⟨some dg, [], ts, v⟩))) (swap_noChk c)
    (fun vals k e => by subst e; exact (hp ..).trans (Plan.le_two_pow_lg _)) (fun vals e y => ?_) hl).elim
      (fun ⟨k, hk⟩ => ?_) fun hk => ?_
  rotate_left
  · have hlen : (v.take (2 * k.1 + 2)).length = 2 * k.1 + 2 := by rw [List.length_take]; omega
    refine ⟨rp (v.take (2 * k.1 + 2)), List.mem_append_left _
      (List.mem_map.2 ⟨k.1, List.mem_range.2 (by dsimp only; omega), rfl⟩), ?_⟩
    simp only [rp, badOn, Set.mem_ofPred_eq, Bool.false_eq_true, if_false]
    refine ⟨h6, k, hlen, ?_⟩
    rw [show roundsIn _ τ rp v _ k = down _ (τ (rp (v.take (2 * k.1 + 2)))) 0 from if_pos (by omega)] at hk
    refine hk.reads (fun b hb => ?_) fun n hn => ?_
    · unfold roundsIn
      rw [if_pos (by omega), if_pos (by omega), List.take_take, min_eq_left (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hn]
  · refine ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
    simp only [badOn, Set.mem_ofPred_eq, if_true]
    exact ⟨h6, hk⟩
  · have hts : ts.getD 0 0 = ts.headD 0 := by cases ts <;> rfl
    have hr : Whole.Chain.chal (m := mK E s (Chk.η (noChk c) s dg) st) (fun w => diag (τ (rp w) 0)) v =
        Luck.lift (roundsIn (degree s.committee) τ rp v _) := funext fun b => by
      unfold Luck.lift roundsIn
      rw [if_pos (by omega)]
      exact hτ.first (rp _)
    have hz : diag (zetaOf (τ (.check s st j true ⟨some dg, [], ts, v⟩))) = algebraMap (field L (degree s.committee)) (V L)
        (zetaIn _ (τ (.check s st j true ⟨some dg, [], ts, v⟩))) := hτ.zeta (.check s st j true ⟨some dg, [], ts, v⟩)
    rw [hf, if_pos hv, Whole.chkFormsP, Whole.chainForm_ev, ← hr, ← hz]
    simp only [hts]
    rfl
theorem last_K (hE : E.Fit) (hσ : Ins E H τ σ) {s st j pf} (h : σ.Had (.tookCheck s st j pf))
    (hl : (cx E H τ).LuckyCheck s st j pf) : let y := topK (s, st, j, pf.dg, pf.ts, pf.masked)
    ∃ z ∈ preK y ++ [y], τ z ∈ badK E H τ z := by
  have hj := Own.took_joined (s := s) σ hσ.reach _ h (Or.inr ⟨_, _, _, rfl⟩) rfl
  obtain ⟨dg, hs, ts, v⟩ := pf
  obtain ⟨dg, rfl⟩ : ∃ d, dg = some d := hl.imp fun _ ⟨_, e, _⟩ => e
  exact lucky_badOn hσ.lies (hσ.low hj) (fun η pub => cx_chkForms s η pub st j) (cx_prods s) (lg_le (len_le hE hσ hj _ _)) hl
end Gyre.Async.Coupling.Luck
