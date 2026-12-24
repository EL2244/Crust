import Gyre.Async.Proof.Fallback.LuckVec
import Gyre.Async.Proof.Fallback.LuckVecKeygen
import Gyre.Async.Proof.Keys.LuckField
import Gyre.Async.Proof.Keys.LuckSize
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Luck Gyre.Async.Hiding Gyre.Async.Base Gyre.Async.Base.Luck
open Gyre.Async.Game (Lies field degree thetaIn zetaIn roundsIn sidOf inField Low sixQ share_theta_in share_first_in share_zeta_in div_le_six)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L]

variable (p : Game.Setup L) (c : Ctx Fq (V L) ℕ) (υ : Ub L)
def mM (s : Sid ℕ (V L)) (ys : List Shape) (st : Step) : ℕ :=
  Plan.lg (p.counts.cols s (p.counts.tau s (.first ys)) (Plan.preNo st)) + Plan.lg (s.f + 1)
def badM (e : ℕ) : MulCall (V L) → Set (V L) := fun ⟨s, ds, st, j, n, _, hs, ts, v⟩ =>
  let ys := c.shapes .none s ds; let m := mM p s ys st; let mk := Plan.maskWire p.counts s ys (Plan.preNo st) 2 j
  let w := weightOf (υ (callM s ds st j hs [] [] 0))
  let ω := Whole.bitProd (s.f + 1) fun b => diag (nth (υ (callM s ds st j hs ts [] 1)) b)
  let d := degree s.committee; let r := roundsIn d υ (callM s ds st j hs ts · 2) v m
  {a | (28 * s.m * q ^ (16 - d) ≤ e ∧ Low e s) ∧ if n = 0 then Mul.King (n := 27) c s ds st j hs (thetaIn d 28 a)
    else if n = 1 then s.f + 1 ≤ 2 ^ 6 ∧ Mul.Omega c s ds st j w ts (thetaIn d 6 a)
    else if n = 2 then ∃ k : Fin m, v.length = 2 * k.1 + 2 ∧ Mul.Round c s ds st j w ω ts mk v r k (down d a 0)
    else Mul.End c s ds st j w ω ts mk v r (zetaIn d a)}

variable {p c υ} {υ' : Ub L} {e : ℕ}
theorem badM_loc (y : MulCall (V L)) (hp : ∀ z ∈ preM y, υ' z = υ z) : badM p c υ' e y = badM p c υ e y := by
  obtain ⟨s, ds, st, j, n, dg, hs, ts, v⟩ := y
  by_cases h0 : n = 0
  · simp only [badM, h0, if_true]
  have e0 := hp (callM s ds st j hs [] [] 0) (by simp [preM, h0])
  by_cases h1 : n = 1
  · simp only [badM, h1, e0, if_true, one_ne_zero, if_false]
  have e1 := hp (callM s ds st j hs ts [] 1) (by simp [preM, h0, h1])
  have e2 : roundsIn (degree s.committee) υ' (callM s ds st j hs ts · 2) v = roundsIn _ υ (callM s ds st j hs ts · 2) v := by
    funext m b
    unfold roundsIn
    split_ifs with hb
    · rw [hp _ (by
        simp only [preM, h0, h1, if_false]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.2 ⟨b.1, List.mem_range.2 (by omega), rfl⟩)))]
    · rfl
  simp only [badM, e0, e1, e2]

theorem badM_drop (y : MulCall (V L)) (a : V L) (h : drop (degree y.s.committee) a ∈ badM p c υ e y) : a ∈ badM p c υ e y := by
  obtain ⟨s, ds, st, j, n, dg, hs, ts, v⟩ := y
  simpa only [badM, Set.mem_ofPred_eq, thetaIn, zetaIn, down_drop] using h

variable [Fintype L]
theorem badM_share (hd : p.Dims) (hR : PreReadsPre c) (h2 : 2 * Whole.half c = 1) (y : MulCall (V L)) :
    (uY (V L)).toOuterMeasure (badM p c υ e y) ≤ (6 * e : ℕ) / sixQ := by
  obtain ⟨s, ds, st, j, n, dg, hs, ts, v⟩ := y
  simp only [badM]
  by_cases hP : 28 * s.m * q ^ (16 - degree s.committee) ≤ e ∧ Low e s
  swap
  · simp only [hP, false_and, Set.ofPred_false, MeasureTheory.measure_empty, zero_le]
  simp only [hP, true_and]
  generalize roundsIn _ υ _ v _ = r
  generalize Plan.maskWire p.counts s _ _ 2 j = mk
  generalize weightOf (υ _) = w
  generalize Whole.bitProd (A := V L) (s.f + 1) _ = ω
  by_cases h0 : n = 0
  · simp only [h0, if_true]
    refine (share_theta_in (k := 28 * s.m) (by norm_num) (Mul.King (n := 27) c s ds st j hs) ?_).trans
      (div_le_six p hd (Nat.mul_le_mul_left 6 hP.1))
    refine le_trans (by convert Mul.king_card (L := field L (degree s.committee)) s ds st j hR 27 hs) ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases h1 : n = 1
  · by_cases hf : s.f + 1 ≤ 2 ^ 6
    · simp only [h1, hf, if_true, true_and, one_ne_zero, if_false]
      exact (share_theta_in (by norm_num) (Mul.Omega c s ds st j w ts)
        (by convert Mul.omega_card (L := field L (degree s.committee)) s ds st j w ts hR hf)).trans (hP.2.div p hd le_rfl)
    · simp only [h1, hf, if_true, false_and, one_ne_zero, if_false, Set.ofPred_false, MeasureTheory.measure_empty, zero_le]
  simp only [h0, h1, if_false]
  by_cases h3 : n = 2
  · simp only [h3, if_true]
    by_cases hk : ∃ k : Fin (mM p s (c.shapes .none s ds) st), v.length = 2 * k.1 + 2
    · obtain ⟨k, hk⟩ := hk
      refine le_trans (MeasureTheory.measure_mono fun a ha => ?_)
        ((share_first_in (k := 2) (Mul.Round c s ds st j w ω ts mk v r k)
          (by convert Mul.round_card s ds st j w ω ts mk v r hR h2 k)).trans (hP.2.div p hd (by norm_num)))
      obtain ⟨k', h1, h2⟩ := ha
      obtain rfl : k' = k := Fin.ext (by omega)
      exact h2
    · refine le_trans (MeasureTheory.measure_mono (t := ∅) fun a ha => (hk (Exists.imp (fun _ e => e.1) ha)).elim) ?_
      simp only [MeasureTheory.measure_empty, zero_le]
  · simp only [h3, if_false]
    refine (share_zeta_in (k := 3) _ ((Nat.mul_le_mul_right _
      (by convert Mul.end_card s ds st j w ω ts mk v r hR h2)).trans ?_)).trans (hP.2.div p hd (by norm_num))
    have := three_le_card (L := field L (degree s.committee))
    omega

omit [Fintype L] in
theorem weightOf_in (hυ : Lies (·.s) υ) (y : MulCall (V L)) : weightOf (υ y) =
    fun u => algebraMap (field L (degree y.s.committee)) (V L) (textWeight 27 (thetaIn _ 28 (υ y)) u) := by
  funext u
  rw [← weight_eq]
  simp only [textWeight, thetaOf, Whole.bitProd, map_mul, map_prod, apply_ite (algebraMap (field L (degree y.s.committee)) (V L)),
    map_one, hυ.theta y]
  exact congrArg _ (Fin.prod_univ_eq_prod_range (fun b => if u.testBit b then
    algebraMap (field L (degree y.s.committee)) (V L) (nth (down _ (υ y)) b) else 1) 27).symm
theorem lucky_badM {W l} {B : Whole.BoxP (V L) ℕ} {s ds st j k pf xs} (hk : k ∈ s.members) (hR : Ranges p s)
    (hυ : Lies (·.s) υ) (he : 28 * s.m * q ^ (16 - degree s.committee) ≤ e ∧ Low e s) (hW : W s ds st j pf.hashes = weightOf (υ (callM s ds st j pf.hashes [] [] 0)))
    (hf : ∀ ys pub, l.2 s ys pub st j pf = if pf.masked.length = 2 * mM p s ys st + 2 then
      Whole.mulFormsP (Vec.setMul c W l) B s ys pub st j pf else fun e => ⟨0, if e = 2 then 1 else 0⟩)
    (hm : ∀ ys, B.rounds s ys st 2 = mM p s ys st)
    (hmk : ∀ ys, B.mask s ys st 2 j = Plan.maskWire p.counts s ys (Plan.preNo st) 2 j)
    (hθ : ∀ ys vals, B.mulTheta s ys (Mul.pub ds vals) st j pf.hashes pf.ts =
      fun b => diag (nth (υ (callM s ds st j pf.hashes pf.ts [] 1)) b))
    (hc : ∀ ys vals, B.mulCalls s ys (Mul.pub ds vals) st j pf.hashes pf.ts =
      chain fun last v => υ (callM s ds st j pf.hashes pf.ts v (if last then 3 else 2)))
    (hp : ∀ η vals i, (c.circ.prods s η vals i).length ≤ p.counts.len s (p.counts.tau s η) i)
    (hl : (Vec.setMul c W l).LuckyVec s st j k ds pf xs) : let y := callM s ds st j pf.hashes pf.ts pf.masked 3
    isM y ∧ ∃ z ∈ preM y ++ [y], υ z ∈ badM p c υ e z := by
  obtain ⟨dg, hs, ts, v⟩ := pf
  have hv : v.length = 2 * mM p s (c.shapes .none s ds) st + 2 := by
    by_contra hv
    obtain ⟨vals, -, -, hmeet, -⟩ := hl
    simp only [Ctx.endsOn, Ctx.endVals, show (2 : ℕ) ≠ 1 by decide, if_false] at hmeet
    have e := hf (c.shapes .none s ds) ⟨ds, [], none, vals⟩
    rw [if_neg hv] at e
    rw [endsMeet_range, show (Vec.setMul c W l).mulForms s ((Vec.setMul c W l).shapes .none s ds) ⟨ds, [], none, vals⟩ st j
      ⟨dg, hs, ts, v⟩ = _ from e] at hmeet
    simp [Form.ev] at hmeet
  have h28 : mM p s (c.shapes .none s ds) st ≤ 28 := hR.cM (hR.len ..)
  have hf6 : s.f + 1 ≤ 2 ^ 6 := by have := hR.f_le; omega
  refine ⟨by show v.length ≤ 58; omega, ?_⟩
  let rp (w : List (V L)) := callM s ds st j hs ts w 2
  have hr : Whole.Chain.chal (m := mM p s (c.shapes .none s ds) st) (fun w => diag (υ (rp w) 0)) v =
      Luck.lift (roundsIn (degree s.committee) υ rp v _) := funext fun b => by
    unfold Luck.lift roundsIn
    rw [if_pos (by omega)]
    exact hυ.first (rp _)
  have hcol : ∀ vals, c.MulTrue s (ds.headD []) st vals → (Mul.cols c s ds st j vals).length ≤ 2 ^ 27 := fun vals hT => by
    obtain ⟨i, rfl⟩ := pre_of_mul _ hT.2.2
    rw [Mul.cols, Ctx.colsOn, Whole.mulCols_len]
    have h1 : (c.stepVals .none s (Mul.pub ds vals) (.pre i) (c.truePt s j)).length ≤ 64 * 88901 ∨ ds = [] := by
      cases ds with
      | nil => exact .inr rfl
      | cons D ds =>
        refine .inl ((Whole.preVals_length c s _ vals i _ hT.2.2).le.trans ((hp ..).trans (hR.len _ i)))
    obtain h1 | rfl := h1
    · have := hR.f_le
      exact (Nat.div_le_self _ _).trans (by omega)
    · obtain ⟨_, -, hrd, -⟩ := hl
      have h3 : 0 = if c.circ.rows s [] = 0 then 2 else 3 := of_decide_eq_true hrd
      split_ifs at h3
  have hw := weightOf_in hυ (callM s ds st j hs [] [] 0)
  rcases Mul.lucky_calls (c := c) (B := B) (n := 27) (χ := thetaIn (degree s.committee) 28 (υ (callM s ds st j hs [] [] 0)))
    (ρ := thetaIn _ 6 (υ (callM s ds st j hs ts [] 1))) (ζ := zetaIn _ (υ (callM s ds st j hs ts v 3)))
    (r := roundsIn _ υ rp v _) hk hf6 (hW.trans hw) (fun vals => by rw [hf, if_pos hv]) (hm _) (hmk _) (hθ _)
    (fun b => hυ.theta (callM s ds st j hs ts [] 1) b)
    (fun vals => by rw [hc]; exact hr) (fun vals => by rw [hc]; exact hυ.zeta (callM s ds st j hs ts v 3))
    (fun vals i e => by subst e; exact (hp ..).trans (p.counts.len_le_cM ..)) hcol hl with h | h | ⟨b, h⟩ | h
  · exact ⟨callM s ds st j hs [] [] 0, by simp [preM], by simp only [badM, Set.mem_ofPred_eq, if_true]; exact ⟨he, h⟩⟩
  · refine ⟨callM s ds st j hs ts [] 1, by simp [preM], ?_⟩
    simp only [badM, Set.mem_ofPred_eq, if_true, one_ne_zero, if_false, hw]
    exact ⟨he, hf6, h⟩
  · have hlen : (v.take (2 * b.1 + 2)).length = 2 * b.1 + 2 := by rw [List.length_take]; omega
    refine ⟨rp (v.take (2 * b.1 + 2)), List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨b.1, List.mem_range.2 (by dsimp only; omega), rfl⟩))), ?_⟩
    simp only [rp, badM, Set.mem_ofPred_eq, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, hw]
    refine ⟨he, b, hlen, ?_⟩
    rw [show roundsIn _ υ rp v _ b = down _ (υ (rp (v.take (2 * b.1 + 2)))) 0 from if_pos (by omega)] at h
    refine h.reads (fun b' hb => ?_) fun n hn => ?_
    · unfold roundsIn
      rw [if_pos (by omega), if_pos (by omega), List.take_take, min_eq_left (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hn]
  · refine ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
    simp only [badM, Set.mem_ofPred_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, show (3 : ℕ) ≠ 2 by decide, hw]
    exact ⟨he, h⟩

section Proved
omit [Fintype L]
variable (p c υ) (τ : Tb L)
def box₂ (p : Game.Setup L) (_c : Ctx Fq (V L) ℕ) (υ : Ub L) (τ : Tb L) : Whole.BoxP (V L) ℕ := Plan.boxP p.counts
  { dealRounds := rounds, rounds := 0, mask := fun _ _ _ _ _ _ => .key 0
    dealTheta := fun s i prev N ro b => diag (nth (τ (zD s i prev N ro)) b)
    dealCalls := fun s i prev N ro => chain fun last v => τ (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)
    chkCalls := fun s _ _ st j dg ts => chain fun last v => τ (.check s st j last ⟨dg, [], ts, v⟩)
    mulTheta := fun s _ pub st j hs ts b => diag (nth (υ (callM s pub.deals st j (p.veiled s j hs) ts [] 1)) b)
    mulCalls := fun s _ pub st j hs ts => chain fun last v =>
      υ (callM s pub.deals st j (p.veiled s j hs) ts v (if last then 3 else 2)) }
def inner₃ : Ctx Fq (V L) ℕ :=
  let ask s ds st j n hs ts v := υ ⟨s, ds, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩
  { c with
    dealTag := p.tag
    weight := fun s ds st j hs u => let θ b := diag (nth (ask s ds st j 0 hs [] []) b); θ 27 * Whole.bitProd 27 θ u }
def tested (d : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  let c' := d.withBoxPOn (box₂ p d υ τ) (claims d)
  { c' with
    forms := fun s i prev N ro ms e => if ms.length = masks s prev - 2 then c'.forms s i prev N ro ms e
      else ⟨0, if e = 2 then 1 else 0⟩
    chkForms := fun s η pub st j pf e => if pf.masked.length = 2 * (box₂ p d υ τ).rounds s [η] st 1 + 2 then
      c'.chkForms s η pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩
    mulForms := fun s ys pub st j pf e => if pf.masked.length = 2 * (box₂ p d υ τ).rounds s ys st 2 + 2 then
      c'.mulForms s ys pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩ }
def proved₃ (τ : Tb L) (υ : Ub L) (c : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ := tested p υ τ (inner₃ p c υ)
def noMul : Ctx Fq (V L) ℕ := Vec.setMul (proved₃ p τ 0 c) 0 (fun _ _ _ _ _ _ _ _ => [], fun _ _ _ _ _ _ _ => ⟨0, 0⟩)
theorem proved_set : proved₃ p τ υ c = Vec.setMul (noMul p c τ) (proved₃ p τ υ c).weight
    ((proved₃ p τ υ c).mulMasked, (proved₃ p τ υ c).mulForms) := rfl
theorem proved_weight (s ds st j hs) :
    (proved₃ p τ υ c).weight s ds st j hs = weightOf (υ (callM s ds st j (p.veiled s j hs) [] [] 0)) :=
  funext (weight_eq _)
theorem proved_mulForms (s ys pub st j pf) : (proved₃ p τ υ c).mulForms s ys pub st j pf =
    if pf.masked.length = 2 * mM p s ys st + 2 then Whole.mulFormsP (proved₃ p τ υ c) (box₂ p c υ τ) s ys pub st j pf
    else fun e => ⟨0, if e = 2 then 1 else 0⟩ := by
  funext e
  rw [ite_apply]
  rfl
theorem proved_mulMasked : (proved₃ p τ υ c).mulMasked = Whole.mulMaskedP (proved₃ p τ υ c) (box₂ p c υ τ) := rfl
theorem noMul_circ : (noMul p c τ).circ = c.circ ∧ (noMul p c τ).I = c.I := ⟨rfl, rfl⟩
end Proved

theorem last_M {τ : Tb L} {u H} (hc : c.circ = p.circuit u H) {s ds st j i pf xs} (hi : i ∈ s.members)
    (hR : Ranges p s) (hυ : Lies (·.s) υ) (he : 28 * s.m * q ^ (16 - degree s.committee) ≤ e ∧ Low e s) (hj : ¬ p.pair s j j) (hl : (proved₃ p τ υ c).LuckyVec s st j i ds pf xs) :
    let y := callM s ds st j pf.hashes pf.ts pf.masked 3
    isM y ∧ ∃ z ∈ preM y ++ [y], υ z ∈ badM p (noMul p c τ) υ e z := by
  rw [proved_set] at hl
  refine lucky_badM (B := box₂ p c υ τ) hi hR hυ he ?_ (fun ys pub => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ _ => ?_)
    (fun _ _ => ?_) (fun η vals i => ?_) hl
  · rw [proved_weight, veiled_of_corrupt hj]
  · rw [← proved_set]
    exact proved_mulForms ..
  · simp only [box₂, Plan.boxP, veiled_of_corrupt hj, Mul.pub]
  · simp only [box₂, Plan.boxP, veiled_of_corrupt hj, Mul.pub]
  · rw [(noMul_circ ..).1, hc]
    exact prods_le ..
theorem noMul_share {τ : Tb L} {u H} (hc : c.circ = p.circuit u H) (hI : c.I = nodes) (hd : p.Dims)
    (y : MulCall (V L)) :
    (uY (V L)).toOuterMeasure (badM p (noMul p c τ) υ e y) ≤ (6 * e : ℕ) / sixQ := by
  refine badM_share hd (fun s η k r hr => ?_) (Whole.two_half _ (by rw [(noMul_circ ..).2, hI]; decide)) y
  rw [(noMul_circ ..).1, hc] at hr
  exact reads_pre u H hr
end Gyre.Async.Coupling.Luck
