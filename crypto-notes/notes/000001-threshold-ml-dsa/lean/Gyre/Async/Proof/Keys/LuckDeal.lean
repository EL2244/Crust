import Gyre.Async.Proof.Keys.LuckDef
import Gyre.Async.Proof.Lemmas.LuckCols
import Gyre.Async.Proof.Model.LuckDealState
import Gyre.Async.Proof.Signing.LuckDeal
open Gyre.Async.Basic Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Dealing Gyre.Async.Luck Gyre.Async.Luck.Deal Gyre.Async.Base Gyre.Async.Base.Luck
open Gyre.Async.Game (Lies field degree thetaIn zetaIn roundsIn sidOf inField Low sixQ colsIn share_theta_in share_cols_in share_first_in share_zeta_in div_le_six)
open scoped ENNReal
theorem lucky_forms₂ {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
    (c : Ctx K A P) (φ ψ χ) {s : Sid P A} {i : ℕ} {H : Header P A}
    (h : ∀ e, φ s i H.prev H.N H.roots H.masked e = c.forms s i H.prev H.N H.roots H.masked e) :
    ({ c with forms := φ, chkForms := ψ, mulForms := χ } : Ctx K A P).passers s i H = c.passers s i H ∧
      (({ c with forms := φ, chkForms := ψ, mulForms := χ } : Ctx K A P).Lucky s i H ↔ c.Lucky s i H) := by
  have e : ({ c with forms := φ, chkForms := ψ, mulForms := χ } : Ctx K A P).passers s i H = c.passers s i H := by
    simp only [Ctx.passers, Ctx.rebuilds, Ctx.pass, h]
    rfl
  refine ⟨e, ?_⟩
  have e' : ∀ x, ({ c with forms := φ, chkForms := ψ, mulForms := χ } : Ctx K A P).truePt s x i H = c.truePt s x i H := fun x => by
    funext v
    simp only [Ctx.truePt, e]
    rfl
  simp only [Ctx.Lucky, Ctx.FalseLeaf, e, e']
  rfl
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
structure PremD (E : EnvU L) (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) : Prop where
  (ok : c.committeeOk s.committee = true) (mem : i ∈ s.members) (coms : HasComs s i prev)
  (low : s.t ≤ s.m) (high : s.m ≤ s.t + s.a) (rows : c.circ.rows s prev ≤ 2 ^ 28)
  (key : epsNum s.n s.f s.t * q ^ (16 - degree s.committee) ≤ E.p.eps) (sixQ : Low E.p.eps s)
def freeCols (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (prev : List Shape) : ℕ :=
  1 + (c.circ.rows s prev + masks s prev + s.f) / (s.f + 1)
def badDeal (E : EnvU L) (c : Ctx Fq (V L) ℕ) (τ : Tb L) : Place (V L) → Set (V L)
  | .deal s i n h =>
    let m := rounds s h.prev; let w := zeroOf s i h; let Bl := lowest s (textC c s)
    let e := degree s.committee; let u := freeCols c s h.prev; let z := τ (zD s i h.prev h.N h.roots)
    let θ := thetaIn e m z; let r := roundsIn e τ (rD s i h.prev h.N h.roots) h.masked m
    {a | PremD E c s i h.prev ∧
      if n = 0 then LuckyZero c (claims c) w Bl (thetaIn e m a) ∨ LuckyLeaf c w Bl (colsOn u (colsIn e a))
      else if n = 3 then LuckyTotal c w Bl (colsOn u (colsIn e z)) (wt (thetaIn e 28 a))
      else if n = 1 then
        ∃ k : Fin m, h.masked.length = 2 * k + 2 ∧ LuckyRound c (claims c) w Bl θ h.masked k r (down e a 0)
      else LuckyEnd c (claims c) w Bl θ h.masked r (zetaIn e a)}
  | _ => ∅
def unweighed (c : Ctx Fq (V L) ℕ) : Ctx Fq (V L) ℕ := { c with colW := 0, coefW := 0 }
theorem badDeal_unweighed (E : EnvU L) (c : Ctx Fq (V L) ℕ) (τ : Tb L) : badDeal E (unweighed c) τ = badDeal E c τ := by
  funext y
  cases y with
  | deal s i n h =>
    have e : PremD E (unweighed c) s i h.prev ↔ PremD E c s i h.prev :=
      ⟨fun k => ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8⟩, fun k => ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8⟩⟩
    simp only [badDeal, e]
    rfl
  | _ => rfl
def badD (E : EnvU L) (H : Bytes → Common.Out) (τ : Tb L) := badDeal E (inner E H τ) τ
variable {E : EnvU L} {H : Bytes → Common.Out} {τ τ' : Tb L} {σ : State ℕ (V L)}
theorem inner_offD (h : OffBy isD τ τ') : unweighed (inner E H τ') = unweighed (inner E H τ) := by
  have e1 : ∀ s b i l k u, τ' (.stream s b i l k u) = τ (.stream s b i l k u) := fun _ _ _ _ _ _ => h _ id
  have e2 : ∀ s b i l, τ' (.offset s b i l) = τ (.offset s b i l) := fun _ _ _ _ => h _ id
  have e3 : ∀ dg, τ' (.kings dg) = τ (.kings dg) := fun _ => h _ id
  simp only [unweighed, inner, bare, inner₃, Setup.bare, e1, e2, e3]
theorem badD_loc (h : OffBy isD τ τ') (y : Place (V L)) (hp : ∀ z ∈ preD y, τ' z = τ z) : badD E H τ' y = badD E H τ y := by
  unfold badD
  rw [← badDeal_unweighed, inner_offD h, badDeal_unweighed]
  cases y with
  | deal s i n hd =>
    by_cases hn : n = 0
    · simp only [badDeal, hn, if_true]
    by_cases h3 : n = 3
    · subst h3
      have e1 := hp (zD s i hd.prev hd.N hd.roots) (by simp [preD])
      simp only [badDeal, e1, if_true, if_neg hn]
    simp only [preD, if_neg hn, if_neg h3] at hp
    have e1 := hp _ List.mem_cons_self
    have e2 : ∀ m, roundsIn (degree s.committee) τ' (rD s i hd.prev hd.N hd.roots) hd.masked m =
        roundsIn _ τ (rD s i hd.prev hd.N hd.roots) hd.masked m :=
      fun m => funext fun b => if_ctx_congr Iff.rfl (fun hb => congrArg (down _ · 0) (hp _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_of_getElem? (rnds_get _ _ (by omega))))))) fun _ => rfl
    simp only [badDeal, e1, e2]
  | _ => rfl
theorem badD_drop (y : Place (V L)) (a : V L) (h : drop (degree (sidOf y).committee) a ∈ badD E H τ y) : a ∈ badD E H τ y := by
  cases y with
  | deal s i n hd =>
    have e : ∀ a : V L, colsIn (degree s.committee) (drop (degree s.committee) a) = colsIn (degree s.committee) a :=
      fun a => by unfold colsIn; rw [down_drop]
    simpa only [badD, badDeal, sidOf, Set.mem_ofPred_eq, thetaIn, zetaIn, down_drop, e] using h
  | _ => exact h
theorem claims_len (c : Ctx Fq (V L) ℕ) (s i prev) : (claims c s i prev).length ≤ 2 ^ rounds s prev := by
  rw [coordClaims_length]
  unfold rounds
  split_ifs with h1 h2
  · exact Plan.le_two_pow_lg _
  · have : s.chunks = 0 := by simpa [Sid.proves, h1] using h2
    simp [this]
  all_goals exact Nat.zero_le _
theorem PremD.weighs {c : Ctx Fq (V L) ℕ} {s i prev} (hp : PremD E c s i prev) (hm : c.nmask = masks) :
    Weighs (colsOn (L := L) (F := field L (degree s.committee)) (freeCols c s prev)) (c.cols s prev).length := by
  rw [cols_count, hm]
  refine weighs_colsOn ?_
  have h1 := sized hp.ok
  have h2 : s.n ≤ 128 := (Basic.committeeOk_spec hp.ok).2.1.2
  have h3 := Nat.div_le_div_left (a := c.circ.rows s prev + masks s prev + s.f) (show 2 ≤ s.f + 1 by omega) two_pos
  have h4 := Nat.div_le_self ((if prev = [] then 2 * s.chunks else 0) + s.f) (s.f + 1)
  have h5 : (if prev = [] then 2 * s.chunks else 0) ≤ 6 := by have := chunks_le s; split_ifs <;> omega
  have h6 := masks_le s prev
  have h7 := hp.rows
  unfold freeCols
  omega
theorem badDeal_share (c : Ctx Fq (V L) ℕ) (hm : c.nmask = masks) (y : Place (V L)) :
    (uY (V L)).toOuterMeasure (badDeal E c τ y) ≤ (7 * E.p.eps : ℕ) / sixQ := by
  cases y with
  | deal s i n hd =>
    by_cases hp : PremD E c s i hd.prev
    swap
    · simp [badDeal, hp]
    have he := setCount_le_eps hp.ok hp.low hp.high
    have h6 : 6 * q ^ (16 - degree s.committee) ≤ E.p.eps := hp.sixQ
    have hk := hp.key
    have hs := sized hp.ok
    have hn : s.n ≤ 128 := (Basic.committeeOk_spec hp.ok).2.1.2
    have hr := rounds_le s hd.prev
    have up' : ((epsNum s.n s.f s.t + 1 : ℕ) : ℝ≥0∞) / (Fintype.card (field L (degree s.committee)) : ℝ≥0∞) ≤
        (7 * E.p.eps : ℕ) / sixQ := div_le_six (r := s.committee) (k := epsNum s.n s.f s.t + 1) E.p E.dims (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have up : ∀ k : ℕ, k ≤ epsNum s.n s.f s.t + 1 →
        (k : ℝ≥0∞) / (Fintype.card (field L (degree s.committee)) : ℝ≥0∞) ≤ (7 * E.p.eps : ℕ) / sixQ :=
      fun k h => (ENNReal.div_le_div_right (Nat.cast_le.2 h) _).trans up'
    clear hk
    simp only [badDeal, hp, true_and]
    split_ifs with h0 h3 h1
    · refine ((MeasureTheory.measure_union_le _ _).trans (add_le_add
        (@share_theta_in _ _ _ _ _ _ _ (hr.trans (by norm_num)) _ (_) (luckyZero_card (w := zeroOf s i hd)
          (coordClaims_fit c (vectors_apart L)) (claims_len c ..) hp.coms))
        (@share_cols_in _ _ _ _ _ _ _ (_) (luckyLeaf_card (w := zeroOf s i hd) hp.mem (hp.weighs hm))))).trans ?_
      rw [← ENNReal.add_div, ← Nat.cast_add]
      exact up _ (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hr.trans (by norm_num))) _) (he.trans (Nat.le_succ _)))
    · refine (@share_theta_in _ _ _ _ _ _ _ (by norm_num) _ (_) (luckyTotal_card (w := zeroOf s i hd) hp.mem
        (by change s.f + 1 ≤ _; omega) _)).trans (up _ ?_)
      have := hp.low
      exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))))
        (le_trans (Nat.le_add_left _ _) (he.trans (Nat.le_succ _)))
    · by_cases hk : ∃ k : Fin (rounds s hd.prev), hd.masked.length = 2 * k + 2
      swap
      · simp only [not_exists] at hk
        simp [hk]
      obtain ⟨k, hk⟩ := hk
      refine le_trans (le_of_eq (congrArg _ (Set.ext fun a => ⟨fun ⟨k', h, hl⟩ => ?_, fun hl => ⟨k, hk, hl⟩⟩)))
        ((@share_first_in _ _ _ _ _ _ _ (_) (luckyRound_share (w := zeroOf s i hd) hp.ok _ _ k _)).trans
          (up _ (by change 2 * setCount s ≤ _; omega)))
      obtain rfl : k' = k := Fin.ext (by omega)
      exact hl
    · exact (@share_zeta_in _ _ _ _ _ _ _ (_) (luckyEnd_share (w := zeroOf s i hd) hp.ok _ _ _)).trans
        (up _ (by change 3 * setCount s + 1 ≤ _; omega))
  | _ => simp [badDeal]
theorem badD_share (y : Place (V L)) : (uY (V L)).toOuterMeasure (badD E H τ y) ≤ (7 * E.p.eps : ℕ) / sixQ :=
  badDeal_share _ rfl y

theorem proved_committeeOk (c : Ctx Fq (V L) ℕ) : (pr E τ c).committeeOk = c.committeeOk := by
  funext r
  simp only [Ctx.committeeOk, pr, Ctx.withBoxPOn, Ctx.withBoxP]
  congr
theorem proved_textC (c : Ctx Fq (V L) ℕ) : textC (pr E τ c) = textC c := by
  funext s
  simp only [textC, Ctx.honest, pr, Ctx.withBoxPOn, Ctx.withBoxP]
theorem proved_with (c : Ctx Fq (V L) ℕ) : pr E τ c = { c.withBoxPOn (box E τ c) (claims c) with
    forms := (pr E τ c).forms, chkForms := (pr E τ c).chkForms, mulForms := (pr E τ c).mulForms } := by
  simp only [pr]
theorem lucky_bad (c : Ctx Fq (V L) ℕ) {s i} {hd : Header ℕ (V L)} (hτ : Lies sidOf τ) (hp : PremD E c s i hd.prev)
    (hW : c.colW s i hd.prev hd.N (hd.roots.take s.n) =
      colWeight (fun b => diag (nth (τ (zD s i hd.prev hd.N hd.roots)) (28 + b))) (freeCols c s hd.prev))
    (hψ : c.coefW s i hd.prev hd.N hd.roots = bitProd 28 fun b => diag (nth (τ (oD s i hd.prev hd.N hd.roots)) b))
    (hB : s.f + 1 ≤ ((lowest s (textC c s)).filter fun l => decide (l ∈ (pr E τ c).passers s i hd)).length)
    (hL : (pr E τ c).Lucky s i hd) :
    ∃ z ∈ upto preD (topD (hdT s i hd)), τ z ∈ badDeal E c τ z := by
  have hv : hd.masked.length = masks s hd.prev - 2 := by
    by_contra hv
    have e := family_meets (pr E τ c) (i := i) (H := hd) (S := ((pr E τ c).passers s i hd).take (s.f + 1))
      (by rw [proved_committeeOk]; exact hp.ok)
      ((Dealing.members_nodup.filter _).sublist (List.take_sublist ..)) (by rw [List.length_take]; have := hL.1; omega)
      fun l hl => List.mem_of_mem_take hl
    simp only [proved_forms, if_neg hv] at e
    simp [Form.ev] at e
  have h56 : hd.masked.length ≤ 56 := by have := masks_le s hd.prev; omega
  have h58 : hd.masked.length ≤ 58 := by omega
  have hv' : s.proves hd.prev = true → hd.masked.length = 2 * rounds s hd.prev + 2 := fun h => by
    rw [hv, masks, if_pos h]; rfl
  obtain ⟨e1, e2⟩ := lucky_forms₂ (c.withBoxPOn (box E τ c) (claims c)) (pr E τ c).forms (pr E τ c).chkForms
    (pr E τ c).mulForms     (s := s) (i := i) (H := hd) fun e => by rw [proved_forms, if_pos hv, Ctx.withBoxPOn]
  have hA : s.proves hd.prev = true → Answers (box E τ c) (zeroOf s i hd) hd.masked
      (thetaIn (degree s.committee) (rounds s hd.prev) (τ (zD s i hd.prev hd.N hd.roots)))
      (roundsIn _ τ (rD s i hd.prev hd.N hd.roots) hd.masked _) (zetaIn _ (τ (lD s i hd.prev hd.N hd.roots hd.masked))) :=
    fun hpr => ⟨rfl, fun b => hτ.theta (zD s i hd.prev hd.N hd.roots) b, funext fun b => by
      have : 2 * b.1 + 2 < hd.masked.length := by have := hv' hpr; have := b.2; change b.1 < rounds s hd.prev at this; omega
      simp only [Luck.lift, roundsIn, if_pos this]
      exact hτ.first (rD s i hd.prev hd.N hd.roots _), hτ.zeta (lD s i hd.prev hd.N hd.roots hd.masked)⟩
  rw [← proved_with] at e1 e2
  rw [e1] at hB
  rw [e2] at hL
  rw [colWeight_eq (ϑ := colsIn (degree s.committee) (τ (zD s i hd.prev hd.N hd.roots)))
    fun b => hτ.theta (zD s i hd.prev hd.N hd.roots) (28 + b)] at hW
  replace hψ := hψ.trans (funext (bitProd_eq (θ := thetaIn (degree s.committee) 28 (τ (oD s i hd.prev hd.N hd.roots)))
    fun b => hτ.theta (oD s i hd.prev hd.N hd.roots) b))
  rw [hdT, upto_topD, if_pos h56]
  have hc := lucky_call (w := zeroOf s i hd) (sh := hd.shown) _ hp.ok hp.mem hA (lowest_sublist _) hB hL
  change (_ ∨ LuckyLeaf _ _ _ (c.colW s i hd.prev hd.N (hd.roots.take s.n))) ∨
    LuckyTotal _ _ _ (c.colW s i hd.prev hd.N (hd.roots.take s.n)) (c.coefW s i hd.prev hd.N hd.roots) ∨ _ at hc
  rw [hW, hψ] at hc
  rcases hc with h | h | ⟨hpr, ⟨k, h⟩ | h⟩
  · exact ⟨_, List.mem_cons_self, hp, (if_pos rfl).mpr h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp, ((if_neg three_ne_zero).trans (if_pos rfl)).mpr h⟩
  · have hk : 2 * k.1 + 2 < hd.masked.length := by have := k.2; have := hv' hpr; omega
    refine ⟨rD s i hd.prev hd.N hd.roots (hd.masked.take (2 * k + 2)),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_getElem? (i := k) ?_)), hp, ?_⟩
    · rw [tail_get, if_pos (by omega)]
    · rw [if_neg one_ne_zero, if_neg (by norm_num), if_pos rfl]
      refine ⟨k, by rw [List.length_take]; omega, ?_⟩
      rw [show roundsIn _ τ (rD s i hd.prev hd.N hd.roots) hd.masked _ k = _ from if_pos hk] at h
      refine (luckyRound_reads _ k (fun b hb => ?_) (fun n hn => ?_) _).1 h
      · simp only [roundsIn, List.length_take, List.take_take]
        rw [if_pos (by omega), if_pos (by omega), min_eq_left (by omega)]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hn]
  · exact ⟨lD s i hd.prev hd.N hd.roots hd.masked, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [tail, h58])), hp,
      ((if_neg two_ne_zero).trans ((if_neg (by norm_num)).trans (if_neg (by norm_num)))).mpr h⟩

theorem last_D (_hE : E.Fit) (hσ : Ins E H τ σ) {s b sts} (he : σ.Had (.echoed (.deal s b sts))) {d}
    (hd : d ∈ Ctx.counted .none s b sts) (hL : (cx E H τ).Lucky s d.1 d.2) :
    (∃ key item, σ.Had (.good s d.1 d.2 key item)) ∧ ∃ z ∈ upto preD (topD (hdT s d.1 d.2)), τ z ∈ badD E H τ z := by
  have hj := echoed_joined hσ.reach he
  have hr := ((cx E H τ).always_joinedOkF hσ.good σ hσ.reach s hj).1
  obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := premises_from hσ.good hσ.reach he hd hL (textC_spec hr).1 (textC_spec hr).2
  obtain ⟨hR, hk⟩ := hσ.sizes s hj
  have hc := hasComs_of_joined hσ.good hσ.run hj h1 d.2.prev
  rw [cx_eq] at hr h3 hL
  rw [proved_committeeOk] at hr
  rw [proved_textC] at h3
  exact ⟨h6, lucky_bad (inner E H τ) hσ.lies ⟨hr, h1, hc, h4, h5, hR.rows_le E.u H _, hk, hσ.low hj⟩ rfl rfl h3 hL⟩
end Gyre.Async.Coupling.Luck
