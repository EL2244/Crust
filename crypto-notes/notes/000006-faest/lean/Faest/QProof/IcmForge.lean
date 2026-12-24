import Faest.QProof.IcmForgeNum
import Faest.QProof.IcmForgeFam
import Faest.QProof.IcmForgeTree
import Faest.QProof.IcmForgeMu
import Faest.QProof.IcmForgeInj
import Faest.QProof.IcmForgeSpr
import Faest.QProof.Concrete
import Faest.Spec.IdealGuessing
/-! `QLevelsIdeal` from the bounds for A2, A3, A4 and A5. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx Ideal.Forge

theorem icm_tri' {κ n} {f g h : Cipher κ n → Rat} {e c : Rat} (k : ∀ E, Tri (f E - e) (g E) c (h E)) :
    Tri (icm f - e) (icm g) c (icm h) := fun t ht => by
  have := icm_mono (f := f) (g := fun E => (1 + t) * g E + ((1 + 1 / t) * (c * c) * h E + e)) fun E => by
    have := k E t ht; grind
  unfold icm at *
  rw [expect_add, expect_add, expect_mul_left, expect_mul_left, expect_const] at this
  grind

theorem icm_nn {κ n} {f : Cipher κ n → Rat} (h : ∀ E, 0 ≤ f E) : 0 ≤ icm f := expect_nonneg _ h

theorem eFS {C : Ctx} (E : C.Ciph) (rt q qs) : (C.withE E).qEpsFS rt q qs = C.qEpsFS rt q qs := by unfold qEpsFS; rfl
theorem eSuf {C : Ctx} (E : C.Ciph) (rt q qs) : (C.withE E).qEpsFSSuf rt q qs = C.qEpsFSSuf rt q qs := by
  unfold qEpsFSSuf; rfl
theorem eColl {C : Ctx} (E : C.Ciph) (rt q qs) : (C.withE E).qEpsColl rt q qs = C.qEpsColl rt q qs := by
  unfold qEpsColl; rfl

theorem le_min' {x e a b c : Rat} (h : x - e ≤ a) (k : x - e ≤ b) (ok : e + min a b ≤ c) : x ≤ c := by grind
theorem le_one' {x e a c : Rat} (h : x - e ≤ a) (ok : e + a ≤ c) : x ≤ c := by grind
theorem le_max' {e a b c : Rat} (ok : e + max a b ≤ c) : e + a ≤ c ∧ e + b ≤ c := by grind

theorem dnn {a b : Rat} (h : 0 ≤ a) (k : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.2 k))

section
variable (hMU : QIdealMU) (hG : IdealUnguessable) (s : ParamSet) (T : Tables s.params) (b : Bool)
include hMU hG

theorem step (hT : (faest s T b).TablesOK) {r : QRow} (h0 : 0 ≤ r.eta) (h8 : r.eta ≤ 1 / 8) {q qs d : Nat} (hq : qs ≤ 2 ^ 64) {α : Type}
    {F : (E : (faest s T b).Ciph) → ((faest s T b).withE E).QFam d α} {fin : (D : Ctx) → D.Final α} {ε : Rat}
    (hF : FamOK (faest s T b) F q qs) (hf : FinOK (faest s T b) fin)
    (hB : ∀ E sel pk, ((faest s T b).withE E).QBnd (F E sel pk) (qBudget q qs) qs)
    (hprg : icm (fun E => ((faest s T b).withE E).advQPrg r.eta (((faest s T b).withE E).qPrgAdv (F E) (fin _))) ≤
      r.adv r.lf (faest s T b).P.lam q)
    (hε : icm (fun E => avg fun x => avg fun y => ind (∀ k, ((faest s T b).withE E).validKey ⟨x, y⟩ k = false) *
      probQROM (((faest s T b).withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) (fin _ ⟨x, y⟩))) ≤ ε) :
    0 < om (faest s T b) r q qs ε ∧ icm (fun E => EK ((faest s T b).withE E) fun k pk =>
      probQROM (((faest s T b).withE E).G1 k pk (F E (· == k) pk) (fin _ pk))) ≤ om (faest s T b) r q qs ε ^ 2 := by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  have ha := admissible_zero s T b
  have mu := hMU s T b
  obtain ⟨bad, hb, hg⟩ := hG s T b
  generalize faest s T b = C at *
  have p : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  refine avg_omega hC hB rtUp_root h0 hρ (by decide +kernel) ?_ (Rat.le_of_lt (div_pos' (by decide +kernel) p)) hb
    (fun E e iv c => Rat.le_trans ((hg E e).1 iv c) (div_le_div_right' (Rat.le_of_lt p) ?_)) (fun l _ => ?_) hprg hε
  · unfold muV qidealMu
    refine dnn ?_ p
    have h1 := Rat.natCast_nonneg (a := q)
    have h2 := Rat.natCast_nonneg (a := C.P.lam)
    have h3 := Rat.natCast_nonneg (a := q * q + C.work 0 qs + (qs + 2) * C.W + qs * C.W)
    refine Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) h2)
      (Rat.add_nonneg (Rat.mul_nonneg h1 h1) (dnn h3 (by decide)))) (Rat.mul_nonneg (by decide +kernel) h1))
      (by decide +kernel)
  · split
    · decide +kernel
    · split <;> decide +kernel
  · obtain ⟨B, e, c1, c2, c3⟩ := tree_adv hC.params ha hF hf
    obtain ⟨B', e', d1, d2, d3, d4⟩ := mu_adv hC.params c1 c2 c3 l
    have := (mu _ B' _ _ _ _ d1 d2 d3).2 hq d4
    simp only [qicmProb, (e' _).1, (e' _).2, e] at this
    unfold muV; grind
end

section
variable {fin : (C : Ctx) → C.Final (Bits × Bits)} {adv : (D : Ctx) → D.QForger → Rat}
    {advDet : (D : Ctx) → D.Key → D.QForger → Rat} {advSecret : (D : Ctx) → D.QForger → Rat}
    (real : (C : Ctx) → Prog C.O C.Key → (A : C.QForger) → C.Key → PK C.P → QProg C.O C.P.M A.d Bool)
    (e1 : ∀ C A, adv C A = EK C fun k pk => probQROM (real C (bits _) A k pk))
    (e2 : ∀ C ρ A, advDet C ρ A = EK C fun k pk => probQROM (real C (.pure ρ) A k pk))
    (e3 : ∀ C A, advSecret C A = EK C fun k pk => avg fun ρ : C.Key => probQROM (real C (.pure ρ) A k pk))
    (coll : ∀ {C : Ctx} {A q qs}, C.OK → C.QBounded A q qs → ∀ rho : Prog C.O C.Key, rho.AtMost (fun _ => true) 0 →
      ∀ k pk, probQROM (real C rho A k pk) ≤ C.qEpsColl rtUp q qs + probQROM (C.G0c rho k pk (A.run pk) (fin C pk)))
    (n3 : ∀ C pk, NoH3 (fin C pk)) (sf : ∀ C pk, SetFin (fin C pk))
include e1 e2 e3 coll n3 sf

theorem core {C : Ctx} (hC : C.OK) {A : C.QIForger} {q qs : Nat} (hA : A.Bounded q qs) {suf r} {a c : Rat}
    (ok : val suf C r q qs ≤ c)
    (W : ∀ {F : (E : C.Ciph) → (C.withE E).QFam A.d (Bits × Bits)}, FamOK C F q qs →
      (∀ E sel pk, (C.withE E).QBnd (F E sel pk) (qBudget q qs) qs) →
      icm (fun E => (C.withE E).advQPrg r.eta ((C.withE E).qPrgAdv (F E) (fin _))) ≤ a → 0 < omW suf C r q qs ∧
      icm (fun E => EK (C.withE E) fun k pk => probQROM ((C.withE E).G1 k pk (F E (· == k) pk) (fin _ pk))) ≤
        omW suf C r q qs ^ 2)
    (Fd : ∀ {F : (E : C.Ciph) → (C.withE E).QFam A.d Bool}, FamOK C F q qs →
      (∀ E sel pk, (C.withE E).QBnd (F E sel pk) (qBudget q qs) qs) →
      icm (fun E => (C.withE E).advQPrg r.eta ((C.withE E).qPrgAdv (F E) (Ctx.finBit _))) ≤ a →
      (∀ E pk, probQROM ((C.withE E).G6 pk (F E (fun _ => false) pk) (Ctx.finBit _ pk)) = 0) → 0 < om C r q qs 0 ∧
      icm (fun E => EK (C.withE E) fun k pk => probQROM ((C.withE E).G1 k pk (F E (· == k) pk) (Ctx.finBit _ pk))) ≤
        om C r q qs 0 ^ 2) :
    match r.game with
    | .rand => A.prg r.eta Ctx.famRand fin ≤ a → A.prg r.eta (fun D B => D.famPick B q) Ctx.finBit ≤ a → A.avg adv ≤ c
    | .det => A.prg r.eta Ctx.famPunct fin ≤ a → A.prg r.eta Ctx.famFind Ctx.finBit ≤ a →
        ∀ ρ : Bits, A.avg (fun D => advDet D (ofBits _ ρ)) ≤ c
    | .once => ((∀ E, (C.withE E).QRepeats (A.given E) 1) → A.prg r.eta Ctx.famRand fin ≤ a → A.avg adv ≤ c) ∧
        (A.prg r.eta Ctx.famFixed fin ≤ a → A.avg advSecret ≤ c) := by
  have hrt := rtUp_root
  have hE := ok_withE hC
  have hB := bounded_given hA
  have coll := fun E => coll (hE E) (hB E)
  simp only [eColl] at coll
  have nn := fun (f : (E : C.Ciph) → C.Key → PK C.P → QProg C.O C.P.M A.d Bool) =>
    icm_nn (f := fun E => EK (C.withE E) fun k pk => probQROM (f E k pk)) fun E => EK_nn _
  have one : ∀ f : (E : C.Ciph) → C.Key → PK C.P → QProg C.O C.P.M A.d Bool,
      icm (fun E => EK (C.withE E) fun k pk => probQROM (f E k pk)) ≤ 1 ^ 2 := fun f =>
    Rat.le_trans (expect_le _ fun _ => expect_le _ fun _ => (qProbRange _ _ _).2) (by decide +kernel)
  have rand : ∀ qrep : Nat, (∀ E, (C.withE E).QRepeats (A.given E) qrep) → _ := fun qrep hq =>
    icm_tri' (e := C.qEpsColl rtUp (qBudget q qs) qs) (c := 2 * (q : Rat) * rtUp (qrep / 2 ^ C.P.lam)) fun E =>
    EK_tri (C := C.withE E) (f := fun k pk => probQROM (real _ (bits _) (A.given E) k pk)) fun k pk =>
        ⟨_, coll E (bits _) (fun _ => trivial) k pk,
          hop_h3 (hE E) ((hB E).bnd pk) hrt (hq E pk) (n3 _ pk) (sf _ pk) k pk⟩
  have z := fun n : Nat => zeta_nn hrt q (Rat.natCast_nonneg (a := n)) C.P.lam
  unfold val at ok
  generalize omW suf C r q qs = ω at *
  generalize om C r q qs 0 = ω' at *
  cases hgm : r.game <;> simp only [hgm] at ok ⊢
  · intro w f
    have w := W (fam_rand hA) (fun E => qbnd_famRand (hB E)) w
    have f := Fd (fam_pick hA _) (fun E => qbnd_famPick (hB E) _) f fun E pk => find_zero_pick _
    have t := rand _ fun E => qrepeats_of_bounded (hB E)
    have r1 := t.finish (y := 1) (nn _) w.1 w.2 (z _) (by decide) (one _)
    have r2 := t.finish (nn _) w.1 w.2 (z _) (Rat.le_of_lt f.1) f.2
    simp only [QIForger.avg, e1]
    exact le_min' r1 r2 ok
  · intro w f ρ
    have w := W (fam_punct hA) (fun E => qbnd_famPunct (hB E)) w
    have f := Fd (fam_find hA) (fun E => qbnd_famFind (hB E)) f fun E pk => find_zero_punct
    have t := icm_tri' (e := C.qEpsColl rtUp (qBudget q qs) qs) (c := rtUp q) fun E =>
      EK_tri (C := C.withE E) (f := fun k pk => probQROM (real _ (.pure (ofBits _ ρ)) (A.given E) k pk)) fun k pk =>
        ⟨_, coll E (.pure _) trivial k pk,
          hop_h3_det (hE E) ((hB E).bnd pk) hrt (n3 _ pk) (sf _ pk) _ k pk ([], [])⟩
    have r1 := t.finish (nn _) w.1 w.2 (rt_pos hrt Rat.natCast_nonneg) (Rat.le_of_lt f.1) f.2
    simp only [QIForger.avg, e2]
    exact le_one' r1 ok
  · refine ⟨fun hq w => ?_, fun w => ?_⟩
    · have w := W (fam_rand hA) (fun E => qbnd_famRand (hB E)) w
      have r1 := (rand 1 hq).finish (y := 1) (nn _) w.1 w.2 (z _) (by decide) (one _)
      simp only [QIForger.avg, e1]
      exact le_one' r1 (le_max' ok).1
    · have w := W (fam_fixed hA) (fun E => qbnd_famFixed (hB E)) w
      have t := icm_tri' (e := C.qEpsColl rtUp (qBudget q qs) qs) (c := 2 * (q : Rat) * rtUp (1 / 2 ^ C.P.lam)) fun E =>
        EK_tri (C := C.withE E) (h := fun _ _ => 1)
          (f := fun k pk => avg fun ρ : (C.withE E).Key => probQROM (real (C.withE E) (.pure ρ) (A.given E) k pk)) fun k pk =>
          ⟨_, by
            have h1 := avg_mono fun ρ : (C.withE E).Key => coll E (.pure ρ) trivial k pk
            rwa [avg_add, avg_const] at h1,
            hop_h3_secret (hE E) ((hB E).bnd pk) hrt (n3 _ pk) (sf _ pk) k pk⟩
      have r1 := t.finish (y := 1) (nn _) w.1 w.2 (zeta_nn hrt _ (by decide) _) (by decide)
        (Rat.le_trans (expect_le _ fun _ => expect_le _ fun _ => Rat.le_refl) (by decide +kernel))
      simp only [QIForger.avg, e3]
      exact le_one' r1 (le_max' ok).2

theorem rows (hMU : QIdealMU) (hG : IdealUnguessable) (suf : Bool) (hf : ∀ {C : Ctx}, ParamsOK C.P → FinOK C fin)
    (eps : ∀ s T b, let C := faest s T b; C.OK → ∀ {d} {F : (E : C.Ciph) → (C.withE E).QFam d (Bits × Bits)} {q qs},
      FamOK C F q qs → (∀ E sel pk, (C.withE E).QBnd (F E sel pk) (qBudget q qs) qs) →
      icm (fun E => avg fun x => avg fun y => ind (∀ k, (C.withE E).validKey ⟨x, y⟩ k = false) *
        probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) (fin _ ⟨x, y⟩))) ≤
        ccE suf C (qBudget q qs) qs + if C.P.em then injV C q qs else C.qEpsAmb rtUp (qBudget q qs) qs) :
    QIdealRows fin adv advDet advSecret := by
  intro r hr hp s T b hT e he A hA
  obtain ⟨⟨⟨h0, h8⟩, h64⟩, ok⟩ := row_ok suf hr hp s T b he
  have hC := faest_OK s T b hT
  exact core real e1 e2 e3 coll n3 sf hC hA ok
    (fun h hB w => step hMU hG s T b hT h0 h8 h64 h (hf hC.params) hB w (eps s T b hC h hB))
    fun h hB w hz => step hMU hG s T b hT h0 h8 h64 h fin_bit hB w
      (expect_le _ fun E => avg_le fun x => avg_le fun y => by rw [hz, Rat.mul_zero]; exact Rat.le_refl)
end

theorem amb (hI : QIdealInj) (s T b) : let C := faest s T b; C.OK →
    ∀ {d} {F : (E : C.Ciph) → (C.withE E).QFam d (Bits × Bits)} {q qs} {fin : (D : Ctx) → D.Final (Bits × Bits)},
    FamOK C F q qs → FinOK C fin → (∀ E sel pk, (C.withE E).QBnd (F E sel pk) (qBudget q qs) qs) →
    icm (fun E => avg fun x => avg fun y => probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩)
      ((C.withE E).finAmb (fin _) ⟨x, y⟩))) ≤ if C.P.em then injV C q qs else C.qEpsAmb rtUp (qBudget q qs) qs := by
  intro C hC d F q qs fin hF hf hB
  have inj := fun c => (hI s T b d q c 1 (by decide)).2
  cases hem : C.P.em
  · exact expect_le _ fun E => avg_le fun x => avg_le fun y => hop_amb_gen (ok_withE hC E) hem (hB _ _ _) rtUp_root _ _
  · obtain ⟨B, e, c⟩ := inj_adv hC.params hF hf
    have := inj _ hem B c
    simp only [e] at this
    exact Rat.le_trans (icm_mono fun E => hop_amb_em (ok_withE hC E) hem) this

theorem levels (hMU : QIdealMU) (hI : QIdealInj) (hS : QIdealSPR) (hG : IdealUnguessable) : QLevelsIdeal := by
  constructor
  · refine rows (fun C => C.qEufWith) (fun _ _ => hk_keyGen _) (fun _ _ _ => hk_keyGen _)
      (fun C A => ?_) (fun hC hA => hop_coll hC hA rtUp_root) (fun _ => noH3_finEuf) (fun _ => setFin_finEuf) hMU hG false fin_euf
      fun s T b hC d F q qs hF hB => ?_
    · unfold advQEUFSecret; rw [hk_keyGen]; exact congrArg _ (funext fun kp => hk_bits _ _)
    have a := amb hI s T b hC hF (fin_euf hC.params) hB
    generalize faest s T b = C at *
    have fs0 : 0 ≤ C.qEpsFS rtUp (qBudget q qs) qs := pow_two_nonneg _
    refine Rat.le_trans (icm_mono (g := fun E => C.qEpsFS rtUp (qBudget q qs) qs + avg fun x => avg fun y =>
      probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) ((C.withE E).finAmb (Ctx.finEuf _) ⟨x, y⟩))) fun E => ?_) ?_
    · have x : avg (fun x => avg fun y => ind (∀ k, (C.withE E).validKey ⟨x, y⟩ k = false) *
          probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) (Ctx.finEuf _ ⟨x, y⟩))) ≤
          avg (fun x => avg fun y => C.qEpsFS rtUp (qBudget q qs) qs +
            probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) ((C.withE E).finAmb (Ctx.finEuf _) ⟨x, y⟩))) := by
        refine avg_mono fun x => avg_mono fun y => ?_
        by_cases h : ∀ k, (C.withE E).validKey ⟨x, y⟩ k = false
        · rw [ind_true h, Rat.one_mul]; rw [← eFS E]; exact hop_fs (ok_withE hC E) (hB _ _ _) rtUp_root h
        · rw [ind_false h, Rat.zero_mul]; exact Rat.add_nonneg fs0 (hk_nonneg _)
      simpa only [avg_add, avg_const] using x
    · unfold icm at a ⊢
      rw [expect_add, expect_const]
      exact Rat.add_le_add_left.2 a
  · refine rows (fun C => C.qSufWith) (fun _ _ => hk_keyGen _) (fun _ _ _ => hk_keyGen _)
      (fun C A => ?_) (fun hC hA => suf_coll hC hA rtUp_root) (fun _ _ => noH3_finSuf) (fun _ _ => setFin_finSuf)
      hMU hG true fin_suf
      fun s T b hC d F q qs hF hB => ?_
    · unfold advQSUFSecret; rw [hk_keyGen]; exact congrArg _ (funext fun kp => hk_bits _ _)
    have a := amb hI s T b hC hF (fin_suf hC.params) hB
    have hS' := hS s T b
    generalize faest s T b = C at *
    obtain ⟨B, b1, b2⟩ := spr_adv hB
    have sp := ((hS' d qs 0).2 B b1).2
    rw [b2] at sp
    have fs0 : 0 ≤ C.qEpsFSSuf rtUp (qBudget q qs) qs := qEpsFSSuf_nn
    refine Rat.le_trans (icm_mono (g := fun E => C.qEpsFSSuf rtUp (qBudget q qs) qs +
      (C.withE E).advQSPR ((C.withE E).qSprAdv (F E)) + avg fun x => avg fun y =>
      probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) ((C.withE E).finAmb (Ctx.finSuf _) ⟨x, y⟩))) fun E => ?_) ?_
    · have x : avg (fun x => avg fun y => ind (∀ k, (C.withE E).validKey ⟨x, y⟩ k = false) *
          probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) (Ctx.finSuf _ ⟨x, y⟩))) ≤
          avg (fun x => avg fun y => C.qEpsFSSuf rtUp (qBudget q qs) qs +
            probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) ((C.withE E).finSpr ⟨x, y⟩)) +
            probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) ((C.withE E).finAmb (Ctx.finSuf _) ⟨x, y⟩))) := by
        refine avg_mono fun x => avg_mono fun y => ?_
        by_cases h : ∀ k, (C.withE E).validKey ⟨x, y⟩ k = false
        · rw [ind_true h, Rat.one_mul]; rw [← eSuf E]; exact suf_fs (ok_withE hC E) (hB _ _ _) rtUp_root h
        · rw [ind_false h, Rat.zero_mul]
          exact Rat.add_nonneg (Rat.add_nonneg fs0 (hk_nonneg _)) (hk_nonneg _)
      simp only [avg_add, avg_const] at x
      have s := suf_spr (F := F E) (ok_withE hC E)
      grind
    · unfold icm at a sp ⊢
      rw [expect_add, expect_add, expect_const]
      simp only [ccE, ite_true]
      grind

end Faest.QI.Forge
