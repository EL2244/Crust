import Faest.QProof.ConcreteNum
import Faest.QMainSuf
/-! The concrete corollaries. -/
namespace Faest
open Prog Ctx

theorem cc_rows (suf : Bool) {fin : (C : Ctx) → C.Final (Bits × Bits)} {extra adv advDet advSecret}
    (real : (C : Ctx) → Prog C.O C.Key → (A : C.QForger) → C.Key → PK C.P → QProg C.O C.P.M A.d Bool)
    (e1 : ∀ C A, adv C A = EK C fun k pk => probQROM (real C (bits _) A k pk))
    (e2 : ∀ C ρ A, advDet C ρ A = EK C fun k pk => probQROM (real C (.pure ρ) A k pk))
    (e3 : ∀ C A, advSecret C A = EK C fun k pk => avg fun ρ : C.Key => probQROM (real C (.pure ρ) A k pk))
    (coll : ∀ {C : Ctx} {A q qs}, C.OK → C.QBounded A q qs → ∀ rho : Prog C.O C.Key, rho.AtMost (fun _ => true) 0 →
      ∀ k pk, probQROM (real C rho A k pk) ≤ C.qEpsColl rtUp q qs + probQROM (C.G0c rho k pk (A.run pk) (fin C pk)))
    (n3 : ∀ C pk, NoH3 (fin C pk)) (sf : ∀ C pk, SetFin (fin C pk))
    (eps : ∀ {C : Ctx} {d} {F : C.QFam d (Bits × Bits)} {q qs a}, C.OK → (∀ sel pk, C.QBnd (F sel pk) q qs) →
      (C.P.em = true → C.advQInj (C.qInjAdv F (fin C)) ≤ a) → extra C F qs →
      avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (fin C ⟨x, y⟩))) ≤
        ccE suf C q qs + if C.P.em then a else C.qEpsAmb rtUp q qs) :
    QRowsHold fin extra adv advDet advSecret := by
  intro r hr s T b C l hT mode hm e he A hA hg a a₂ Win Find
  have ok := cc_ok suf hr s T b hm he
  have hC : C.OK := faest_OK s T b hT
  unfold ccOK at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨h0, h8⟩, hp⟩, ok⟩ := ok
  have hρ : (1 + r.eta) * C.qRho < 1 := qRho_lt s T b h0 h8
  have hm' : mode = .prp → C.P.tau * 2 ^ r.lqs * C.muBlocks ^ 2 < 2 ^ 128 ∧ (C.P.tau * 2 ^ r.lqs : Nat) * r.eta < 1 :=
    fun h => hp.resolve_left (by simp [hm.1 h])
  have hrt := rtUp_root
  have W : ∀ F, (∀ sel pk, C.QBnd (F sel pk) (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs)) → Win F →
      0 < ccW suf C r mode (2 ^ e) ∧ (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin C pk))) ≤
        ccW suf C r mode (2 ^ e) ^ 2 :=
    fun F hF w => cc_omega hC hF hrt h0 hρ hg hm' w.1 (eps hC hF w.2.1 w.2.2)
  have Fd : ∀ F, (∀ sel pk, C.QBnd (F sel pk) (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs)) → Find F →
      (∀ pk, probQROM (C.G6 pk (F (fun _ => false) pk) (C.finBit pk)) = 0) →
      0 < ccF C r mode (2 ^ e) ∧ (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (C.finBit pk))) ≤
        ccF C r mode (2 ^ e) ^ 2 :=
    fun F hF w hz => cc_omega hC hF hrt h0 hρ hg hm' w
      (avg_le fun x => avg_le fun y => by rw [hz, Rat.mul_zero]; exact Rat.le_refl)
  have one : ∀ f : C.Key → PK C.P → QProg C.O C.P.M A.d Bool,
      (EK C fun k pk => probQROM (f k pk)) ≤ 1 ^ 2 := fun f =>
    Rat.le_trans (expect_le _ fun _ => (qProbRange _ _ _).2) (by decide +kernel)
  have rand : ∀ qrep : Nat, C.QRepeats A qrep → _ := fun qrep hq =>
    EK_tri (C := C) (e := C.qEpsColl rtUp (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs))
      (f := fun k pk => probQROM (real C (bits _) A k pk)) fun k pk =>
        ⟨_, coll hC hA (bits _) (fun _ => trivial) k pk,
          hop_h3 hC (hA.bnd pk) hrt (hq pk) (n3 C pk) (sf C pk) k pk⟩
  have z := fun n : Nat => zeta_nn hrt (2 ^ e) (Rat.natCast_nonneg (a := n)) C.P.lam
  cases hgm : r.game <;> simp only [hgm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok ⊢
  · intro w f
    have w := W _ (qbnd_famRand hA) w
    have f := Fd _ (qbnd_famPick hA _) f fun pk => find_zero_pick _
    have t := rand _ (qrepeats_of_bounded hA)
    have r1 := t.finish (y := 1) (EK_nn _) w.1 w.2 (z _) (by decide) (one _)
    have r2 := t.finish (EK_nn _) w.1 w.2 (z _) (Rat.le_of_lt f.1) f.2
    rw [e1]
    rcases ok with ok | ok
    · exact Rat.le_trans (Rat.sub_right_le_iff_le_add.1 r1) (by rw [Rat.add_comm]; exact ok)
    · exact Rat.le_trans (Rat.sub_right_le_iff_le_add.1 r2) (by rw [Rat.add_comm]; exact ok)
  · intro w f ρ
    have w := W _ (qbnd_famPunct hA) w
    have f := Fd _ (qbnd_famFind hA) f fun pk => find_zero_punct
    have t := EK_tri (C := C) (e := C.qEpsColl rtUp (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs))
      (f := fun k pk => probQROM (real C (.pure ρ) A k pk)) fun k pk =>
        ⟨_, coll hC hA (.pure ρ) trivial k pk, hop_h3_det hC (hA.bnd pk) hrt (n3 C pk) (sf C pk) ρ k pk ([], [])⟩
    have r1 := t.finish (EK_nn _) w.1 w.2 (rt_pos hrt Rat.natCast_nonneg) (Rat.le_of_lt f.1) f.2
    rw [e2]
    exact Rat.le_trans (Rat.sub_right_le_iff_le_add.1 r1) (by rw [Rat.add_comm]; exact ok)
  · refine ⟨fun hq w => ?_, fun w => ?_⟩
    · have w := W _ (qbnd_famRand hA) w
      have r1 := (rand 1 hq).finish (y := 1) (EK_nn _) w.1 w.2 (z _) (by decide) (one _)
      rw [e1]
      exact Rat.le_trans (Rat.sub_right_le_iff_le_add.1 r1) (by rw [Rat.add_comm]; exact ok.1)
    · have w := W _ (qbnd_famFixed hA) w
      have t := EK_tri (C := C) (e := C.qEpsColl rtUp (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs)) (h := fun _ _ => 1)
        (f := fun k pk => avg fun ρ : C.Key => probQROM (real C (.pure ρ) A k pk)) fun k pk =>
          ⟨_, by
            have h1 := avg_mono fun ρ : C.Key => coll hC hA (.pure ρ) trivial k pk
            rwa [avg_add, avg_const] at h1,
            hop_h3_secret hC (hA.bnd pk) hrt (n3 C pk) (sf C pk) k pk⟩
      have r1 := t.finish (y := 1) (EK_nn _) w.1 w.2 (zeta_nn hrt _ (by decide) _) (by decide)
        (Rat.le_trans (expect_le _ fun _ => Rat.le_refl) (by decide +kernel))
      rw [e3]
      exact Rat.le_trans (Rat.sub_right_le_iff_le_add.1 r1) (by rw [Rat.add_comm]; exact ok.2)

theorem cc_amb {C : Ctx} {d} {F : C.QFam d (Bits × Bits)} {fin : C.Final (Bits × Bits)} {q qs a} (hC : C.OK)
    (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hi : C.P.em = true → C.advQInj (C.qInjAdv F fin) ≤ a) :
    avg (fun x => avg fun y => probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb fin ⟨x, y⟩))) ≤
      if C.P.em then a else C.qEpsAmb rtUp q qs := by
  cases hem : C.P.em
  · exact avg_le fun x => avg_le fun y => hop_amb_gen hC hem (hF _ _) rtUp_root fin _
  · exact Rat.le_trans (hop_amb_em hC hem) (hi hem)

theorem cc_epsEuf {C : Ctx} {d} {F : C.QFam d (Bits × Bits)} {q qs a} (hC : C.OK)
    (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hi : C.P.em = true → C.advQInj (C.qInjAdv F C.finEuf) ≤ a) :
    avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finEuf ⟨x, y⟩))) ≤
      ccE false C q qs + if C.P.em then a else C.qEpsAmb rtUp q qs := by
  have fs0 : 0 ≤ C.qEpsFS rtUp q qs := pow_two_nonneg _
  have x : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finEuf ⟨x, y⟩))) ≤
      avg (fun x => avg fun y => C.qEpsFS rtUp q qs +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb C.finEuf ⟨x, y⟩))) := by
    refine avg_mono fun x => avg_mono fun y => ?_
    by_cases h : ∀ k, C.validKey ⟨x, y⟩ k = false
    · rw [ind_true h, Rat.one_mul]; exact hop_fs hC (hF _ _) rtUp_root h
    · rw [ind_false h, Rat.zero_mul]; exact Rat.add_nonneg fs0 (hk_nonneg _)
  simp only [avg_add, avg_const] at x
  exact Rat.le_trans x (Rat.add_le_add_left.2 (cc_amb hC hF hi))

theorem qConcrete : QConcrete := by
  refine cc_rows false (fun C => C.qEufWith) (fun _ _ => hk_keyGen _) (fun _ _ _ => hk_keyGen _)
    (fun C A => ?_) (fun hC hA => hop_coll hC hA rtUp_root) (fun _ => noH3_finEuf) (fun _ => setFin_finEuf)
    fun hC hF hi _ => cc_epsEuf hC hF hi
  unfold advQEUFSecret; rw [hk_keyGen]; exact congrArg _ (funext fun kp => hk_bits _ _)

theorem qSufConcrete : QSufConcrete := by
  refine cc_rows true (fun C => C.qSufWith) (fun _ _ => hk_keyGen _) (fun _ _ _ => hk_keyGen _)
    (fun C A => ?_) (fun hC hA => suf_coll hC hA rtUp_root) (fun _ _ => noH3_finSuf) (fun _ _ => setFin_finSuf)
    fun {C d F q qs a} hC hF hi hs => ?_
  · unfold advQSUFSecret; rw [hk_keyGen]; exact congrArg _ (funext fun kp => hk_bits _ _)
  have fs0 : 0 ≤ C.qEpsFSSuf rtUp q qs := qEpsFSSuf_nn
  have x : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finSuf ⟨x, y⟩))) ≤
      avg (fun x => avg fun y => C.qEpsFSSuf rtUp q qs +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finSpr ⟨x, y⟩)) +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb C.finSuf ⟨x, y⟩))) := by
    refine avg_mono fun x => avg_mono fun y => ?_
    by_cases h : ∀ k, C.validKey ⟨x, y⟩ k = false
    · rw [ind_true h, Rat.one_mul]; exact suf_fs hC (hF _ _) rtUp_root h
    · rw [ind_false h, Rat.zero_mul]
      exact Rat.add_nonneg (Rat.add_nonneg fs0 (hk_nonneg _)) (hk_nonneg _)
  simp only [avg_add, avg_const] at x
  have s := Rat.le_trans (suf_spr (F := F) hC) hs
  have b := cc_amb hC hF hi
  simp only [ccE, ite_true]
  grind

end Faest
