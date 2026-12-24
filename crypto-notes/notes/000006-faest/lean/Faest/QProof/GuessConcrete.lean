import Faest.QProof.Concrete
import Faest.QMainGuess
/-! The concrete corollaries with A5 as a game. -/
namespace Faest
open Prog Ctx
section
variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {α : Type} {rt : Rat → Rat} {F : C.QFam d α} {fin : C.Final α}
theorem gc_omega (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt) {mode}
    {η g a₂ a ε : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.guessAdvOf F q qs ≤ g)
    (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 ∧ (C.P.tau * qs : Nat) * η < 1)
    (h : C.AdvLe qs mode η a₂ a F fin)
    (hε : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (fin ⟨x, y⟩))) ≤ ε) :
    0 < ccOmega C rt q qs mode η g a₂ a ε ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk))) ≤ ccOmega C rt q qs mode η g a₂ a ε ^ 2 := by
  have s := sim_bound hC hF h0 hρ hε
  have t5 : (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk))) ≤
      C.epsMult qs + 16 * (C.P.lam + 1) / 3 * ((1 + η) * ε + a) / (1 - (1 + η) * C.qRho) := by
    refine Rat.le_trans s (Rat.add_le_add_left.2 (div_le_div_right' (by grind)
      (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 h.2) ?_)))
    have := Rat.natCast_nonneg (a := C.P.lam); grind
  generalize hw5 : C.epsMult qs + 16 * (C.P.lam + 1) / 3 * ((1 + η) * ε + a) / (1 - (1 + η) * C.qRho) = w5 at t5
  have eI : C.qIdeal rt q qs η a ε = C.qEpsK + qs / 2 ^ C.P.lam + (rt w5 + C.qR5 rt q qs) ^ 2 := by
    rw [← hw5]; rfl
  have t3 : Tri ((EK C fun k pk => probQROM (C.G3 k pk (F (· == k) pk) (fin pk))) - (C.qEpsK + qs / 2 ^ C.P.lam))
      (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk)))
      (C.qR5 rt q qs) 1 := by
    intro t ht
    have := expect_mono_on (p := C.keyGen (S := Sig.empty)) keyGen_valid
      (f := fun kp => probQROM (C.G3 kp.1 kp.2 (F (· == kp.1) kp.2) (fin kp.2)))
      (g := fun kp => (1 + t) * probQROM (C.qSimGame (C.override (· == kp.1)) kp.2 (F (· == kp.1) kp.2) (fin kp.2))
        + ((C.qEpsK + qs / 2 ^ C.P.lam) + (1 + 1 / t) * (C.qR5 rt q qs * C.qR5 rt q qs * 1))) fun kp hk => by
        obtain ⟨x, h1, h2⟩ := hop_gate (fin := fin kp.2) hC (hF (· == kp.1) kp.2) hrt hk
        have := h2 t ht
        rw [hop_sim hC hk] at this
        grind
    rw [expect_add, expect_mul_left, expect_const] at this
    unfold EK; grind
  have b3 := t3.root hrt (EK_nn _) t5 (qR5_nn hrt)
  have b3' : (EK C fun k pk => probQROM (C.G3 k pk (F (· == k) pk) (fin pk))) ≤ C.qIdeal rt q qs η a ε := by
    rw [eI]; grind
  have t1 : Tri (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk)))
      (EK C fun k pk => probQROM (C.G2 k pk (F (· == k) pk) (fin pk))) (C.qR2 rt q qs g) 1 :=
    chal_avg hC hF hrt hg
  have u := treeStep_le hC.params (fun e => (hm e).1) h0 (qTreeAdv_trees (fin := fin) hF)
    (w := C.qIdeal rt q qs η a ε) (by rw [tree_lift]; exact b3')
  rw [tree_lift] at u
  have u2 := Rat.le_trans u (cc_step h0 (Rat.le_trans (EK_nn _) b3') hm h)
  have p := (hrt _ (Rat.le_trans (EK_nn _) u2)).1
  have p2 := qR2G_nn hrt hg
  exact ⟨by unfold ccOmega; grind, t1.root hrt (EK_nn _) u2 p2⟩

end

theorem gc_rows (suf : Bool) {fin : (C : Ctx) → C.Final (Bits × Bits)} {extra adv advDet advSecret}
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
    QRowsHoldG fin extra adv advDet advSecret := by
  intro r hr s T b C l hT mode hm e he A hA a a₂ Win Find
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
    fun F hF w => gc_omega hC hF hrt h0 hρ w.2.2.2 hm' w.1 (eps hC hF w.2.1 w.2.2.1)
  have Fd : ∀ F, (∀ sel pk, C.QBnd (F sel pk) (qBudget (2 ^ e) (2 ^ r.lqs)) (2 ^ r.lqs)) → Find F →
      (∀ pk, probQROM (C.G6 pk (F (fun _ => false) pk) (C.finBit pk)) = 0) →
      0 < ccF C r mode (2 ^ e) ∧ (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (C.finBit pk))) ≤
        ccF C r mode (2 ^ e) ^ 2 :=
    fun F hF w hz => gc_omega hC hF hrt h0 hρ w.2 hm' w.1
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

theorem qConcreteG : QConcreteG := by
  refine gc_rows false (fun C => C.qEufWith) (fun _ _ => hk_keyGen _) (fun _ _ _ => hk_keyGen _)
    (fun C A => ?_) (fun hC hA => hop_coll hC hA rtUp_root) (fun _ => noH3_finEuf) (fun _ => setFin_finEuf)
    fun {C d F q qs a} hC hF hi _ => ?_
  · unfold advQEUFSecret; rw [hk_keyGen]; exact congrArg _ (funext fun kp => hk_bits _ _)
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

theorem qSufConcreteG : QSufConcreteG := by
  refine gc_rows true (fun C => C.qSufWith) (fun _ _ => hk_keyGen _) (fun _ _ _ => hk_keyGen _)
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
