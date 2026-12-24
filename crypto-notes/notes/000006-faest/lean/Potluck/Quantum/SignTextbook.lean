import Potluck.Spec.QuantumSignSanity
import Potluck.Quantum.SanityWin
import Faest.QProof.TreeMuQA
/-! The textbook games against quantum forgers are special cases of `qPreGame`. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx
variable {C : Ctx}

theorem qcma_simulate {α : Type} {d} (det k pk) (X : QProg C.WSig C.P.M d α) (s : PreState C) :
    X.simulate (cmaOracles C det k pk) (fun _ _ => none) (encAll s.signed) =
      ((X.lift (ofCmaQuery C det)).simulate (C.preOracles k pk) (fun _ _ => none) s).bind fun r => .pure (r.1, encAll r.2.signed) := by
  induction X generalizing s with
  | pure a => rfl
  | unif n f ih => simp only [QProg.simulate, QProg.lift, QProg.bind, ih]
  | gate U h f ih => simp only [QProg.simulate, QProg.lift, QProg.bind, ih]
  | measure b f ih => simp only [QProg.simulate, QProg.lift, QProg.bind, ih]
  | qquery x put h f ih => simp only [QProg.simulate, QProg.lift, QProg.bind, ih]
  | query q f ih =>
    have e := cma_simulate det k pk (ask (S := C.WSig) q) s
    rw [simulate_ask (S := C.WSig), lift_ask (S := C.WSig)] at e
    simp only [QProg.simulate, QProg.lift, QProg.simulate_bind, QProg.simulate_ofProg, QProg.bind_assoc, e, QProg.ofProg_bind,
      QProg.ofProg_pure, QProg.pure_bind, ih]

theorem qcma_eq (strong det) (A : C.QForger) : qCmaGame C strong det A = C.qPreGame strong (ofQCma C det A) := by
  unfold qCmaGame qPreGame ofQCma
  congr 1; funext kp
  have e := qcma_simulate det kp.1 kp.2 (A.run kp.2) {}
  simp only [show encAll (C := C) [] = [] from rfl] at e
  simp only [e, QProg.bind_assoc, QProg.pure_bind, isFresh_eq]

theorem randomised_ofQCma (A : C.QForger) : Sign.randomised C (ofQCma C true A) = ofQCma C false A := by
  simp only [Sign.randomised, ofQCma, qlift_lift]
  congr 1; funext pk; congr 1; funext q
  cases q <;> rfl

theorem qTextbook : QTextbook := fun C strong => by
  refine ⟨fun A => ⟨by rw [qcma_eq]; rfl, by rw [qcma_eq, randomised_ofQCma]; rfl, fun q qs hA => ?_, fun n h pk msg => ?_⟩, fun det A => ?_⟩
  · have ro := fun pk t => QProg.AtMost.lift (S := C.WSig) (S' := C.PreSig) (P := PreQ.isRO t)
      (atMost_ofCmaQuery true (fun _ => rfl) (fun _ _ => rfl)) ((hA pk).1 t)
    exact ⟨fun pk => ro pk _, fun n hn pk => ⟨fun t => (ro pk t).mono (hn t),
      QProg.AtMost.lift (S := C.WSig) (S' := C.PreSig) (atMost_ofCmaQuery true (fun _ => rfl) (fun _ _ => rfl)) (hA pk).2,
      QProg.AtMost.lift (S := C.WSig) (S' := C.PreSig) (atMost_ofCmaQuery (p := fun _ => false) true (fun _ => rfl) (fun _ _ => rfl))
        (QProg.atMost_false _ _)⟩⟩
  · exact QProg.AtMost.lift (S := C.WSig) (S' := C.PreSig) (atMost_ofCmaQuery true (fun _ => rfl) (fun _ _ => rfl)) (h pk msg)
  · rw [← probQROM_ofProg]
    simp only [qCmaGame, ext_ofProg_simulate, ext_ofProg_bind]; rfl

theorem prob_and {m} (a b : Prog (RO m) Bool) :
    probROM a + probROM b - 1 ≤ probROM (a.bind fun x => if x then b else .pure false) := by
  obtain ⟨L, _, _, ha, hb⟩ := exists_list (QProg.ofProg (a.bind fun _ => b) : QProg (RO m) m 1 Bool)
    (QProg.ofProg (b.bind fun _ => a.bind fun x => if x then b else .pure false) : QProg (RO m) m 1 Bool) 0
  have left : ∀ {α β : Type} {p : Prog (RO m) α} {f : α → Prog (RO m) β}, (p.bind f).Within L → p.Within L ∧ ∃ x, (f x).Within L := by
    intro α β p f h
    induction p with
    | pure x => exact ⟨trivial, x, h⟩
    | unif n k ih => exact ⟨fun i => (ih i (h i)).1, (ih 0 (h 0)).2⟩
    | query q k ih => exact ⟨⟨h.1, fun r => (ih r (h.2 r)).1⟩, (ih 0 (h.2 0)).2⟩
  obtain ⟨wb, _, wc⟩ := left (within_ofProg.1 hb)
  rw [probROM_eq_Es (left (within_ofProg.1 ha)).1, probROM_eq_Es wb, probROM_eq_Es wc]
  unfold E0
  rw [← Es_add, ← Es_const L 1 fun _ => 0, ← Es_sub]
  refine Es_mono fun H => ?_
  have u : b.ev H b2r ≤ 1 := Prog.ev_le _ _ fun x => (b2r_range x).2
  rw [Prog.ev_bind, ← Prog.ev_const H a (b.ev H b2r), Rat.sub_eq_add_neg, ← Prog.ev_const H a (-1), ← Prog.ev_add, ← Prog.ev_add]
  refine Prog.ev_mono _ _ fun x => ?_
  generalize hy : b.ev H b2r = y at u
  cases x <;> simp only [b2r, ite_true, ite_false, Bool.false_eq_true, Prog.ev_pure, hy] <;> grind

/-- Sign and verify. -/
def round (C : Ctx) (k : C.Key) (pk : PK C.P) (msg : Bits) (ρ : C.Key) : Prog C.O Bool :=
  (C.sign' k pk msg ρ).bind fun σ => C.verifyBits' pk msg ((σ.map Signature.toBits).getD [])

theorem round_wins {ε} (h : Fine C ε) {k pk} (hk : C.validKey pk k = true) (msg ρ) : 1 - ε ≤ probROM (round C k pk msg ρ) := by
  simp only [round, probROM_eq, wp_bind]; exact (h.sign hk _ _).verify

theorem verify_empty (hl : C.P.sigLen ≠ 0) (pk msg) : C.verifyBits' pk msg [] = .pure false := by
  have : Signature.parse C.P [] = none := Signature.parse_eq_none.2 (Ne.symm hl)
  simp only [Ctx.verifyBits', this]

theorem checker_game (hl : C.P.sigLen ≠ 0) (find strong det) : probQROM (qCmaGame C strong det (checker C find)) =
    probROM (C.keyGen.bind fun kp => (C.pickRho det).bind fun ρ => (round C kp.1 kp.2 [] ρ).bind fun x =>
      if x then round C (find kp.2) kp.2 [false] 0 else .pure false) := by
  refine ((qTextbook C strong).2 det _).trans (congrArg _ ?_)
  have e (k pk s) {α : Type} (p : Prog C.O α) := simulate_lift_fwd (g := fun q => ask (S := C.WSig) (.ro q))
    (h := cmaOracles C det k pk) (s := s) (fun _ => rfl) p
  simp only [cmaGame, bind_eq, pure_eq, simulate_bind]
  congr 1; funext kp
  rw [simulate_ask (S := C.WSig)]
  simp only [cmaOracles, round, bind_eq, pure_eq, bind_assoc', pure_bind', e]
  congr 1; funext ρ; congr 1; funext σ; congr 1; funext ok
  cases ok
  · simp [verify_empty hl]
  · simp only [ite_true, simulate_bind, e, simulate_pure, bind_assoc', pure_bind']
    cases strong <;> simp

theorem signerAnswers : SignerAnswers := fun s T b hT => by
  have h := fine s T b hT
  have hl : (faest s T b).P.sigLen ≠ 0 := by show s.params.sigLen ≠ 0; cases s <;> decide
  generalize faest s T b = C at *
  refine ⟨C.findKey, fun strong det => ⟨?_, ?_⟩⟩
  · rw [checker_game hl, probROM_eq, wp_bind]
    refine dice_keyGen.le_wp fun kp hk => ?_
    have one : ∀ ρ, 1 - 2 * (1 / 2) ^ 4096 ≤ probROM ((round C kp.1 kp.2 [] ρ).bind fun x =>
        if x then round C (C.findKey kp.2) kp.2 [false] 0 else .pure false) := fun ρ => by
      have a := round_wins h hk [] ρ
      have b := round_wins h (findKey_valid hk) [false] 0
      refine Rat.le_trans ?_ (prob_and _ _)
      generalize ((1 : Rat) / 2) ^ 4096 = ε at *
      clear h; grind
    simp only [probROM_eq] at one
    rw [wp_bind]
    refine (Dice.of_all (P := fun _ => True) ?_ (all_of_forall (fun _ => trivial) _)).le_wp fun ρ _ => one ρ
    cases det
    · exact noQ_bits _
    · trivial
  · refine (prob_eq_classical (q := .pure false) fun H => ?_).trans rfl
    simp only [qCmaGame, replayer, QProg.run, QProg.simulate, QProg.bind_assoc, QProg.pure_bind, runK_ofProg_bind, runK_ofProg, cmaOracles,
      bind_eq, pure_eq, Prog.ev_bind, Prog.ev_pure]
    refine (congrArg _ (funext fun kp => (congrArg _ (funext fun ρ => (congrArg _ (funext fun σ => ?_)).trans
      (Prog.ev_const ..))).trans (Prog.ev_const ..))).trans (Prog.ev_const ..)
    cases σ
    · simp [verify_empty hl, b2r]
    · cases strong <;> simp [b2r]

end Faest.Quantum.Sanity
