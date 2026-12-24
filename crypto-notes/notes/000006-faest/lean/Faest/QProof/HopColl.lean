import Faest.QProof.HopCollB
import Faest.QProof.Rec
import Faest.QProof.Es
import Faest.QProof.Run
/-! The collision hop. -/
namespace Faest
open Prog hiding pure bind
open HC
namespace Ctx
variable {C : Ctx}

theorem ev_oracles (H : Fn C.P.M) (rho : Prog C.O C.Key) (k pk x) (s : C.Log)
    (F : C.WSig.R x × List Bits → Rat) :
    (C.qOracles rho k pk x (s.map (·.1))).ev H F =
      (C.logOracles (C.realT rho k pk) k pk x s).ev H fun r => F (r.1, r.2.map (·.1)) := by
  cases x with
  | ro q => rfl
  | sign msg =>
    have e := fun ρ => congrArg (fun p : Prog C.O (Option Bits) =>
      p.ev H fun σ => F (σ, msg :: s.map (·.1))) (hc_sign_eq (C := C) k pk msg ρ)
    simp only [HC.ev_bind] at e
    simp only [qOracles, logOracles, realT, HC.ev_bind]
    exact (congrArg (rho.ev H) (funext fun ρ => e ρ)).trans rfl

theorem runK_oracles {d α} (H : Fn C.P.M) (rho : Prog C.O C.Key) (k pk) (p : QProg C.WSig C.P.M d α)
    (s : C.Log) (ψ) (K : α × List Bits → QState d → Rat) :
    (p.simulate (C.qOracles rho k pk) (fun _ _ => none) (s.map (·.1))).runK H ψ K =
      (p.simulate (C.logOracles (C.realT rho k pk) k pk) (fun _ _ => none) s).runK H ψ
        fun r => K (r.1, r.2.map (·.1)) := by
  induction p generalizing s ψ with
  | pure a => rfl
  | unif n kk ih => exact avg_congr fun i => ih i s ψ
  | gate U _ kk ih => exact ih s _
  | measure b kk ih => simp only [QProg.simulate, QProg.runK, ih]
  | qquery x put _ kk ih => exact ih s _
  | query x kk ih =>
    simp only [QProg.simulate, HC.runK_bind, HC.runK_ofProg]
    exact (ev_oracles H rho k pk x s _).trans (congrArg _ (funext fun r => ih r.1 r.2 ψ))

/-- The real signer with its log, followed by an arbitrary final program. -/
def logFin (C : Ctx) {d α} (rho : Prog C.O C.Key) (k : C.Key) (pk : PK C.P) (B : QProg C.WSig C.P.M d α)
    (f : α → C.Log → Prog C.O Bool) : QProg C.O C.P.M d Bool :=
  (B.simulate (C.logOracles (C.realT rho k pk) k pk) (fun _ _ => none) []).bind fun r => .ofProg (f r.1 r.2)

/-- If `bad` accepts only when the log of the run contains a collision, it accepts rarely. -/
theorem logFin_coll {d α} {B : QProg C.WSig C.P.M d α} {q qs rt} (hB : C.QBnd B q qs) (hrt : IsRoot rt)
    {rho : Prog C.O C.Key} (hr : rho.AtMost (fun _ => true) 0) (k pk) (bad : α → C.Log → Prog C.O Bool)
    (hcnt : ∀ t, collTag t → ∀ a s, (bad a s).AtMost (hasTag t) 2)
    (hleaf : ∀ H a s c, C.LInv pk c s → AL H (bad a s) c fun b c' => b = true → C.CollP c') :
    probQROM (C.logFin rho k pk B bad) ≤ C.qEpsColl rt q qs := by
  have cnt : ∀ t, collTag t →
      (C.logFin rho k pk B bad).AtMost (fun x : Query => x.tag = t) (·.tag = t) (q t + qs + 2) := fun t ht => by
    have := QProg.atMost_simulate (ov := fun _ _ => none) (hc_logOracles ht hr k pk) (hB.1 t) hB.2 []
    rw [Nat.one_mul] at this
    exact this.bind (n' := 2) fun r => QProg.atMost_ofProg (hcnt t ht _ _)
  have leaf : ∀ H, (C.logFin rho k pk B bad).AllLog H [] fun b c => b = true → C.CollP c := fun H =>
    allLog_simulate H _ k pk _ _ _ (fun r c hc => (allLog_ofProg ..).2 (hleaf H _ _ c hc)) [] []
      fun _ h => absurd h List.not_mem_nil
  unfold qEpsColl
  simp only []
  generalize hn : (q .H20 + qs + 2) + (q .H21 + qs + 2) + (q .H22 + qs + 2) = n
  have pos : ∀ l : Nat, (0 : Rat) ≤ (n : Rat) / 2 ^ l := fun l =>
    step_div_nn Rat.natCast_nonneg (step_two_pow_pos l)
  have pos5 : ∀ l : Nat, (5 : Rat) * ((n : Rat) / 2 ^ l) = 5 * n / 2 ^ l := fun l => by
    simp only [Rat.div_def, Rat.mul_assoc]
  have h1 : ∀ t ∈ [Tag.H20, .H21, .H22], 0 < rt (5 * n / 2 ^ C.collLen t) ∧
      5 * ((n : Rat) / 2 ^ C.collLen t) ≤ rt (5 * n / 2 ^ C.collLen t) * rt (5 * n / 2 ^ C.collLen t) :=
    fun t _ => by
      rw [pos5]; exact hrt _ (by rw [← pos5]; exact Rat.mul_nonneg (by decide) (pos _))
  have h := record (tags := [.H20, .H21, .H22]) (by decide) (recP_coll (C := C) n) h1
    (hrt _ (pos _)) (C.logFin rho k pk B bad) (fun t => q t + qs + 2)
    (fun t ht => cnt t (by simpa [collTag] using ht))
    (by simp only [List.map, List.sum_cons, List.sum_nil]; omega) leaf
  refine Rat.le_trans h (step_le_of_eq ?_)
  simp only [lsum, collLen]
  congr 1
  grind

/-- The generic collision hop: `G` is any game whose value for a fixed oracle is that of `logFin … win`. -/
theorem hop_coll_gen {d α} {B : QProg C.WSig C.P.M d α} {q qs rt} (hB : C.QBnd B q qs) (hrt : IsRoot rt)
    {rho : Prog C.O C.Key} (hr : rho.AtMost (fun _ => true) 0) (k pk) (G : QProg C.O C.P.M d Bool)
    (win bad : α → C.Log → Prog C.O Bool) (fin : α → C.View → Prog C.O Bool)
    (hG : ∀ H ψ, G.run H ψ b2r ≤ (C.logFin rho k pk B win).run H ψ b2r)
    (hcnt : ∀ t, collTag t → ∀ a s, (bad a s).AtMost (hasTag t) 2)
    (hleaf : ∀ H a s c, C.LInv pk c s → AL H (bad a s) c fun b c' => b = true → C.CollP c')
    (hsplit : ∀ H a s, (win a s).ev H b2r ≤ (bad a s).ev H b2r +
      (fin a (s.map (·.2))).ev H fun ok => b2r (ok && C.noClash s)) :
    probQROM G ≤ C.qEpsColl rt q qs + probQROM (C.G0c rho k pk B fin) := by
  have mul : ∀ (H : Fn C.P.M) (p : Prog C.O Bool) (f : Bool → Rat) (c : Rat),
      p.ev H (fun b => f b * c) = p.ev H f * c := fun H p f c => by
    induction p with
    | pure a => rfl
    | unif n kk ih => simp only [Prog.ev, ih, avg_mul_right]
    | query x kk ih => exact ih _
  have split : ∀ H ψ, G.run H ψ b2r ≤
      (C.logFin rho k pk B bad).run H ψ b2r + (C.G0c rho k pk B fin).run H ψ b2r := fun H ψ => by
    refine Rat.le_trans (hG H ψ) ?_
    simp only [logFin, G0c, logGame, QProg.run, HC.runK_bind, HC.runK_ofProg, HC.ev_bind]
    refine runK_le_add H _ ψ fun r χ => ?_
    have := Rat.mul_le_mul_of_nonneg_right (hsplit H r.1 r.2) (qnorm_nn χ)
    simp only [Prog.ev, Bool.not_true, Bool.false_or]
    rw [mul, mul, mul H _ fun ok => b2r (ok && C.noClash r.2)]
    grind
  obtain ⟨N1, h1⟩ := exists_within G
  obtain ⟨N2, h2⟩ := exists_within (C.logFin rho k pk B bad)
  obtain ⟨N3, h3⟩ := exists_within (C.G0c rho k pk B fin)
  obtain ⟨L, _, hL⟩ := exists_covers (N1 + N2 + N3)
  have hc := logFin_coll hB hrt hr k pk bad hcnt hleaf
  rw [probQROM_eq (h2 L fun x e => hL x (by omega))] at hc
  rw [probQROM_eq (h1 L fun x e => hL x (by omega)), probQROM_eq (h3 L fun x e => hL x (by omega))]
  have := Es_mono (L := L) (H := fun _ => 0) fun H => split H (qinit _)
  rw [Es_add] at this
  unfold E0 at *
  grind

end Ctx
open Ctx
theorem hop_coll {C : Ctx} {A : C.QForger} {q : Tag → Nat} {qs : Nat} {rt : Rat → Rat}
    (hC : C.OK) (hA : C.QBounded A q qs) (hrt : IsRoot rt) (rho : Prog C.O C.Key)
    (hr : rho.AtMost (fun _ => true) 0) (k pk) :
    probQROM (C.qEufWith rho A k pk) ≤
      C.qEpsColl rt q qs + probQROM (C.G0c rho k pk (A.run pk) (C.finEuf pk)) := by
  have _ := hC
  refine hop_coll_gen (B := A.run pk) (hA pk) hrt hr k pk _
    (fun r s => (C.verifyBits pk r.1 r.2).bind fun ok => .pure (ok && !(s.map (·.1)).contains r.1))
    (fun r s => (C.verifyBits pk r.1 r.2).bind fun _ => (C.chals pk r.1 (Signature.read C.P r.2)).bind fun x =>
      .pure (!(s.map (·.1)).contains r.1 && !(C.freshIn s x && C.noClash s))) _
    (fun H ψ => ?_) (fun t ht r s => (hc_verifyBits ht ..).bind (m := 1) fun _ => (hc_chals ht ..).map _)
    (fun H r s c hc => ?_) fun H r s => ?_
  · have e := runK_oracles H rho k pk (A.run pk) [] ψ
    simp only [List.map_nil] at e
    simp only [qEufWith, logFin, QProg.run, HC.runK_bind, e, bind_eq, pure_eq]
    exact Rat.le_refl
  · refine AL.skip _ fun _ c1 s1 => AL.bind ?_
    refine (al_chals H pk _ _ c1).mono_ext fun x c2 s2 e => ?_
    intro hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact coll_leaf (hc.mono fun _ z => s2 (s1 z)) e hb.1 hb.2
  · simp only [finEuf, bind_eq, pure_eq, HC.ev_bind]
    rw [← HC.ev_add]
    refine HC.ev_mono H _ fun ok => ?_
    rw [← HC.ev_add, ← HC.ev_coins H (C.chals pk r.1 (Signature.read C.P r.2)) (Prog.ev H _ _)]
    refine HC.ev_mono H _ fun x => ?_
    show b2r _ ≤ b2r _ + b2r ((ok && C.freshIn s x) && C.noClash s)
    cases ok <;> cases (s.map (·.1)).contains r.1 <;> cases C.freshIn s x <;> cases C.noClash s <;>
      simp [b2r] <;> decide +kernel

end Faest
