import Faest.QProof.IcmPinsForge
import Faest.QProof.IcmForge
import Faest.QProof.IcmTree
import Faest.QProof.IcmForgeSane
/-! Further statements that fix the budgets, the rows and the game for A2*. -/
namespace Faest.QI.Pins
open Prog hiding pure bind
open Ctx Forge

theorem qCipherCases : QCipherCases := fun _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ => ⟨fun h r => ⟨h.1 r, h.2 r⟩, fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩⟩,
    fun _ _ => ⟨⟨fun h r => ⟨h.1 r, h.2.2 r⟩, fun h => ⟨fun r => (h r).1, Nat.le_add_left .., fun r => (h r).2⟩⟩,
      fun h => absurd h.2.1 (by decide)⟩,
    fun _ _ _ => Iff.rfl,
    fun _ _ => ⟨fun h r => ⟨h.1 r, h.2 r⟩, fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩⟩,
    fun _ _ _ _ => by simp [QProg.Calls, QProg.AtMost],
    fun _ _ => ⟨fun h r => ⟨h.1 r, h.2 r⟩, fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩⟩⟩

theorem followsCases : FollowsCases := fun C d α B k δs h hk => by
  induction B with
  | pure a => exact hk a
  | unif _ f ih => exact fun i => ih i (h i)
  | gate _ _ f ih => exact ih h
  | measure _ f ih => exact fun i => ih i (h i)
  | qquery x put e f ih =>
    simp only [QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h
    exact ih h
  | query q f ih =>
    cases q with
    | ro q => exact fun r => ih r (h r)
    | new mu δ => exact absurd h.1 (by decide)

theorem qIForgerInterleaves : QIForgerInterleaves := fun C q qs => by
  refine ⟨fun _ _ _ => ⟨rfl, HEq.rfl⟩, fun B X hB hX pk => ⟨fun t => ?_, ?_, ?_⟩⟩
  · refine QProg.AtMost.bind (n' := 0) (a := (B.run pk).blind) (f := X) ?_ fun r => ?_
    · exact (blind_atMost _ _ (fun _ => rfl) _ _ _).2 ((hB pk).1 t)
    · exact atMost_weaken (fun q e => by cases q <;> first | rfl | cases e) (fun _ _ => rfl) (hX r).2
  · refine QProg.AtMost.bind (n' := 0) (a := (B.run pk).blind) (f := X) ?_ fun r => ?_
    · exact (blind_atMost _ _ (fun _ => rfl) _ _ _).2 (hB pk).2
    · exact atMost_weaken (fun q e => by cases q <;> first | rfl | cases e) (fun _ _ => rfl) (hX r).2
  · have := calls_bind (calls_blind (κ := C.P.lam) (n := 128) (B.run pk)) fun r => (hX r).1
    rwa [Nat.zero_add, Nat.zero_add] at this

theorem qIdealRowsFurther : QIdealRowsFurther := fun fin adv advDet advSecret h s T b hT A => by
  have lq (r : QRow) (a b' c) (e : r.lq = (some a, b', c)) (l) :
      r.logQ l = some (if l = 128 then a else if l = 192 then b' else c) := by
    unfold QRow.logQ; rw [e]; split <;> rfl
  have g (r : QRow) (hr : r ∈ qRows) (hp : r.prp = false) (a b' c) (e : r.lq = (some a, b', c)) :=
    h r hr hp s T b hT _ (lq r a b' c e _) A
  have two : ((2 : Nat) : Rat) = 2 := rfl
  refine ⟨fun hA h1 h2 ρ => ?_, fun hA => ?_, fun hA h1 h2 ρ => ?_, fun hA => ?_, fun hA => ?_, fun hA h1 h2 ρ => ?_,
    fun hA => ?_, fun hA h1 h2 ρ => ?_, fun hA => ?_, fun hA => ?_, fun hA h1 h2 ρ => ?_⟩
  · have := g qRows[1] (List.getElem_mem _) rfl _ _ _ rfl hA h1 h2 (toBits ρ)
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.target, ite_self, Rat.pow_one, QIForger.avg, ofBits_toBits] at this
    simp only [two]
    exact this
  · have := g qRows[3] (List.getElem_mem _) rfl _ _ _ rfl hA
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.adv, QRow.target, QRow.eta, ite_self, Rat.pow_one] at this
    simp only [two]
    exact this
  · have := g qRows[4] (List.getElem_mem _) rfl _ _ _ rfl hA h1 h2 (toBits ρ)
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.target, ite_self, Rat.pow_one, QIForger.avg, ofBits_toBits] at this
    simp only [two]
    exact this
  · have := g qRows[5] (List.getElem_mem _) rfl _ _ _ rfl hA
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.adv, QRow.target, QRow.eta, ite_self, Rat.pow_one] at this
    simp only
    exact this
  · have := g qRows[6] (List.getElem_mem _) rfl _ _ _ rfl hA
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.adv, QRow.target, QRow.eta, ite_self] at this
    simp only [Rat.natCast_pow, two]
    exact this
  · have := g qRows[7] (List.getElem_mem _) rfl _ _ _ rfl hA h1 h2 (toBits ρ)
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.target, ite_self, QIForger.avg, ofBits_toBits] at this
    simp only [Rat.natCast_pow, two]
    exact this
  · have := g qRows[8] (List.getElem_mem _) rfl _ _ _ rfl hA
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.adv, QRow.target, QRow.eta, ite_self, Rat.pow_one] at this
    simp only [two, ite_self]
    exact this
  · have := g qRows[9] (List.getElem_mem _) rfl _ _ _ rfl hA h1 h2 (toBits ρ)
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.target, ite_self, Rat.pow_one, QIForger.avg, ofBits_toBits] at this
    simp only [two]
    exact this
  · have := g qRows[10] (List.getElem_mem _) rfl _ _ _ rfl hA
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.adv, QRow.target, QRow.eta, ite_self, Rat.pow_one] at this
    simp only [ite_self]
    exact this
  · have := g qRows[15] (List.getElem_mem _) rfl _ _ _ rfl hA
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.adv, QRow.target, QRow.eta, ite_self] at this
    simp only [Rat.natCast_pow, two, ite_self]
    exact this
  · have := g qRows[16] (List.getElem_mem _) rfl _ _ _ rfl hA h1 h2 (toBits ρ)
    simp only [qRows, List.getElem_cons_succ, List.getElem_cons_zero, QRow.target, QIForger.avg, ofBits_toBits] at this
    simp only [Rat.natCast_pow, two]
    exact this

theorem real_to {C : Ctx} {d} (E : C.Ciph) (B : QProg C.TreeSig C.P.M d Bool) :
    (B.lift (treeTo E)).lift (C.withE E).treeReal = B.lift (C.treeRealE E) ∧
    (B.lift (treeTo E)).lift (C.withE E).treeIdeal = B.lift C.treeIdeal := by
  constructor <;> rw [qlift_lift] <;> congr 1 <;> funext q <;> cases q
  · exact lift_ask (S := (C.withE E).TreeSig) _ (.ro _)
  · simp only [treeTo, lift_bind, lift_pure]; erw [lift_ask]; rfl
  · exact lift_ask (S := (C.withE E).TreeSig) _ (.ro _)
  · simp only [treeTo, lift_bind, lift_pure]; erw [lift_ask]
    simp only [treeIdeal, bind_eq, pure_eq, bind_assoc', pure_bind']; rfl

theorem forQReductions {C : Ctx} (hP : ParamsOK C.P) {A : C.QIForger} {q qs} (hA : A.Bounded q qs) {P}
    (h : ∀ α F fin, FamOK C (fun E => F _ (A.given E)) q qs → FinOK C fin → P α F fin) : ForQReductions P := by
  refine ⟨fun F hF fin hf => h _ F fin ?_ ?_, fun n F hF => h _ F _ ?_ fin_bit⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  · rcases hF with rfl | rfl | rfl
    · exact fam_rand hA
    · exact fam_punct hA
    · exact fam_fixed hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact fin_euf hP
    · exact fin_suf hP
  · rcases hF with rfl | rfl
    · exact fam_pick hA n
    · exact fam_find hA

theorem qTreeReductions : QTreeReductions := fun s T b hT A q qs hA h64 => by
  have hC := faest_OK s T b hT
  have ha := admissible_zero s T b
  have tr := qIdealTree s T b
  have mu := qIdealMU s T b
  generalize faest s T b = C at *
  refine forQReductions hC.params hA fun _ F fin f1 f2 => ?_
  obtain ⟨B, e, c1, c2, c3⟩ := tree_adv hC.params ha f1 f2
  refine ⟨?_, fun l => ?_⟩
  case refine_2 =>
    obtain ⟨B', e', d1, d2, d3, d4⟩ := mu_adv hC.params c1 c2 c3 l
    have := (mu _ B' _ _ _ _ d1 d2 d3).2 h64 d4
    simp only [qicmProb, (e' _).1, (e' _).2, e] at this
    exact this
  have := (tr _ B _ _ _ c1 c2 c3).2 h64
  have r E := real_to E (B.given E)
  have r1 := congrArg icm (funext fun E => congrArg probQROM ((congrArg (QProg.lift _) (e E)).symm.trans (r E).1))
  have r2 := congrArg icm (funext fun E => congrArg probQROM ((congrArg (QProg.lift _) (e E)).symm.trans (r E).2))
  unfold qicmProb at this
  rw [← r1, ← r2] at this
  exact this

theorem qIdealValuesRows : QIdealValuesRows := fun s T b => by
  show let C := faest s (Levels.T0 _) false
    let c (q qs : Nat) := q * q + C.work 0 qs + (qs + 2) * C.W
    (∀ r ∈ qRows, r.prp = false → ∀ e ∈ (r.logQ C.P.lam).toList, 40 ≤ e →
      C.qidealMu (2 ^ e) (c (2 ^ e) (2 ^ r.lqs) + 2 ^ r.lqs * C.W) ≤ r.adv r.lf C.P.lam (2 ^ e) ∧
      C.qidealTree (2 ^ e) (c (2 ^ e) (2 ^ r.lqs)) ≤ r.adv r.lf C.P.lam (2 ^ e)) ∧
    (s = .f128s → (2 ^ 14 * 2 ^ 58 + 2 ^ 86) / 2 ^ 128 < C.qidealTree (2 ^ 29) (c (2 ^ 29) (2 ^ 64)))
  clear T
  refine ⟨by cases s <;> decide +kernel, fun h => ?_⟩
  subst h; decide +kernel

section
variable {S S' : Sig} {m d : Nat} {α β σ : Type}

def Out (P : α → Prop) : QProg S m d α → Prop
  | .pure a => P a
  | .unif _ k | .query _ k | .measure _ k => ∀ r, Out P (k r)
  | .gate _ _ k | .qquery _ _ _ k => Out P k

theorem Out.bind {P : α → Prop} {Q : β → Prop} {B : QProg S m d α} {f : α → QProg S m d β} (h : Out P B)
    (k : ∀ a, P a → Out Q (f a)) : Out Q (B.bind f) := by
  induction B with
  | pure a => exact k a h
  | unif _ _ ih | query _ _ ih | measure _ _ ih => exact fun r => ih r (h r)
  | gate _ _ _ ih | qquery _ _ _ _ ih => exact ih h

theorem out_true (B : QProg S m d α) : Out (fun _ => True) B := by
  induction B with
  | pure a => trivial
  | unif _ _ ih | query _ _ ih | measure _ _ ih => exact ih
  | gate _ _ _ ih | qquery _ _ _ _ ih => exact ih

theorem Out.simulate {P : α → Prop} {B : QProg S m d α} (h : Out P B) (g : (q : S.Q) → σ → Prog S' (S.R q × σ)) (ov s) :
    Out (fun r => P r.1) (B.simulate g ov s) := by
  induction B generalizing s with
  | pure a => exact h
  | unif _ _ ih | measure _ _ ih => exact fun r => ih r (h r) s
  | query _ _ ih => exact (out_true _).bind fun r _ => ih r.1 (h r.1) r.2
  | gate _ _ _ ih | qquery _ _ _ _ ih => exact ih h s

theorem Out.allH {P : α → Prop} {B : QProg (RO m) m d α} (h : Out P B) (H) : B.AllH H P := by
  induction B with
  | pure a => exact h
  | unif _ _ ih | measure _ _ ih => exact fun r => ih r (h r)
  | query _ _ ih => exact ih _ (h _)
  | gate _ _ _ ih | qquery _ _ _ _ ih => exact ih h

theorem Out.punct {C : Ctx} {P : α → Prop} {B : QProg C.WSig C.P.M d α} (h : Out P B) (sel) :
    Out (fun r => ∀ a, r = some a → P a) (C.punct sel B) := by
  induction B with
  | pure a => exact fun _ e => Option.some.inj e ▸ h
  | unif _ _ ih | measure _ _ ih => exact fun r => ih r (h r)
  | query q _ ih =>
    cases q with
    | ro q => simp only [Ctx.punct]; split; exact nofun; exact fun r => ih r (h r)
    | sign _ => exact fun r => ih r (h r)
  | gate _ _ _ ih => exact ih h
  | qquery _ _ _ _ ih => intro r; cases r; exact ih h; exact nofun

theorem out_find {C : Ctx} {B : QProg C.WSig C.P.M (d + 1) α} (h : B.AtMost (WQ.isRO .H3) (fun _ => true) 0) (sel) :
    Out (·.isNone = false) (C.punct sel B) ∧ ∀ i, Out (· = false) (C.pick sel B i) := by
  induction B with
  | pure a => exact ⟨rfl, fun _ => rfl⟩
  | unif _ _ ih | measure _ _ ih => exact ⟨fun r => (ih r (h r)).1, fun i r => (ih r (h r)).2 i⟩
  | query q _ ih =>
    cases q with
    | ro q =>
      have e : ¬q.tag = .H3 := fun e => by simp [QProg.AtMost, WQ.isRO, e] at h
      simp only [QProg.AtMost, WQ.isRO, e, decide_false, Bool.false_eq_true, ite_false] at h
      simp only [Ctx.punct, Ctx.pick, hitsKey, e, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ⟨fun r => (ih r (h r)).1, fun i r => (ih r (h r)).2 i⟩
    | sign _ => exact ⟨fun r => (ih r (h r)).1, fun i r => (ih r (h r)).2 i⟩
  | gate _ _ _ ih => exact ih h
  | qquery _ _ _ _ ih =>
    simp only [QProg.AtMost] at h
    rw [ite_eq_left (List.any_eq_true.2 ⟨0, List.mem_finRange _, rfl⟩)] at h
    exact absurd h.1 (by decide)

theorem game_false {C : Ctx} {P : α → Prop} {B : QProg C.WSig C.P.M d α} (h : Out P B) {fin : α → C.View → Prog C.O Bool}
    (hf : ∀ a v, P a → All (· = false) (fin a v)) (ov pk H) : (C.qSimGame ov pk B fin).AllH H (· = false) :=
  QProg.allH_bind.2 (QProg.AllH.mono ((h.simulate _ _ _).allH H) fun _ e => QProg.allH_ofProg.2 (allH_qrun (hf _ _ e)))
end

theorem qBusyForger : QBusyForger := fun s T b A η hd hη => by
  have hl : (faest s T b).P.sigLen ≠ 0 := by unfold Params.sigLen; omega
  generalize faest s T b = C at *
  have mp {P P' n pk} (h : (A.run pk).AtMost P P' n) :
      ((A.run pk).bind fun _ => QProg.pure (([], []) : Bits × Bits)).AtMost P P' n := h.bind (n' := 0) fun _ => trivial
  refine ⟨fun q qs h pk => ⟨fun t => mp (cast (congrArg (fun P => (A.run pk).AtMost P _ (qBudget q qs t))
    (funext fun x => by cases x <;> rfl)) ((h pk).1 t)),
    mp (h pk).2.1, mp (h pk).2.2.1, mp (h pk).2.2.2⟩, fun F hF fin hf => ?_, fun h n F hF => ?_⟩ <;>
  refine Eq.trans (congrArg icm (funext fun E => prg_zero hη fun sel pk H ov => ?_)) Ideal.Forge.icm_zero
  · have o (rho) : Out (· = (([], []) : Bits × Bits))
        ((C.withE E).memo rho (QProg.given E ((A.run pk).bind fun _ => .pure ([], [])))) := by
      refine (Out.simulate (P := (· = ([], []))) ?_ _ _ _).bind fun _ e => e
      rw [QI.given_bind]
      exact (out_true _).bind fun _ _ => rfl
    have f : ∀ a v, a = ([], []) → All (· = false) (fin (C.withE E) pk a v) := fun a v e => by
      subst e
      have := fin_nil (C := C.withE E) hl pk v
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact this.1
      · exact this.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact game_false (o _) f ..
    · refine game_false (((o _).punct sel).bind fun r e => ?_) f ..
      cases r; exact rfl; exact e _ rfl
    · exact game_false (o _) f ..
  · clear mp
    obtain ⟨d, run⟩ := A
    cases d with
    | zero => exact absurd hd (Nat.lt_irrefl 0)
    | succ d =>
      have f : ∀ a v, a = false → All (· = false) (finBit (C.withE E) pk a v) := fun _ _ e => e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · refine game_false (P := (· = false)) ?_ f ..
        exact fun i => (out_find (qb_memo (atMost_bits _ _) (h E pk)) sel).2 i
      · refine game_false (P := (· = false)) ?_ f ..
        exact (out_find (qb_memo (rho := .pure 0) trivial (h E pk)) sel).1.bind fun _ e => e

end Faest.QI.Pins
