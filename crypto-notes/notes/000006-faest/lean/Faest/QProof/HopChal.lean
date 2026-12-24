import Faest.QProof.HopChalLink
import Faest.QProof.HopChalStepB
import Faest.QProof.Run
/-! `hop_chal`: programming the challenges. -/
namespace Faest
open Prog hiding pure bind
namespace HC
variable {d : Nat} {C : Ctx}

theorem ev_tree (mu δ) (H : Fn C.P.M) (f) :
    ((ask (S := C.TreeSig) (.tree mu δ)).lift C.treeReal).ev H f = avg fun ivpre => avg fun r =>
      f (C.outOfTree δ ivpre r ((H ⟨.H4, C.zH4 ivpre mu⟩).setWidth 128)
        (val H (C.uhash ((H ⟨.H4, C.zH4 ivpre mu⟩).setWidth 128)))) := by
  have nu : ∀ iv, NoCoin (C.uhash iv) := fun iv => by
    unfold Ctx.uhash; split; trivial; exact nc_hash _ _ _
  rw [lift_ask]
  simp only [Ctx.treeReal, Bind.bind, Pure.pure, ev_bind, ev_bits, Ctx.ev_hash, ev_noCoin (nu _), ev_pure]
  rfl

theorem link2 (hP : Ctx.ParamsOK C.P) {α : Type} (A : QProg C.WSig C.P.M d α) (fin) (k pk H) :
    (C.G2 k pk A fin).run H (qinit d) b2r = C.valW true true true A fin k pk H := by
  unfold Ctx.G2 Ctx.treeGame Ctx.qSimRun Ctx.valW
  simp only [QProg.lift_bind, QProg.lift_simulate, run_bind]
  have ov : ∀ st : Ctx.QSt C, ovr (C.override (fun _ => false) st) H = wr st.prog H := fun st => by
    rw [ov_false]; rfl
  refine (sim_rel _ _ (C.hW true true true k pk) Rel2 H (fun q st s F F' hs hF => ?_) _ _ (C.finK fin)
    (fun a st s χ hs => ?_) {} [] ⟨rfl, fun _ h => nomatch h⟩ _).trans (by rw [ov]; rfl)
  · simp only [ov] at hF ⊢
    cases q with
    | ro q =>
      simp only [Ctx.qSimOracles, Ctx.hW, lift_bind, ev_bind, ev_qrun_lift, lift_pure, ev_pure, wr_nil]
      exact hF _ _ _ hs
    | sign msg =>
      have := ev_sgn (d := 0) k pk msg s (fun r t G _ => F' r t G) true true true (wr st.prog H) (fun _ => 0)
      simp only [Ctx.hW]
      rw [this]
      simp only [V1, V2, V3, Z, ev_rd, ev_gr, ite_true]
      rw [avg_comm]
      simp only [Ctx.qSimOracles, Ctx.qSign, Bind.bind, Pure.pure, lift_bind, ev_bind, ev_qrun_lift, lift_pure,
        ev_pure, lift_bits, ev_bits, Ctx.sampleUntil_lift, Ctx.ev_hash]
      refine avg_congr fun a1 => ?_
      rw [avg_comm]
      refine avg_congr fun a2 => ?_
      rw [← ev_avg, ev_coins (sampleUntil_atMost _ _) H (wr st.prog H)]
      refine congrArg _ (funext fun l => ?_)
      refine (ev_tree _ _ H _).trans ?_
      rw [avg_prod]
      refine avg_congr fun ivpre => avg_congr fun r => ?_
      have e4 : ∀ i, H ⟨.H4, i⟩ = wr st.prog H ⟨.H4, i⟩ := fun i =>
        (wr_early hs.2 H (by rintro (h | h | h) <;> cases h)).symm
      have eu : ∀ iv, val H (C.uhash iv) = val (wr st.prog H) (C.uhash iv) := fun iv => by
        unfold Ctx.uhash; split; rfl
        exact congrArg (BitVec.setWidth _) (wr_early hs.2 H (by rintro (h | h | h) <;> cases h)).symm
      rw [e4, eu]
      refine (ev_body hP k pk _ _ _ _ ivpre r _ _).trans ((hF _ _ ((C.outP k pk msg s
        (xOf (wr st.prog H) pk msg (ivpre, r)) a1 a2 l).2) ⟨?_, ?_⟩).trans ?_)
      · refine (congrArg (List.cons _) hs.1).trans (congrArg (fun o => (_, _, _, o) :: st.view) ?_)
        unfold Ctx.outOf Ctx.chalOf Ctx.lastCh; split <;> rfl
      · intro e he
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
        rcases he with rfl | rfl | ⟨p, _, rfl⟩ | he
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact hs.2 e he
      · congr 1
        · unfold Ctx.outP Ctx.outOf Ctx.chalOf Ctx.lastCh; split <;> rfl
        · rw [← wr_append, ← wr_append]
          have := Ctx.q3Of_trOf k pk (xOf (wr st.prog H) pk msg (ivpre, r)).2 (C.chalOf l) (a1.setWidth _)
            (a2.setWidth _) l
          exact congrArg (fun w => wr (_ :: _ :: (w ++ st.prog)) H) this
  · simp only [QProg.lift_ofProg, QProg.run, runK_ofProg, Ctx.finK,
      ov, ev_qrun_lift]
    rw [hs.1]

theorem pA_atMost {t} (ht : Late t) (pk msg) : (C.pA pk msg).AtMost (isT t) 0 :=
  AtMost.bind (n := 0) (m := 0) (am_hash (by rcases ht with rfl | rfl | rfl <;> decide) _ _) fun _ =>
    AtMost.bind (n := 0) (m := 0) (atMost_bits _ _) fun _ => AtMost.bind (n := 0) (m := 0) (atMost_bits _ _)
      fun _ => (phD_atMost ht _ _ _).map _

theorem rd_atMost (T : Query → Bool) (b q) : (C.rd b q).AtMost T (if T q then 1 else 0) := by
  unfold Ctx.rd; split
  · exact (atMost_bits _ _).map _
  · exact (atMost_ask (S := C.O) q).map _

theorem rd_all (b q) : All (fun y => ∀ e ∈ y.2, b = true ∧ e.1 = q) (C.rd b q) := by
  unfold Ctx.rd; split
  · next h => exact all_bind.2 (all_of_forall (fun a e he => ⟨h, by rw [List.mem_singleton.1 he]⟩) _)
  · exact all_bind.2 (all_of_forall (fun a e he => nomatch he) _)

theorem stage {t} (ht : Late t) {L : List Query} (b1 b2 b1' b2' b3' : Bool) (h1 : b1 = true → t ≠ .H21)
    (h2 : b2 = true → t ≠ .H22) {α : Type} {A : QProg C.WSig C.P.M d α} (fin) {q qs} (hA : C.QBnd A q qs) (k pk) {c : Rat} (hc : 0 ≤ c)
    {tmax : Nat} (hm : q t + qs * (if t = .H23 then 2 ^ 32 else 1) ≤ tmax)
    (step : ∀ msg, StepOK (L.filter (isT t)) tmax c d (C.hW b1 b2 false k pk) (C.hW b1' b2' b3' k pk) (.sign msg)) :
    Tri (E0 L (C.valW b1 b2 false A fin k pk)) (E0 L (C.valW b1' b2' b3' A fin k pk)) (qs * c) 1 := by
  have hT : ∀ x ∈ L.filter (isT t), isT t x = true := fun x hx => (List.mem_filter.1 hx).2
  have sp : ∀ (f : Fn C.P.M → Rat) B, Es (L.filter (isT t)) f B =
      E0 (L.filter (isT t)) fun H => f (mix (L.filter (isT t)) B H) := fun f B => by
    unfold E0
    generalize L.filter (isT t) = LT
    have fr : Free (· ∉ LT) fun H => f (mix LT B H) := fun H H' e => congrArg f (funext fun x => by
      unfold mix; split
      · next h => exact e x fun n => n h
      · rfl)
    calc Es LT f B = Es LT (fun H => f (mix LT B H)) B := Es_congr_on fun H sm => congrArg f (funext fun x => by
          unfold mix; split
          · rfl
          · next h => exact sm x h)
      _ = Es LT (fun H => f (mix LT B H)) (mix LT B fun _ => 0) :=
        (Es_inv _ fun x h => by unfold mix; rw [ite_eq_right h]).symm
      _ = _ := free_Es fr LT _ _ fun x h => by unfold mix; rw [ite_eq_left (Classical.not_not.1 h)]
  unfold E0
  rw [Es_filter L (isT t), Es_filter L (isT t) (C.valW b1' b2' b3' A fin k pk)]
  have one : Es (L.filter fun q => !isT t q) (fun _ => (1 : Rat)) (fun _ => (0 : C.Ans)) = 1 := Es_const ..
  rw [← one]
  refine Tri.Es fun B => ?_
  rw [sp, sp]
  refine (hybrid (isT t) _ hT (fun _ => True) (fun _ => True) (C.hW b1 b2 false k pk) (C.hW b1' b2' b3' k pk)
    Ctx.WQ.isSign (Ctx.WQ.isRO t) (if t = .H23 then 2 ^ 32 else 1) tmax hc (fun q s h _ => ?_) (fun q s _ => ?_)
    (fun q s B _ _ => ?_) (fun q h => ?_) (C.finK fin) (fun a s H => QF.ev _ _ fun b =>
      QF.mul (b2r_range b).1 (b2r_range b).2) A (q t) qs 0 [] B (fun _ => qinit d)
    (hA.1 t) hA.2 (by omega) trivial trivial (DegS.const _)).mono Rat.le_refl Rat.le_refl
    ⟨Rat.mul_nonneg Rat.natCast_nonneg hc, Rat.le_refl⟩
    ⟨Es_nonneg fun _ => qnorm_nonneg _, Es_le fun _ => qnorm_init_le _⟩
  · cases q with
    | ro q => rfl
    | sign => cases h
  · cases q with
    | ro q => exact (atMost_ask (S := C.O) (p := isT t) q).map _
    | sign msg =>
      generalize hN : 2 ^ 32 = N
      have : (C.sgn b1 b2 false k pk msg s).AtMost (isT t) (0 + ((if t = .H21 then 1 else 0) +
          ((if t = .H22 then 1 else 0) + (if t = .H23 then N else 0)))) := by
        unfold Ctx.sgn; rw [hN]
        refine (pA_atMost ht _ _).bind fun x => AtMost.bind ?_ fun y1 => AtMost.bind ?_ fun y2 => AtMost.map ?_ _
        · refine (rd_atMost _ _ _).mono ?_; rcases ht with rfl | rfl | rfl <;> exact Nat.le_refl _
        · refine (rd_atMost _ _ _).mono ?_; rcases ht with rfl | rfl | rfl <;> exact Nat.le_refl _
        · refine AtMost.map (a := C.readUntil _ _ _) ?_ _
          split
          · exact readUntil_atMost' ..
          · next h => exact readUntil_atMost _ _ _ _ fun j _ _ => by simp [isT, Ctx.pt3, Ctx.gq, Ne.symm h]
      refine this.mono ?_
      rcases ht with rfl | rfl | rfl <;> simp [Ctx.WQ.isSign]
  · cases q with
    | ro q => exact all_bind.2 (all_of_forall (fun a => ⟨fun _ h => (nomatch h), trivial, trivial⟩) _)
    | sign msg =>
      refine all_bind.2 (all_of_forall (fun x => (rd_all _ _).bind fun y1 g1 => (rd_all _ _).bind fun y2 g2 =>
        all_bind.2 (all_bind.2 (all_of_forall (fun l => ⟨fun e he hl => ?_, trivial, trivial⟩) _))) _)
      have := hT _ hl
      simp only [List.append_nil, List.mem_append] at he
      rcases he with he | he
      · rw [(g1 e he).2] at this; exact h1 (g1 e he).1 (by simpa [isT, Ctx.pt1, Ctx.q1Of, eq_comm] using this)
      · rw [(g2 e he).2] at this; exact h2 (g2 e he).1 (by simpa [isT, Ctx.pt2, Ctx.q2Of, eq_comm] using this)
  · cases q with
    | ro q => cases h
    | sign msg => exact (step msg).stepI

end HC
open HC Ctx
set_option linter.unusedVariables false in
theorem hop_chal {C : Ctx} {q : Tag → Nat} {qs d : Nat} {α : Type} {rt : Rat → Rat} {A : QProg C.WSig C.P.M d α}
    {fin : α → C.View → Prog C.O Bool} (hC : C.OK) (hA : C.QBnd A q qs) (hrt : IsRoot rt) {g} (hg : C.Unguessable g) (k pk) :
    Tri (probQROM (C.G1 k pk A fin)) (probQROM (C.G2 k pk A fin)) (C.qR2 rt q qs g) 1 := by
  obtain ⟨L, hn, hc, w1, w2⟩ := exists_list (C.G1 k pk A fin) (C.G2 k pk A fin) (C.z1Len + C.z2Len + C.z3Len)
  rw [probQROM_eq w1, probQROM_eq w2, funext (link1 A fin k pk), funext (link2 hC.params A fin k pk)]
  have g0 : 0 ≤ g := by
    have := hg 0 0
    rw [prob_eq] at this
    exact Rat.le_trans (expect_nonneg _ fun _ => ind_nonneg _) this
  have cov : ∀ t n, n ≤ C.z1Len + C.z2Len + C.z3Len → Cov (L.filter (isT t)) t n := fun t n h inp hi =>
    List.mem_filter.2 ⟨hc _ (Nat.le_trans hi h), by simp [isT]⟩
  have hT : ∀ t, ∀ x ∈ L.filter (isT t), isT t x = true := fun t x hx => (List.mem_filter.1 hx).2
  have dv : ∀ (x : Rat) n, 0 ≤ x → 0 ≤ x / 2 ^ n := fun x n h => by
    rw [Rat.div_def]; exact Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))
  have r1 := hrt _ (dv _ 128 (Rat.mul_nonneg (Rat.natCast_nonneg (a := q .H21 + 2 * qs)) g0))
  have r2 := hrt _ (dv _ (8 * C.P.lam + 64) (Rat.natCast_nonneg (a := q .H22 + 2 * qs)))
  have r3 := hrt _ (dv _ (3 * C.P.lam + 64) (Rat.natCast_nonneg (a := q .H23 + 2 ^ 33 * qs)))
  have two : ∀ x : Rat, 0 < x → 0 ≤ 2 * x := fun x h => by grind
  have s1 := stage (t := .H21) (L := L) (Or.inl rfl) false false true false false nofun nofun fin hA k pk
    (two _ r1.1) (tmax := q .H21 + 2 * qs) (by simp; omega) fun msg =>
      step1 (hn.filter _) (hT _) (cov _ _ (by omega)) hg g0
        (Rat.le_trans (le_eq' (by simp only [Rat.div_def]; grind)) r1.2) k pk msg
  have s2 := stage (t := .H22) (L := L) (Or.inr (Or.inl rfl)) true false true true false (fun _ => nofun) nofun
    fin hA k pk (two _ r2.1) (tmax := q .H22 + 2 * qs) (by simp; omega) fun msg =>
      step2 (hn.filter _) (hT _) (cov _ _ (by omega))
        (Rat.le_trans (le_eq' (by simp only [Rat.div_def]; grind)) r2.2) k pk msg
  have s3 := stage (t := .H23) (L := L) (Or.inr (Or.inr rfl)) true true true true true (fun _ => nofun)
    (fun _ => nofun) fin hA k pk (two _ r3.1) (tmax := q .H23 + 2 ^ 33 * qs) (by simp; omega) fun msg =>
      step3 (hn.filter _) (hT _) (cov _ _ (by omega))
        (Rat.le_trans (le_eq' (by simp only [Rat.div_def]; grind)) r3.2) k pk msg
  have q0 : (0 : Rat) ≤ qs := Rat.natCast_nonneg
  have n := fun x h => Rat.mul_nonneg q0 (two x h)
  have v : ∀ a b c, 0 ≤ E0 L (C.valW a b c A fin k pk) := fun a b c => Es_nonneg fun H =>
    (runA_QF _ _ (fun a s H => QF.ev _ _ fun b => QF.mul (b2r_range b).1 (b2r_range b).2) _ _).nonneg _
  refine ((s1.trans' s2 (n _ r1.1) (n _ r2.1) (by decide) (v ..) (v ..)).trans' s3
    (Rat.add_nonneg (n _ r1.1) (n _ r2.1)) (n _ r3.1) (by decide) (v ..) (v ..)).scale (le_eq' ?_)
  unfold Ctx.qR2; grind

end Faest
