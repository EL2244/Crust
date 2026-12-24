import Faest.Proof.Capped
import Faest.Proof.Suf
import Faest.Spec.CappedSUF
/-! The SUF bound with the capped inverter. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}
open Mult SimBad

theorem suf_sign_len {pk sl st calls c} (h : SufInv (C := C) pk sl st calls c) (msg rho) :
    All (fun r : ((_ × St C) × List (SprCall C)) × Cache C.P.M => r.1.1.2.recs.length ≤ st.recs.length + 1)
      (Faest.run ((C.sufSign pk msg rho st).simulate C.sprOracles calls) c) := by
  rw [sufSign_spr, all_run_bind]
  refine (h.run _).mono fun ⟨⟨mu, st1⟩, c1⟩ ⟨h1, _, hr, _, _⟩ => ?_
  dsimp only at h1 hr ⊢
  split
  · show st1.recs.length ≤ _; rw [hr]; omega
  rw [all_run_bind]
  refine (all_sampleUntil _ _).mono fun ⟨a3, c1'⟩ e => ?_
  dsimp only at e ⊢
  subst e
  refine all_run_noQuery (atMost_bits _ _) fun ivpre =>
    all_run_noQuery (atMost_vec0 (atMost_bits _ _) _) fun nodes => ?_
  rw [all_run_bind]
  refine (h1.body _ _ _ _).mono fun r ⟨_, _, h3, _⟩ => ?_
  show (_ :: r.1.2.recs).length ≤ _
  rw [h3, hr]; exact Nat.le_refl _

theorem suf_sign_Psi {N pk sl st calls c} (h : SufInv (C := C) pk sl st calls c) (msg rho)
    (hl : st.recs.length + 1 ≤ N) :
    wp ((C.sufSign pk msg rho st).simulate C.sprOracles calls) c (fun r => Psi N (ivs r.1.1.2) r.2) ≤
      Psi N (ivs st) c := by
  rw [sufSign_spr, wp_bind, ← Psi_const (C.run (ask (S := C.O)) (C.hash .H20 (C.z0 pk msg) _) st)]
  refine wp_mono_on (h.run _) fun ⟨⟨mu, st1⟩, c1⟩ ⟨h1, _, hr, _, _⟩ => ?_
  dsimp only at h1 hr ⊢
  split
  · simp only [wp_pure]; rw [ivs_same hr]; exact Rat.le_refl
  rw [wp_bind, ← wp_const (C.sampleUntil (S := C.O) (2 ^ 32)) c1 (Psi N _ _)]
  refine wp_mono_on (all_sampleUntil _ _) fun ⟨a3, c1'⟩ e => ?_
  dsimp only at e ⊢
  subst e
  rw [wp_bind, wp_bits]
  refine Rat.le_trans (avg_mono fun ivpre => ?_) (Psi_step (l := ivs st) (by simpa [ivs] using hl) mu c1')
  rw [wp_bind, (wUnif_bits _).vec]
  refine avg_le fun nodes => ?_
  rw [wp_bind, ← wp_avgFun_const enc4_inj
    (C.run (ask (S := C.O)) (C.sufBody pk mu (sufδ a3) ivpre nodes.toList) st1) c1']
  refine wp_mono_on (h1.body _ _ _ _) fun r ⟨_, _, h3, _, coms, cc, cmult, d, a, ut, hb⟩ => ?_
  unfold sufRest at hb
  simp only [bind_eq, pure_eq, evalIn_bind_eq_some, evalIn_pure, Option.some.injEq] at hb
  obtain ⟨iv, e1, uh, -, rc, -, x1, -, x2, -, hx⟩ := hb
  obtain ⟨b, hb, rfl⟩ := evalIn_hash.1 e1
  have hi : ivs (sufPost mu rho a3 r.1.1 r.1.2) = b.setWidth 128 :: ivs st := by
    simp only [ivs, sufPost, List.map_cons, h3, hr, ← hx]
  simp only [wp_pure, hi]
  refine avgFun_mono fun H hH => ?_
  rw [hH (ivpre, mu) _ hb]; exact Rat.le_refl

theorem suf_walk (hP : ParamsOK C.P) {pk N} {α : Type} (X : Prog C.AdvSig α) {n sl st calls c}
    (h : SufInv (C := C) pk sl st calls c) (hX : AtMost (S := C.AdvSig) C.isSign X n)
    (hl : st.recs.length + n ≤ N) :
    wp ((X.simulate (C.sufOracles pk) st).simulate C.sprOracles calls) c
      (fun r => Psi N (ivs r.1.1.2) r.2) ≤ Psi N (ivs st) c := by
  induction X generalizing n sl st calls c with
  | pure a => exact Rat.le_refl
  | unif m k ih =>
    simp only [simulate_unif]
    rw [wp_unif]; exact avg_le fun i => ih i h (hX i) hl
  | query q k ih =>
    cases q with
    | ro q =>
      have e : (Prog.query (S := C.AdvSig) (.ro q) k).simulate (C.sufOracles pk) st =
          (C.logged C.sprRO q st).bind fun r => (k r.1).simulate (C.sufOracles pk) r.2 := rfl
      rw [e, simulate_bind, logged_spr, bind_assoc', wp_bind, ← Psi_const (C.logged (ask (S := C.O)) q st)]
      have := h.run (ask (S := C.O) q)
      unfold Ctx.run at this
      rw [simulate_ask] at this
      refine wp_mono_on this fun r hr => ?_
      rw [← ivs_same hr.2.2.1]
      exact ih r.1.1 hr.1 (hX r.1.1) (by rw [hr.2.2.1]; exact hl)
    | sign msg rho =>
      have e : (Prog.query (S := C.AdvSig) (.sign msg rho) k).simulate (C.sufOracles pk) st =
          (C.sufSign pk msg rho st).bind fun r => (k r.1).simulate (C.sufOracles pk) r.2 := rfl
      obtain ⟨h1, h2⟩ : 1 ≤ n ∧ ∀ r, AtMost (S := C.AdvSig) C.isSign (k r) (n - 1) := hX
      rw [e, simulate_bind, wp_bind]
      refine Rat.le_trans (wp_mono_on ((h.sign hP msg rho).and (suf_sign_len h msg rho))
        fun r hr => ih r.1.1.1 hr.1 (h2 _) (by have := hr.2; omega)) (suf_sign_Psi h msg rho (by omega))

theorem suf_many (hP : ParamsOK C.P) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    wp (sufG A pk) [] (fun r => ind (Many r.1.1.2.1)) ≤ C.epsMult qs := by
  have h := suf_walk hP (pk := pk) (N := qs) (C.guard A pk) (sl := []) (st := {}) (calls := []) (c := [])
    ⟨List.nodup_nil, by simp, by simp, by simp, by simp⟩ (atMost_guard (hA pk).2) (by simp)
  refine Rat.le_trans ?_ (Rat.le_trans h (Psi_init hP qs))
  unfold sufG sufRun
  simp only [bind_eq, pure_eq, simulate_bind, simulate_pure, run_spr, lift_spr, wp_bind, wp_pure, wp_const]
  refine wp_mono _ _ fun r => Rat.le_trans ?_ (Psi_final r.2)
  rw [← wp_const (C.run (ask (S := C.O)) (C.verify pk r.1.1.1.1 r.1.1.1.2) r.1.1.2) r.2 (ind _)]
  have hk := all_run_log (ro := ask (S := C.O)) (P := fun _ => false) (n := 0)
    (p := C.verify pk r.1.1.1.1 r.1.1.1.2) (atMost_false _ 0) r.1.1.2
  refine wp_mono_on (hk.simulate (S := C.O) lazyRO r.2) fun x hx => ?_
  exact ind_mono fun ⟨v, hv⟩ => ⟨v, by rwa [ivs_same hx.2] at hv⟩

theorem sufOWC_eq (A : C.Forger) : C.advOW (C.sufInverterCapped A) =
    (C.keyGen (S := Sig.empty)).expect fun kp => wp (sufG A kp.2) [] fun r =>
      ind (C.validKey kp.2 (invOutC kp.2 (r.1.1.1, r.1.1.2.1) r.1.1.2.2) = true) := by
  unfold advOW
  rw [prob_eq]
  simp only [bind_eq, pure_eq, expect_bind]
  congr 1; funext kp
  rw [← wp_sufG A kp.2 fun r => ind (C.validKey kp.2 (invOutC kp.2 (r.1.1, r.1.2.1) r.1.2.2) = true)]
  unfold sufInverterCapped sufTestedCapped
  simp only [bind_eq, pure_eq, lift_bind, lift_pure, expect_bind, simulate_bind, simulate_pure, wp]
  rfl

theorem suf_ow_le_capped (hP : ParamsOK C.P) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) :
    C.advOW (C.sufInverter A) ≤ C.advOW (C.sufInverterCapped A) + C.epsMult qs := by
  rw [sufOW_eq, sufOWC_eq, ← expect_const (C.keyGen (S := Sig.empty)) (C.epsMult qs), ← expect_add]
  refine expect_mono _ fun kp => ?_
  refine Rat.le_trans ?_ (add_le_add' Rat.le_refl (suf_many hP hA kp.2))
  rw [← wp_add]
  refine wp_mono _ _ fun r => Rat.le_trans (ind_mono fun hv => ?_) (ind_or_le _ _)
  by_cases hm : Many r.1.1.2.1
  · exact .inr hm
  · exact .inl (by rw [invOutC_eq (r := (r.1.1.1, r.1.1.2.1)) hm]; exact hv)

theorem suf_capped (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) {η : Rat} (hη : 0 ≤ η) :
    C.advSUF A ≤ C.sufBoundCapped A q qs η := by
  have h1 := suf_abstract hC hA hη
  have h2 := Rat.mul_le_mul_of_nonneg_left (suf_ow_le_capped hC.params hA) (show 0 ≤ 1 + η by grind)
  unfold sufBound at h1
  unfold sufBoundCapped
  dsimp only at h1 ⊢
  grind

/-! ### Number of tested keys -/

theorem sufRun_log {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) (t : Tag)
    (ht : t = .H3 ∨ t = .H5) :
    All (fun r => r.2.1.log.countP (hasTag t) ≤ C.qhat q qs t) (C.sufRun A pk) := by
  let b := tg .H20 t + (C.costBody t + tg .H21 t + tg .H22 t)
  have := budget_simulate (S := C.AdvSig) (h := C.sufOracles pk)
    (fun (i : Bool) => if i then C.isSign else C.isRO t)
    (fun st m => st.log.countP (hasTag t) + m false + b * m true ≤ q t + b * qs)
    (fun x st m hI hm => by
      cases x with
      | ro x =>
        have hq := all_run_log (ro := C.sprRO) (atMost_ask (S := C.O) (p := hasTag t) x) st
        rw [run, simulate_ask (S := C.O) (C.logged C.sprRO) x st] at hq
        refine hq.mono fun r hr => ?_
        have h0 := hm false
        have h1 := hr.1
        simp only [decBudget, isSign, isRO, hasTag, ite_true, Bool.false_eq_true, ite_false] at h0 h1 hI ⊢
        by_cases h : x.tag = t
        · have := h0 (by simp [h]); simp only [h, decide_true, ite_true] at h1 ⊢; omega
        · simp only [h] at h1 ⊢; simp at h1 ⊢; omega
      | sign msg rho =>
        have hs : All (fun r => r.2.log.countP (hasTag t) ≤ st.log.countP (hasTag t) + b)
            (C.sufSign pk msg rho st) := by
          unfold sufSign
          simp only [bind_eq, pure_eq]
          refine (all_run_log (atMost_hash (t := t) .H20 _ _) st).bind fun r hr => ?_
          split
          · have := hr.1; show r.2.log.countP _ ≤ _; omega
          · refine all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => ?_) _)) _)
            refine (all_run_log (atMost_sufBody (t := t) ..) _).bind fun r' hr' => ?_
            have := hr.1; have := hr'.1
            show r'.2.log.countP _ ≤ _; omega
        refine hs.mono fun r hr => ?_
        have h0 := hm true rfl
        simp only [decBudget, isSign, isRO, ite_true, Bool.false_eq_true, ite_false]
        obtain ⟨k, hk⟩ : ∃ k, m true = k + 1 := ⟨m true - 1, by omega⟩
        rw [hk, Nat.mul_succ] at hI
        simp only [hk, Nat.add_sub_cancel]
        omega)
    (A := C.guard A pk) (n := fun i => if i then qs else q t)
    (fun i => by cases i; exact atMost_guard ((hA pk).1 t); exact atMost_guard (hA pk).2) (s := {})
    (by simp)
  unfold sufRun
  simp only [bind_eq, pure_eq]
  refine this.bind fun r ⟨m, hr⟩ => (all_run_log (atMost_verify (t := t) ..) _).bind fun r' hr' => ?_
  refine all_bind.2 (all_of_forall (fun _ => ?_) _)
  have := hr'.1
  show r'.2.log.countP _ ≤ _
  rcases ht with rfl | rfl <;>
    simp [b, costVerify, costBody, costRec, tg, qhat, Nat.mul_add] at * <;> omega

theorem sufTestedCapped_length {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk : PK C.P) :
    All (fun l => l.length ≤ 1 + C.qhat q qs .H3 + 7 * C.qhat q qs .H5) (C.sufTestedCapped A pk) := by
  unfold sufTestedCapped
  simp only [bind_eq, pure_eq]
  refine ((sufRun_log hA pk .H3 (.inl rfl)).and (sufRun_log hA pk .H5 (.inr rfl))).bind
    fun r ⟨h3, h5⟩ => ?_
  refine Nat.le_trans (Nat.succ_le_succ (candidatesCapped_length _ _)) ?_
  exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add h3 (Nat.mul_le_mul_left 7 h5))) (by omega)

end Ctx
end Faest
