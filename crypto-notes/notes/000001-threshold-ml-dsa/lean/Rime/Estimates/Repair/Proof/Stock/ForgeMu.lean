import Common.Hops.Proof.PassOwn
import Rime.Estimates.Proof.Box.Built
import Rime.Estimates.Proof.Box.Sis
import Rime.Proof.End.Rename
import Shared.Games.Signatures.Format
open Common.Hop Rime.End
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable (g : Bytes → Out)
def lastMu (o : Bytes × Bytes) (s : State) : P (Bytes × Sig) :=
  match s.dealt, Strong.sigDecode o.2 with
  | some d, some y => (·, y) <$> digest (read none s.set) ⟨s.rho, s.A, high d.2⟩ o.1
  | _, _ => pure ([], ⟨[], 0, fun _ => false⟩)
def checkMu (i : In) (r : Bytes × Sig) : P Bool := (decide ·) <$> verifyMu call (keyOf i) r.1 r.2
theorem mu_le {i : In} (o) {s : State} (h : Solving i.1.2 i.2 s) :
    fixed g (ending .unset o s) true ≤ fixed g (lastMu o s >>= checkMu i) true := by
  unfold ending lastMu pointOf
  cases hd : s.dealt with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  | some d =>
    cases hy : Strong.sigDecode o.2 with
    | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) zero_le
    | some y =>
      simp only [Option.elim, h.g]
      refine (congrArg (· true) (fixed_eval g ?a)).trans_le (le_of_le_of_eq ?_ (congrArg (· true) (fixed_eval g ?b)).symm)
      case a => exact noDraw_map _ (noDraw_bind (noDraw_verify (noDraw_reads _) _ _ _) fun _ =>
        noDraw_bind (noDraw_recompute (noDraw_reads _) _ _ _) fun _ => trivial)
      case b => exact (noDraw_bind (noDraw_map _ (noDraw_bind (noDraw_reads _ _) fun _ => noDraw_bind (noDraw_reads _ _) fun _ =>
        noDraw_pure _)) fun _ => noDraw_map _ (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _))
      refine pure_le ?_
      have dg : Hop.eval g (digest (read none s.set) ⟨s.rho, s.A, high d.2⟩ o.1) =
          muOf (fun x => Hop.eval g (read none s.set x)) ⟨s.rho, s.A, high d.2⟩ o.1 := by
        simp only [digest, eval_bind, eval_pure]; rfl
      simp only [eval_map, eval_bind, eval_pure, eval_verify, eval_recompute, checkMu, verifyMu, eval_call, decide_eq_true_eq, dg]
      generalize hm : muOf _ _ _ = mu
      generalize hw : highOf _ _ _ = w
      rintro ⟨-, x, hx, wins⟩
      split_ifs at hx with ok
      · cases hx
        have free : s.set (mu ++ w1Encode w) = none := by
          by_contra c
          obtain ⟨-, b, hb, o, p, hp, e⟩ := h.set _ c
          exact wins b hb o p hp e
        have short : s.set y.ct = none := by
          by_contra c
          have := (h.set _ c).1
          have l := (congrArg List.length ok.2).trans (length_take48 _)
          omega
        rw [eval_read g free] at ok
        refine ⟨(congrArg List.length hm).symm.trans (length_muOf _ _ _), ok.1, ?_, ((Strong.format_holds y).1 ⟨_, hy⟩).2.2⟩
        unfold highOf at hw
        simp only [eval_read g short, h.key d hd, h.A] at hw
        exact ok.2.trans (congrArg (fun w => take 48 (g (mu ++ w1Encode w))) hw.symm)
      · cases hx
theorem runMu_le (F : Frame) {i : In} (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) {s : State} (h : Solving i.1.2 i.2 s) :
    fixed g (run F (.loop .called) (ending .unset) p s) true ≤
      fixed g (run F (.loop .called) (fun o s => lastMu o s >>= checkMu i) p s) true := by
  refine (fixed_run g _ _ p s).trans_le (le_of_le_of_eq ?_ (fixed_run g _ (fun o s => lastMu o s >>= checkMu i) p s).symm)
  refine val_le_rel (fun s s' => s = s' ∧ Solving i.1.2 i.2 s) (fun o s _ e => e.1 ▸ mu_le g o e.2) (fun x s _ E E' e j => ?_) p s s ⟨rfl, h⟩
  obtain ⟨rfl, e⟩ := e
  exact avg_le_avg fun r hr => j r.1 r.2 r.2 ⟨rfl, support_fixed g (answer_solving F _ _ x s e) r hr⟩
theorem toMu_run (F : Frame) (B : Reader F.t) (i : In) :
    (toMu F).run B i = run F (.loop .called) lastMu (blind F B i.1) (init i.1.1 i.1.2 (i.2 - ·)) := by
  rw [← aside_upper (run ..)]
  refine congrArg (aside (toMu F).ν) ?_
  change (blind F B i.1).serve (toMu F).host (init i.1.1 i.1.2 (i.2 - ·)) >>= (fun r => (toMu F).last r.1 r.2) = upper (run ..)
  unfold run upper
  rw [Hop.via_bind, Hop.via_serve]; rfl
theorem forges_mu (T : Tools) (F : Frame) (φ : Figures) (B : Reader F.t) :
    (ideal F φ false (.loop .called) .unset).chance (blind F B) ≤ forgeMu ((toMu F).run B) := by
  rw [ideal_eq F T, forgeMu_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let p : P Bool := sample (unif Mat) >>= fun A => sample (unif (Vec 6 Fq)) >>= fun t => sample (unif Key) >>= fun rho =>
    run F (.loop .called) (ending .unset) (blind F B (rho, A)) (init rho A fun _ => t)
  let p' : P Bool := sample (unif (Key × Mat)) >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t => body ((toMu F).run B) (a, t)
  refine le_trans (b := lazy (fun _ => unif Out) p (fun _ => none) true) (le_of_eq rfl)
    (le_trans (b := lazy (fun _ => unif Out) p' (fun _ => none) true) (lazy_mono _ fun g => ?_) (le_of_eq rfl))
  rw [fixed_sample, fixed_sample, Reprogram.unif_prod, PMF.bind_comm, bind_true, bind_true]
  refine avg_le_avg fun A _ => ?_
  have e : fixed g (sample (unif (Vec 6 Fq)) >>= fun t => sample (unif Key) >>= fun rho =>
      run F (.loop .called) (ending .unset) (blind F B (rho, A)) (init rho A fun _ => t)) = (unif Key).bind fun rho => (unif (Vec 6 Fq)).bind
      fun t => fixed g (run F (.loop .called) (ending .unset) (blind F B (rho, A)) (init rho A (t - ·))) := by
    refine (PMF.bind_comm (unif (Vec 6 Fq)) (unif Key) fun t rho =>
      fixed g (run F (.loop .called) (ending .unset) (blind F B (rho, A)) (init rho A fun _ => t))).trans ?_
    exact congrArg _ (funext fun rho => run_late F _ g _ unif_shift _ (blind F B (rho, A)) (init rho A id))
  rw [e, bind_true, bind_true]
  refine avg_le_avg fun rho _ => ?_
  rw [fixed_sample, bind_true, bind_true]
  refine avg_le_avg fun t _ => (runMu_le g F (i := ((rho, A), t)) _
    ⟨rfl, rfl, fun _ h => (h rfl).elim, fun _ => rfl, fun _ h => by cases h⟩).trans (le_of_eq ?_)
  rw [body, toMu_run]
  unfold run
  rw [LawfulMonad.bind_assoc]; rfl

def owed (F : Frame) (b : ℕ) (s : State) : ℕ := (if s.lost then 0 else b * (F.na - s.atts.length)) + 16
theorem answer_owed (F : Frame) (x : Call F.t) (s : State) (m : ℕ) (hx : ¬ x.isOra) : let b := 16 * (F.tries + 1)
    Law.Spends (fun _ => true) (answer F (.loop .called) x s) (owed F b s + m) fun y r => owed F b y.2 + m ≤ r := by
  intro b
  have hb : Write.called.cost false + 8 + (9 + Write.called.cost true) * F.tries ≤ b := by simp only [Write.cost, b]; omega
  clear_value b
  obtain ⟨rho, A, g, star, dealt, lost, atts, set⟩ := s
  cases x with
  | f y => exact (hx rfl).elim
  | deal rest => cases dealt <;> exact le_rfl
  | peek n i =>
    simp only [answer]
    cases atts[n]? with
    | none => exact le_rfl
    | some a =>
      by_cases e : a.pick.isSome ∧ i < a.coins.length
      · simp only [eq_true e, if_true]; show _ ≤ _; simp only [owed, List.length_set]; exact le_rfl
      · simp only [eq_false e, if_false]; exact le_rfl
  | draw a =>
    cases dealt with
    | none => exact le_rfl
    | some d =>
      simp only [answer]
      split_ifs with e
      · have l : lost = false := by simpa using e.1
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt e.2.1
        subst l
        have v : owed F b ⟨rho, A, g, star, some d, false, atts, set⟩ = b * j + b + 16 := by
          simp only [owed, hj]; rw [show atts.length + j + 1 - atts.length = j + 1 by omega]; simp [Nat.mul_add]
        refine fun cs _ => Law.spends_map.2 (Law.spends_of_calls (calls_attempt F A g d.1 d.2 a .called _ set) (by omega) fun r k hk => ?_)
        cases r with
        | none => simp only [owed, if_true]; omega
        | some z =>
          simp only [owed, List.length_append, List.length_singleton, hj]
          rw [show atts.length + j + 1 - (atts.length + 1) = j by omega]; simp only [Bool.false_eq_true, if_false]; omega
      · exact le_rfl
theorem spends_upper {β : Type} {c} {p : P β} {n : ℕ} {E : β → ℕ → Prop} (up : ∀ b m m', E b m → m ≤ m' → E b m')
    (h : Law.Spends (fun _ => true) p n E) : Law.Spends c (upper p) n E := by
  unfold upper
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    exact Law.spends_bind.2 (Law.spends_of_calls (calls_one _) h.1 fun o m l =>
      Pass.spends_up (ih o (h.2 o)) l fun b j j' u v => up b j j' u (by omega))
theorem last_mu (F : Frame) {c} (a) (s : State) : Law.Calls c ((toMu F).last a s) 2 := by
  refine Law.calls_mono (calls_via (c := fun _ => true) (k := 1) (n := 2) ?_ fun _ => calls_one _) (by omega)
  split
  · exact calls_map _ (calls_add (n := 1) (m := 1) (calls_read _ _ _) fun _ => calls_add (m := 0) (calls_read _ _ _) fun _ => trivial)
  · trivial
theorem own_mu (F : Frame) (c) (B : Reader F.t) : (toMu F).Own Call.isOra c B (16 * ((F.tries + 1) * F.na) + 16) := fun i => by
  have all (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) (s : State) (m : ℕ) (l : owed F (16 * (F.tries + 1)) s ≤ m) :
      (toMu F).Mine Call.isOra c p s m := by
    induction p generalizing s m with
    | ret a => exact Law.calls_mono (last_mu F a s) (by unfold owed at l; omega)
    | draw q k ih => exact fun b _ => ih b s m l
    | ask x k ih =>
      by_cases hx : x.isOra
      · exact (if_pos hx).mpr fun r => ih r s m l
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
        exact (if_neg hx).mpr ((spends_upper (fun _ _ _ u v => u.trans v) (answer_owed F x s d hx)).imp fun y r e => ih _ _ _ (by omega))
  exact fun _ _ => all _ _ _ (by simp [owed, Nat.mul_assoc])
theorem reads_mu (F : Frame) : (toMu F).Reads Call.isOra (fun _ => true) (fun s => (s.g, s.set)) (fun d x => upper (reading d x)) id :=
  ⟨(profiles F .unset).2.2.1.host, (profiles F .unset).2.2.1.weigh⟩
theorem steps_mu (F : Frame) : (toMu F).Steps Call.isOra (fun _ => true) (Small F 1) (16 * (F.tries + 1)) :=
  ⟨fun _ _ _ => small_start .., (profiles F .unset).2.2.2.host, fun a s _ => Law.calls_mono (last_mu F a s) (by omega)⟩
theorem gains_mu (T : Tools) (F : Frame) (B : Reader F.t) (v : Gains) (hv : v.Bounds Call.isOra B) :
    (v.under id (16 * ((F.tries + 1) * F.na) + 16)).Bounds (fun _ => true) ((toMu F).run B) :=
  (T.passes _ _ _ _ _ _ _ _ _ _ _ _ (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (reads_mu F)).1).1 ⟨init 0 0 id⟩ B v _ (own_mu F _ B) hv
theorem forged (T : Tools) : Forges := fun F φ B _ v hv =>
  (forges_mu T F φ B).trans (renames T _ _ (gains_mu T F B v hv))
end Rime.Estimates.Rest.Core
