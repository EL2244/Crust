import Common.OracleGames.Proof.Move
import Rime.Estimates.Proof.Box.Key
import Rime.Estimates.Proof.Box.Late
import Rime.Estimates.Proof.Box.SisKeep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {β : Type}
def muOf (h : Bytes → Out) (k : PK) (m : Bytes) : Bytes := take 64 (h (take 64 (h k.encode) ++ m))
def highOf (h : Bytes → Out) (k : PK) (y : Sig) : Vec 6 (ZMod 16) :=
  fun i => useHint (y.h i) ((k.A.app y.z - scale (sampleInBall (h y.ct)) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
theorem length_muOf (h k m) : (muOf h k m).length = 64 := by rw [muOf, length_take64]
variable (g : Bytes → Out) (H : Bytes → P Out)
theorem eval_recompute (k m y) : Hop.eval g (recompute H k m y) =
    (muOf (fun x => Hop.eval g (H x)) k m, highOf (fun x => Hop.eval g (H x)) k y, sampleInBall (Hop.eval g (H y.ct))) := by
  simp only [recompute, digest, eval_bind, eval_pure]; rfl
theorem eval_verify (k m y) : Hop.eval g (verify H k m y) = (size (centred y.z) < 524288 - 196 ∧ y.ct = take 48 (Hop.eval g (H
    (muOf (fun x => Hop.eval g (H x)) k m ++ w1Encode (highOf (fun x => Hop.eval g (H x)) k y))))) := by
  simp only [verify, eval_bind, eval_pure, eval_recompute]
variable {H}
theorem noDraw_recompute (h : ∀ x, NoDraw (H x)) (k m y) : NoDraw (recompute H k m y) :=
  noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_verify (h : ∀ x, NoDraw (H x)) (k m y) : NoDraw (verify H k m y) :=
  noDraw_bind (noDraw_recompute h k m y) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_reads (c : Cover) (y : Bytes) : NoDraw (read none c y) := by
  unfold read; cases c y
  · exact noDraw_call _
  · trivial
theorem eval_read {c : Cover} {y : Bytes} (h : c y = none) : Hop.eval g (read none c y) = g y := by rw [read, h]; rfl
def lastSis (o : Bytes × Bytes) (s : State) : P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) :=
  match s.dealt, Strong.sigDecode o.2 with
  | some d, some y => (fun r => (r.1, r.2.1, y.z)) <$> recompute (read none s.set) ⟨s.rho, s.A, high d.2⟩ o.1 y
  | _, _ => pure ([], 0, 0)
def Solved (A : Mat) (t : Vec 6 Fq) (r : Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) (c : Challenge) : Prop := r.1.length = 64 ∧
  size (centred r.2.2) ≤ 724481 ∧ size (centred ((fun k => (523776 * (r.2.1 k).val : Fq)) - (A.app r.2.2 - scale c t))) ≤ 724481
def checkSis (A : Mat) (t : Vec 6 Fq) (r : Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) : P Prop := do
  pure (Solved A t r (sampleInBall (← call (take 48 (← call (r.1 ++ w1Encode r.2.1))))))
theorem noDraw_check (A t r) : NoDraw (checkSis A t r) := fun _ _ => trivial
theorem map_decide (p : PMF Prop) : (p.map fun b => decide b) true = p True := by
  rw [PMF.map_apply]
  exact (tsum_eq_single True fun b hb => if_neg fun h => hb (eq_true (of_decide_eq_true h.symm))).trans (if_pos (by simp))
theorem pure_le {a b : Bool} (h : a → b) : (PMF.pure a : PMF Bool) true ≤ (PMF.pure b : PMF Bool) true := by
  cases a <;> cases b <;> simp at h ⊢
theorem last_le {A t} (o) {s : State} (h : Solving A t s) : fixed g (ending .unset o s) true ≤
    fixed g ((fun b : Prop => decide b) <$> (lastSis o s >>= checkSis A t)) true := by
  unfold ending lastSis pointOf
  cases hd : s.dealt with
  | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
  | some d =>
    cases Strong.sigDecode o.2 with
    | none => exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by simp)) zero_le
    | some y =>
      simp only [Option.elim, h.g]
      refine (congrArg (· true) (fixed_eval g ?a)).trans_le (le_of_le_of_eq ?_ (congrArg (· true) (fixed_eval g ?b)).symm)
      case a => exact noDraw_map _ (noDraw_bind (noDraw_verify (noDraw_reads _) _ _ _) fun _ =>
        noDraw_bind (noDraw_recompute (noDraw_reads _) _ _ _) fun _ => trivial)
      case b => exact noDraw_map _ (noDraw_bind (noDraw_map _ (noDraw_recompute (noDraw_reads _) _ _ _)) fun _ => noDraw_check A t _)
      refine pure_le ?_
      simp only [eval_map, eval_bind, eval_pure, eval_verify, eval_recompute, checkSis, eval_call, decide_eq_true_eq]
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
        refine ⟨(congrArg List.length hm).symm.trans (length_muOf _ _ _), ok.1.le.trans (by norm_num), ?_⟩
        rw [← ok.2, ← hw, ← h.key d hd, ← h.A, ← eval_read g short]
        exact solves s.A d.2 y.z y.h _
      · cases hx
theorem run_le (F : Frame) {A t} (p : Prog (Call F.t) Call.Reply (Bytes × Bytes)) {s : State} (h : Solving A t s) :
    fixed g (run F (.loop .called) (ending .unset) p s) true ≤
      fixed g (run F (.loop .called) (fun o s => (fun b : Prop => decide b) <$> (lastSis o s >>= checkSis A t)) p s) true := by
  refine (fixed_run g _ _ p s).trans_le (le_of_le_of_eq ?_ (fixed_run g _ (fun o s => (fun b : Prop => decide b) <$>
    (lastSis o s >>= checkSis A t)) p s).symm)
  refine val_le_rel (fun s s' => s = s' ∧ Solving A t s) (fun o s _ e => e.1 ▸ last_le g o e.2) (fun x s _ E E' e i => ?_) p s s ⟨rfl, h⟩
  obtain ⟨rfl, e⟩ := e
  exact avg_le_avg fun r hr => i r.1 r.2 r.2 ⟨rfl, support_fixed g (answer_solving F A t x s e) r hr⟩
theorem aside_upper (p : P β) : aside (V' := Nothing) (fun _ => pure ()) (upper p) = p := by
  have e (T) : (upper p).serve (keeps (V' := Nothing) fun _ => pure ()) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, e, Functor.map_map]; exact id_map p
theorem toSis_run (F : Frame) (B : Reader F.t) (i : Mat × Vec 6 Fq) : (toSis F).run B i =
    sample (unif Key) >>= fun rho => run F (.loop .called) lastSis (blind F B (rho, i.1)) (init rho i.1 (i.2 - ·)) := by
  rw [← aside_upper (sample (unif Key) >>= _)]
  refine congrArg _ (congrArg (Prog.draw _) (funext fun rho => ?_))
  change (blind F B (rho, i.1)).serve (toSis F).host (init rho i.1 (i.2 - ·)) >>= (fun r => (toSis F).last r.1 r.2) = upper (run ..)
  unfold run upper
  rw [Hop.via_bind, Hop.via_serve]; rfl
theorem sis_eq (D : Mat × Vec 6 Fq → P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : selfTarget D = (lazy (fun _ => unif Out)
    (sample (unif (Mat × Vec 6 Fq)) >>= fun i => (fun b : Prop => decide b) <$> (D i >>= checkSis i.1 i.2)) (fun _ => none) true).toReal := by
  rw [selfTarget, Pr, older.1, ← _root_.map_bind, lazy_map, map_decide]
  rfl
theorem solves' (T : Tools) (F : Frame) (φ : Figures) (B : Reader F.t) :
    (ideal F φ false (.loop .called) .unset).chance (blind F B) ≤ selfTarget ((toSis F).run B) := by
  rw [ideal_eq F T, sis_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  let p : P Bool := sample (unif Mat) >>= fun A => sample (unif (Vec 6 Fq)) >>= fun t => sample (unif Key) >>= fun rho =>
    run F (.loop .called) (ending .unset) (blind F B (rho, A)) (init rho A fun _ => t)
  refine le_trans (b := lazy (fun _ => unif Out) p (fun _ => none) true) (le_of_eq rfl) ?_
  refine (lazy_le _ p (sample (unif (Mat × Vec 6 Fq)) >>= fun i => (fun b : Prop => decide b) <$> ((toSis F).run B i >>= checkSis i.1 i.2))
    (pure false) 1 0 fun g => ?_).trans (by rw [one_mul, add_zero, lazy_pure, PMF.pure_apply_of_ne _ _ (by decide), add_zero])
  rw [one_mul, add_zero]
  refine le_trans ?_ le_self_add
  rw [fixed_sample, fixed_sample, Reprogram.unif_prod, bind_true, bind_true]
  refine avg_le_avg fun A _ => ?_
  have e : fixed g (sample (unif (Vec 6 Fq)) >>= fun t => sample (unif Key) >>= fun rho =>
      run F (.loop .called) (ending .unset) (blind F B (rho, A)) (init rho A fun _ => t)) = (unif (Vec 6 Fq)).bind fun t => (unif Key).bind
      fun rho => fixed g (run F (.loop .called) (ending .unset) (blind F B (rho, A)) (init rho A (t - ·))) := by
    refine (PMF.bind_comm (unif (Vec 6 Fq)) (unif Key) fun t rho =>
      fixed g (run F (.loop .called) (ending .unset) (blind F B (rho, A)) (init rho A fun _ => t))).trans (Eq.trans ?_ (PMF.bind_comm ..))
    exact congrArg _ (funext fun rho => run_late F _ g _ unif_shift _ (blind F B (rho, A)) (init rho A id))
  rw [e, bind_true, bind_true]
  refine avg_le_avg fun t _ => ?_
  rw [toSis_run, LawfulMonad.bind_assoc, _root_.map_bind, fixed_sample, bind_true, bind_true]
  refine avg_le_avg fun rho _ => (run_le g F (A := A) (t := t) _ ⟨rfl, rfl, fun _ h => (h rfl).elim, fun _ => rfl, fun _ h => by cases h⟩).trans (le_of_eq ?_)
  unfold run
  rw [LawfulMonad.bind_assoc, _root_.map_bind]
theorem solved (T : Tools) : Solves := fun F φ B _ => solves' T F φ B
end Rime.Estimates.Rest.Core
