import AllLive.Proof.Sessions.ApartBase
/-! # Parts: two logged points with one digest, before Factor -/
noncomputable section
namespace AllLive.Proof.Par
open Classical Common Common.Hop Function
open Finset hiding image
open Rime.Share (on_last on_split collide_le calls_lower mass_dig unif_head leaves_imp leaves_logger)
variable {G : Setting} {Q : Type} {R : Q → Type}

/-- The verdict with no test of the log, and the log at the end. -/
def ending (m : Sim G R) (o : Output) (s : All G) : Prog Q R (Bool × Kept G) :=
  (fun y => (decide (¬ s.1.k.lost ∧ s.2.1.dealt.isSome ∧ y.1 ∧ o.1.length < 256 ∧ Unbound s.2.1.bound o.1 o.2.1), y.2)) <$>
    onF m (accepts call 55 s.1.k.pk (format o.1 o.2.1) o.2.2) s.2.2
theorem final_eq (m : Sim G R) (sharp o s) :
    final m sharp o s = (fun r => r.1 && (!sharp || decide r.2.Apart)) <$> ending m o s := by
  unfold final ending
  rw [Functor.map_map]
  congr 1; funext y; cases sharp <;> simp [and_assoc, Bool.and_assoc]
/-- Answers to oracle calls keep the state. -/
theorem reply_keeps (m : Sim G R) (x) (s : All G) (o : isOra x = true) : Leaves (fun r => r.2 = s) (reply m x s) := by
  rcases x with (y | x) | x
  · exact leaves_map _ fun _ => rfl
  · exact leaves_map _ fun _ => rfl
  · cases o
theorem few_redrawn (split exact : Bool) : (redrawn (G := G) split exact).Few fun _ => true where
  h b w x := by
    cases x with
    | commit gid j sd =>
      simp only [redrawn, early, tokened, reads]
      cases w (gid, j, sd)
      · exact Law.calls_mono (calls_one _) (by norm_num)
      · exact calls_pure _
    | commitPad gid j sd k =>
      simp only [redrawn, early, tokened, reads]
      cases w (gid, j, sd)
      · cases split
        · exact Law.calls_mono (calls_one _) (by norm_num)
        · exact calls_le (n := 1) (m := 1) (calls_one _) (fun _ => calls_map _ (calls_one _)) (by norm_num)
      · exact calls_pure _
    | expandA rho =>
      simp only [redrawn, early, tokened, reads, planted]
      split_ifs
      · exact calls_pure _
      · exact Law.calls_mono (calls_one _) (by norm_num)
    | _ => exact Law.calls_mono (calls_one _) (by norm_num)
  f _ := calls_one _
  close _ _ _ _ := by
    simp only [redrawn]
    refine calls_le (n := 0) (m := 1) (calls_sample _) (fun ok => ?_) (by omega)
    cases ok
    · exact calls_pure _
    · exact calls_le (n := 1) (m := 0) (calls_one _) (fun _ => calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_pure _) le_rfl) (by omega)
  shown _ := calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_pure _) le_rfl) (by omega)
  test _ _ _ _ _ := by
    simp only [redrawn]
    refine calls_le (n := 0) (m := 0) (calls_sample _) (fun ok => ?_) (by omega)
    cases ok
    · exact calls_pure _
    · exact calls_map _ (calls_sample _)
  mask _ _ _ _ _ _ _ := calls_map _ (Law.calls_mono (calls_each (n := 1) fun _ => calls_ite (by
    simp only [pairMask]; exact calls_one _) (calls_pure _)) (by omega))

theorem mass_mark (x : Point G.r G.κ) (w : watchL (G := G) (.s x) = true) (d : Dig) :
    x.law.toOuterMeasure {y | markL (G := G) (.s x) y = d} ≤ .ofReal (1 / 2 ^ 512) := by
  cases x with
  | commit => exact mass_dig (unif Dig) id (PMF.map_id _) d
  | session => exact mass_dig (unif Dig) id (PMF.map_id _) d
  | label => exact mass_dig (unif Dig) id (PMF.map_id _) d
  | _ => cases w

theorem _root_.AllLive.Proof.parts : Parts := fun G A _ _ v M hv hM => fun σ => by
  let m : Sim G (Low.Ans (G := G)) := red G
  have e (b : Bool) : (stored σ false m b).chance A = (Game.on (Low.law false) (begin σ) (reply m) fun o s =>
      (fun r => r.1 && (!b || decide r.2.Apart)) <$> ending m o s).chance A :=
    on_last _ _ _ A fun o s _ => by rw [final_eq]
  have h := on_split (Low.law false) (begin σ) (reply m) (ending m) A (fun r => r.1 && (!false || decide r.2.Apart))
    (fun r => r.1 && (!true || decide r.2.Apart)) (fun r => decide ¬ r.2.Apart) fun r h => by
      by_cases a : r.2.Apart <;> simp_all
  rw [← e, ← e] at h
  refine h.trans (add_le_add_right ?_ _)
  have few := few_redrawn (G := G) false false
  refine collide_le _ _ _ A watchL Rime.tools isOra _ markL (fun (s : All G) L => Held s.2.2 L) (fun _ _ _ _ he => nomatch he)
    (fun x s L o c => ?_) (fun x s L o c => ?_) (fun a s L c => ?_) v 1 _ _ (by positivity) (fun x s o => ?_) hv
    (fun z z' y' w _ _ => ?_) ((Rime.tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) _ ⟨fun i => Law.calls_iff.1 (calls_lower _ (calls_begin σ)),
      fun x s _ _ => Law.calls_iff.1 (calls_lower _ ?_), fun a s _ => calls_lower _ ?_⟩)
  · exact leaves_imp (reply_keeps m x s o) fun r e => e ▸ c
  · rcases x with (y | x) | x
    · exact absurd rfl o
    · exact absurd rfl o
    · show Leaves _ ((Prog.bind _ _).serve _ _)
      rw [Law.serve_bind]
      exact leaves_bind ((cov_step s.1 x s.2.1).run _ L c) fun _ a => a
  · show Leaves _ ((Prog.bind _ _).serve _ _)
    rw [Law.serve_bind]
    refine leaves_bind (P := fun r => Held r.1.2 r.2) ?_ fun r c e A => of_decide_eq_true e fun a ha b hb ab => ?_
    · show Leaves _ ((Prog.bind _ _).serve _ _)
      rw [Law.serve_bind]
      exact leaves_bind ((cov_onF _).run _ L c) fun _ a => a
    · obtain ⟨y, m, e⟩ := c a ha; obtain ⟨y', m', e'⟩ := c b hb
      exact A _ m _ m' (e.trans (ab.trans e'.symm))
  · rcases x with (y | x) | x
    · exact ⟨call (Sum.inr (Low.f y)), rfl, fun _ => weigh_side _ le_rfl⟩
    · refine ⟨lower (m.h s.1 s.2.2.written x), Common.via_map _ _ _, fun _ => ?_⟩
      simp only [m, red, redrawn, early, tokened]
      cases x with
      | commit gid j sd => simp only [reads]; cases s.2.2.written (gid, j, sd) <;> [exact weigh_side _ le_rfl; trivial]
      | commitPad gid j sd k => simp only [reads]; cases s.2.2.written (gid, j, sd) <;> [exact weigh_side _ le_rfl; trivial]
      | expandA rho =>
        simp only [reads, planted]
        by_cases hr : rho = s.1.k.a.1
        · simp only [hr, if_true]; trivial
        · simp only [hr, if_false]; exact weigh_side _ le_rfl
      | _ => exact weigh_side _ le_rfl
    · cases o
  · cases z with
    | s x =>
      exact mass_mark x w _
    | f y => exact mass_dig _ head unif_head _
    | tok n => exact mass_dig _ id (PMF.map_id _) _
    | _ => cases w
  · rcases x with (y | x) | x
    · exact Law.calls_mono (calls_map _ (few.f y)) (by unfold effort; omega)
    · exact Law.calls_mono (calls_map _ (few.h _ _ x)) (by unfold effort; omega)
    · exact calls_reply few x s
  · exact calls_map _ (calls_map _ (Law.calls_mono ((kc_onF few (calls_accepts calls_one 55 _ _ _)).run _) (by unfold effort; omega)))
end AllLive.Proof.Par
