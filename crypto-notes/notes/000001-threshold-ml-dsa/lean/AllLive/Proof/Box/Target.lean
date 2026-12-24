import AllLive.Proof.Box.TargetBase
import AllLive.Proof.Box.Key
/-! # The step to SelfTargetMSIS -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
open scoped ENNReal
variable {α β : Type} {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party) (B : Inner.Caller r)

theorem leaves_mono' {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (hP : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact hP a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
theorem leaves_and {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
/-- The state's seed, matrix and key stay. -/
def Fields (s₀ s : Inner.State r) : Prop := SetOk s ∧ s.rho = s₀.rho ∧ s.A = s₀.A ∧ s.t = s₀.t
theorem fields_answer (h : Bytes → P Out) (x : Call r) (s₀ s : Inner.State r) (hs : Fields s₀ s) :
    Leaves (fun y => Fields s₀ y.2) (Inner.answer C qs h x s) := by
  have keep : Leaves (fun y => y.2.rho = s.rho ∧ y.2.A = s.A ∧ y.2.t = s.t) (Inner.answer C qs h x s) := by
    cases x with
    | f y => exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
    | start mu => exact ⟨rfl, rfl, rfl⟩
    | bind m i off =>
      simp only [Inner.answer]
      rcases s.contents[m]? with _ | c
      · exact ⟨rfl, rfl, rfl⟩
      · dsimp only; split_ifs
        · refine leaves_bind (leaves_true _) fun b _ => leaves_bind (leaves_true _) fun x _ => ?_
          split_ifs <;> exact ⟨rfl, rfl, rfl⟩
        · exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
    | flag m i streams =>
      simp only [Inner.answer]
      rcases s.contents[m]? with _ | c
      · exact ⟨rfl, rfl, rfl⟩
      · dsimp only; split_ifs
        · exact leaves_map _ fun _ => ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
    | respond m i want =>
      simp only [Inner.answer]
      rcases s.contents[m]? with _ | c
      · exact ⟨rfl, rfl, rfl⟩
      · dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have ok := setOk_answer C qs h x s hs.1
  exact leaves_mono' (leaves_and ok keep) fun y hy =>
    ⟨hy.1, hy.2.1.trans hs.2.1, hy.2.2.1.trans hs.2.2.1, hy.2.2.2.trans hs.2.2.2⟩
theorem noDraw_look (set : Inner.Cover) (y : Bytes) : NoDraw (look call set y) := by
  unfold look; cases set y
  · exact noDraw_call y
  · exact noDraw_pure _
theorem noDraw_digest (set : Inner.Cover) (k : PK) (msg : Bytes) : NoDraw (digest (look call set) k msg) :=
  noDraw_bind (noDraw_look _ _) fun _ => noDraw_bind (noDraw_look _ _) fun _ => noDraw_pure _
theorem noDraw_recompute (set : Inner.Cover) (k : PK) (msg : Bytes) (s : Sig) : NoDraw (recompute (look call set) k msg s) :=
  noDraw_bind (noDraw_digest set k msg) fun _ => noDraw_bind (noDraw_look _ _) fun _ => noDraw_pure _
theorem noDraw_ending (o : Bytes × Sig) (s : Inner.State r) : NoDraw (Inner.ending call o s) := by
  refine noDraw_bind ?_ fun _ => noDraw_bind (noDraw_digest _ _ _) fun _ => noDraw_pure _
  refine noDraw_bind ?_ fun _ => noDraw_pure _
  refine noDraw_bind (noDraw_recompute _ _ _ _) fun y => ?_
  obtain ⟨mu, w1, c⟩ := y
  exact noDraw_bind (noDraw_look _ _) fun _ => noDraw_pure _
theorem noDraw_challengeOf (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : NoDraw (challengeOf (call : Bytes → P Out) mu w1) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem lazy_decide {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) (T : Tab V) :
    lazy ν ((fun P => decide P) <$> p) T true = lazy ν p T True := by
  rw [lazy_map, PMF.map_apply]
  rw [tsum_eq_single True fun P hP => by
    rw [if_neg]; intro e; apply hP; exact propext ⟨fun _ => trivial, fun _ => of_decide_eq_true e.symm⟩]
  simp
theorem bind_congr_leaves' {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {f f' : α → Prog Q R β}
    (e : ∀ a, P a → f a = f' a) : p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun v => ih v (h v))
/-- The test of SelfTargetMSIS on an output of the solver. -/
def stTail (a : Rho × Mat) (t : Vec 6 Fq) (m : World.Target) : P Prop := match m with
  | (mu, w1, z) => do
    let (_, c) ← challengeOf call mu w1
    pure (mu.length = 64 ∧ size (centred z) ≤ 724481 ∧
      size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (a.2.app z - scale c t))) ≤ 724481)
/-- What the solver does after its first state. -/
def solverTail (y : Inner.Shown r × Inner.State r) : P World.Target :=
  (B y.1).serve (Inner.answer C qs call) y.2 >>= fun r =>
    (fun y' => (y'.1, y'.2.1, r.1.2.z)) <$> recompute (look call r.2.set) r.2.pk r.1.1 r.1.2
theorem point_le (a : Rho × Mat) (t : Vec 6 Fq) (x : r.Party → Pair) :
    let y := Inner.begin C a (t - image a.2 (∑ j, x j)) x
    value C qs B y ≤ lazy (fun _ => unif Out) (solverTail C qs B y >>= stTail a t) (fun _ => none) True := by
  intro y
  have hy : Fields y.2 y.2 := ⟨fun z v h => by simp [y, Inner.begin] at h, rfl, rfl, rfl⟩
  have hpk : ∀ s : Inner.State r, Fields y.2 s → s.pk = .of a t := fun s hs => by
    simp only [Inner.State.pk, hs.2.1, hs.2.2.1, hs.2.2.2, y, Inner.begin, sub_add_cancel]
  rw [← lazy_decide]
  suffices hg : ∀ g : (z : Bytes) → Out, fixed g (innerRun C qs call (B y.1) y.2) true ≤
      1 * fixed g ((fun P => decide P) <$> (solverTail C qs B y >>= stTail a t)) true + fixed g (pure false : P Bool) true + 0 by
    have key := lazy_le (fun _ : Bytes => unif Out) _ _ _ 1 0 hg
    rw [lazy_pure, PMF.pure_apply, if_neg (by simp), one_mul, add_zero, add_zero] at key
    exact key
  intro g
  rw [one_mul, add_zero, fixed_pure, PMF.pure_apply, if_neg (by simp), add_zero]
  have leaves := leaves_serve_inv (Fields y.2) (Inner.answer C qs call) (fun x s hs => fields_answer C qs call x y.2 s hs) (B y.1) y.2 hy
  have e1 : innerRun C qs call (B y.1) y.2 = (B y.1).serve (Inner.answer C qs call) y.2 >>= fun r =>
      if Fields y.2 r.2 then Inner.ending call r.1 r.2 else pure false :=
    bind_congr_leaves' leaves fun r hr => by rw [if_pos hr]
  have e2 : (fun P => decide P) <$> (solverTail C qs B y >>= stTail a t) = (B y.1).serve (Inner.answer C qs call) y.2 >>= fun r =>
      (fun P => decide P) <$> (((fun y' => (y'.1, y'.2.1, r.1.2.z)) <$> recompute (look call r.2.set) r.2.pk r.1.1 r.1.2) >>=
        stTail a t) := by
    simp only [solverTail, LawfulMonad.bind_assoc, _root_.map_bind]
  rw [e1, e2, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r _ => ?_
  by_cases hr : Fields y.2 r.2
  · rw [if_pos hr, fixed_eval g (noDraw_ending _ _), PMF.pure_apply]
    split_ifs with he
    · have nd : NoDraw ((fun P => decide P) <$> ((fun y' => (y'.1, y'.2.1, r.1.2.z)) <$>
          recompute (look call r.2.set) r.2.pk r.1.1 r.1.2 >>= stTail a t)) := by
        refine noDraw_map _ (noDraw_bind (noDraw_map _ (noDraw_recompute _ _ _ _)) fun m => ?_)
        obtain ⟨mu, w1, z⟩ := m
        exact noDraw_bind (noDraw_challengeOf _ _) fun p => noDraw_pure _
      rw [fixed_eval g nd, PMF.pure_apply, if_pos]
      have := ending_solves g r.1 r.2 hr.1 a t (hpk r.2 hr) he.symm
      simp only [eval_map, eval_bind, stTail, eval_pure]
      exact (decide_eq_true this).symm
    · exact zero_le
  · rw [if_neg hr, fixed_pure, PMF.pure_apply, if_neg (by simp)]; exact zero_le
end AllLive.Proof.Steps
