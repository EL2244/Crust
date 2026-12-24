import Sylvanite.Proof.Math.Cost.QuietFn
import Sylvanite.Proof.Math.Final.PoprfTwin
/-! The forgery depends neither on the adversary's output nor on tests whose verdicts only reach it. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R} {α β υ : Type}
  {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {made : List (Named Leak)}

/-- The first program makes the calls of the second, and further tests. -/
inductive Padded : Forger M Leak α → Forger M Leak β → Prop
  | pure (a b) : Padded (.pure a) (.pure b)
  | query (q) {k k'} : (∀ r, Padded (k r) (k' r)) → Padded (.query q k) (.query q k')
  | sample {γ : Type} (p : PMF γ) {k k'} : (∀ r, Padded (k r) (k' r)) → Padded (.sample p k) (.sample p k')
  | extra (i t x y) {k c} : (∀ r, Padded (k r) c) → Padded (.query (.inr (.check i t x y)) k) c

variable (g : ∀ q : FQ M, υ → PMF (FR M Leak q × υ)) {H : ∀ q, R q}

theorem run_hon_of (hg : ∀ q u, g (.inl (.inr q)) u = PMF.pure (H q, u)) (c : Comp Q R α) (u) :
    (alone (hon c) : Forger M Leak α).run g u = (c.eval H).map (·, u) := by
  induction c with
  | pure a => exact (PMF.pure_map (·, u) a).symm
  | query q k ih => exact (congrArg (PMF.bind · _) (hg q u)).trans ((PMF.pure_bind ..).trans (ih _))
  | sample p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm

theorem run_liftL_fix (F : Triple → Bytes) (c : Forger M Leak α) (u) :
    (liftL c : WithFn M Leak α).run (fixR g F) u = c.run g u :=
  run_subst_ask (R := SumR (FR M Leak) fun _ => Bytes) Sum.inl _ c u

theorem stepF_clean (q) (s : S.Forging X) (hs : s.clean = s) {h : ∀ q, υ → PMF (_ × υ)} (u) :
    ∀ o ∈ ((S.stepF L X E made (M := M) (.inr q) s).run h u).support, o.1.2.clean = o.1.2 := by
  simp only [stepF]
  split_ifs
  · intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact hs
  · rw [run_map]; intro o ho; obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; rfl

/-- A test leaves a clean state as it is. -/
theorem check_idle (hg : ∀ q u, g (.inl (.inr q)) u = PMF.pure (H q, u)) (F : Triple → Bytes)
    (i t x y) (s : S.Forging X) (hs : s.clean = s) (u) :
    ∀ o ∈ ((S.stepF L X E made (.inr (.check i t x y)) s).run (fixR g F) u).support,
      o.1.2 = s ∧ o.2 = u := by
  simp only [stepF]
  split_ifs
  · intro o ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩
  rw [run_map]; intro o' ho'
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
  suffices o.1.2 = s ∧ o.2 = u from ⟨by dsimp only; rw [this.1]; exact hs, this.2⟩
  replace ho : o ∈ (((s.live.getD i none).elim (pure (([], false), s)) fun k => honF do
      let (_, ok) ← L.permit k.2 t x.length
      let v := ok && decide (F (i, t, x) = y)
      (fun l => (([l], v), s)) <$> L.verdict k.2 t x.length y.length v : WithFn M Leak _).run
      (fixR g F) u).support := by
    rw [callF, run_bind] at ho
    erw [PMF.bind_bind, PMF.pure_bind, PMF.pure_bind] at ho
    exact ho
  revert ho
  rcases s.live.getD i none with _ | k
  · intro ho; obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨rfl, rfl⟩
  simp only [Option.elim, honF, run_liftL_fix, run_hon_of g hg, eval_bind, eval_map,
    PMF.mem_support_map_iff, PMF.mem_support_bind_iff]
  rintro ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩
  exact ⟨rfl, rfl⟩

theorem clean_step (q) (s : S.Forging X) (hs : s.clean = s) {h : ∀ q, υ → PMF (_ × υ)} (u) :
    ∀ o ∈ ((S.stepF L X E made (M := M) q s).run h u).support, o.1.2.clean = o.1.2 := by
  have pu : ∀ {γ} {a : γ} {s' : S.Forging X}, s'.clean = s' → ∀ u, ∀ o ∈ ((pure (a, s') :
      WithFn M Leak _).run h u).support, o.1.2.clean = o.1.2 := fun e u o ho => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; exact e
  have bd : ∀ {γ δ} {c : WithFn M Leak γ} {k : γ → WithFn M Leak (δ × S.Forging X)} {u},
      (∀ a ∈ (c.run h u).support, ∀ o ∈ ((k a.1).run h a.2).support, o.1.2.clean = o.1.2) →
      ∀ o ∈ ((c >>= k).run h u).support, o.1.2.clean = o.1.2 := fun e o ho => by
    rw [run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho; exact e a ha o ho
  have tb : s.fn.table = [] := by rw [← hs]; rfl
  have ts : s.book.tested = [] := by rw [← hs]; rfl
  have cl : ∀ s' : S.Forging X, s'.fn.table = [] → s'.book.tested = [] → s'.clean = s' := by
    rintro ⟨⟨⟩, _, _, _, _, ⟨⟩, _, _⟩ rfl rfl; rfl
  rcases q with (q | q) | q
  · simp only [stepF, forgeStep, liftL, subst_map]; exact bd fun _ _ => pu hs _
  · simp only [stepF]
    split_ifs
    · exact bd fun _ _ => pu hs _
    unfold hashF
    refine bd fun r _ => ?_
    rcases L.parse q with _ | ⟨nm, t, x⟩
    · exact pu hs _
    dsimp only
    rcases (made.map Prod.snd).idxOf? (some nm) with _ | i
    · exact pu hs _
    refine bd ?_
    rintro ⟨⟨l, _ | _⟩, u⟩ -
    · exact pu hs _
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    split_ifs
    · unfold limitedF
      split_ifs
      · rw [bind_map_left]; exact bd fun _ _ => pu (cl _ (by exact tb) (by exact ts)) _
      · rw [bind_map_left]; exact bd fun _ _ => pu (cl _ (by exact tb) (by exact ts)) _
      · exact pu (cl _ (by exact tb) (by exact ts)) _
    · exact pu (cl _ (by exact tb) (by exact ts)) _
  · exact stepF_clean q s hs u

theorem Padded.fixed (hg : ∀ q u, g (.inl (.inr q)) u = PMF.pure (H q, u)) (F : Triple → Bytes)
    {A : Forger M Leak α} {B : Forger M Leak β} (h : Padded A B) (s : S.Forging X) (hs : s.clean = s) (u) :
    ((A.sim (S.stepF L X E made) s).run (fixR g F) u).map (fun o => (o.1.2.forgery, o.2)) =
      ((B.sim (S.stepF L X E made) s).run (fixR g F) u).map fun o => (o.1.2.forgery, o.2) := by
  induction h generalizing s u with
  | pure a b => simp [PMF.pure_map]
  | query q _ ih =>
    simp only [sim_query, run_bind, PMF.map_bind]
    exact bind_congr_support _ fun o ho => ih _ _ (clean_step q s hs u o ho) _
  | sample p _ ih => simp only [sim_sample, run_sample, PMF.map_bind, ih _ s hs]
  | extra i t x y _ ih =>
    simp only [sim_query, run_bind, PMF.map_bind]
    refine (bind_congr_support _ fun o ho => ?_).trans (PMF.bind_const ..)
    obtain ⟨e, e'⟩ := check_idle g hg F i t x y s hs u o ho
    rw [e, e']; exact ih _ s hs u

theorem Padded.run (hg : ∀ q u, g (.inl (.inr q)) u = PMF.pure (H q, u))
    {A : Forger M Leak α} {B : Forger M Leak β} (h : Padded A B) (n u) :
    (S.forger L X E n A).run g u = (S.forger L X E n B).run g u := by
  simp only [forger, run_bind]
  congr 1; funext ⟨made, u⟩
  have e : ∀ {γ} (C : Forger M Leak γ),
      ((fun o : γ × S.Forging X => o.2.forgery.getD (0, [], [])) <$> C.sim (S.forgeStep L X E made) {}).run g u =
      (Sylvanite.out (fun _ => S.out) ((fun o : (γ × S.Forging X) × υ => (o.1.2.forgery, o.2)) <$>
        (C.sim (S.stepF L X E made) {}).sim (keepR g) u) []).map fun o => (o.1.getD (0, [], []), o.2) :=
    fun C => by
      have := congrArg (PMF.map fun o : Option Forgery × υ => (o.1.getD (0, [], []), o.2)) (S.split_run L X E made g C {} u)
      rw [run_map, Sylvanite.out, run_map, run_keepR]
      simp only [PMF.map_comp, Function.comp_def] at this ⊢
      exact this
  rw [e, e]
  congr 1
  refine ro_eq_of_eval _ fun F _ => ?_
  have f : ∀ {γ} (c : WithFn M Leak γ), (c.sim (keepR g) u).eval F = c.run (fixR g F) u := fun c => by
    rw [eval_sim]; congr 1; funext q u
    rcases q with q | q
    · exact eval_coin ..
    · simp [keepR, fixR, PMF.pure_map]
  rw [eval_map, eval_map, f, f]
  exact h.fixed g hg F {} rfl u

/-! ### The three cases -/

theorem padded_map (f : α → β) (A : Forger M Leak α) : Padded (f <$> A) A := by
  induction A with
  | pure a => exact .pure ..
  | query q k ih => exact .query q ih
  | sample p k ih => exact .sample p ih

theorem padded_every {ι} (l : List ι) (i t : ι → _) (x y : ι → Bytes) (k : Bool → α) (b : β) :
    Padded (k <$> every (l.map fun a => Prod.snd <$>
      call (M := M) (RG := Srv.Ans Leak) (.check (i a) (t a) (x a) (y a)))) (.pure b) := by
  induction l generalizing k with
  | nil => exact .pure ..
  | cons a l ih =>
    refine .extra _ _ _ _ fun r => ?_
    have := ih fun c => k (r.2 && c)
    rw [← Functor.map_map (fun c => r.2 && c) k] at this
    exact this

theorem padded_omu (A : Forger M Leak Forgery) : Padded (S.omu A) A := by
  unfold omu
  generalize ({} : Book) = b
  rw [wrap_eq]
  induction A generalizing b with
  | pure a =>
    simp only [sim_pure, pure_bind']
    split_ifs
    · simpa using padded_every a.2.2 (fun _ => a.1) (fun _ => a.2.1) Prod.fst Prod.snd id a
    · exact .pure ..
  | query q k ih => rcases q with q | q <;> exact .query _ fun r => ih r _
  | sample p k ih => exact .sample p fun r => ih r b

/-- In every model that is an average over functions. -/
theorem Padded.omuAdv {ok} (hM : M.Pointwise ok) (S' : Scheme Q R Leak) {A : Forger M Leak α}
    {B : Forger M Leak β} (h : Padded A B) (n) :
    S'.omuAdv (S.forger L X E n A) ≤ S'.omuAdv (S.forger L X E n B) := by
  simp only [Scheme.omuAdv, real, real_omu, serve_withBook, bind_map_left]
  refine le_of_le_of_eq (hM.true_le (a := 1) (ε := 0) fun H _ τ e t => le_of_eq ?_)
    ((add_zero _).trans (one_mul _))
  rw [add_zero, one_mul, at_run_bind_hon, at_run_bind_hon, at_run, at_run, serve_eq_drive, serve_eq_drive]
  rw [drive, drive]
  erw [run_sim, run_sim, h.run (H := H) _ fun q u => by simp [compose, driveH, PMF.pure_map]]

end Sylvanite.Final.Scheme
