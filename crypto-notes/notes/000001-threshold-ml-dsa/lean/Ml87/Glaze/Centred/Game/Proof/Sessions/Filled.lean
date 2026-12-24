import Ml87.Glaze.Centred.Game.Proof.Sessions.Runs
import Ml87.Glaze.Common.Tools.Same
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Filled` at the constants of ML-DSA-87.
/-! # Sessions: more parties may count as corrupt -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

section General
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {C U : Finset τ.Id}
theorem below_runs {p : Prog O RO α} {P : α → Prop} (hp : Runs (fun _ => True) P p) {f f' : α → Prog O RO Prop}
    (e : ∀ a, P a → (f a).Below (f' a)) : (p >>= f).Below (p >>= f') := fun σ h s => by
  simp only [mean_lawWith_seq]
  exact mean_mono _ fun r hr => e r.1 (hp.law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial r hr).1 σ h r.2
theorem below_never {p p' : Prog O RO Prop} (hp : Runs (fun _ => True) Not p) : p.Below p' := fun σ h s =>
  mean_le _ fun r hr => by
    rw [ind_neg (hp.law (J := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial r hr).1]; exact zero_le
/-- What the step asks of scheme and model: resources that read no corrupt set, steps with no notes, no later corruption, and a
rule on steps that a shorter log meets too. -/
structure Fillable (M : Model S) : Prop where
  blind : ∀ bad bad', S.ideal bad = S.ideal bad'
  silent : ∀ i run x c s, Runs (fun _ => True) (fun r => r.1.2 = []) (S.step i run x c s)
  static : ∀ w i, ¬ M.corruptible w i
  shorter : ∀ w w' : Log S, (∀ i run x o n, .step i run x o n ∈ w'.events → Event.step i run x o n ∈ w.events) →
    ∀ i run x, M.allows w i run x → M.allows w' i run x
theorem link_blind (h : Fillable M) (bad bad' i) : S.link bad i = S.link bad' i := by
  funext x z; cases x
  · rfl
  · simp only [Scheme.link, h.blind bad bad']
/-- The code of a corrupt machine, run through the moves of the game. -/
theorem serve_obey (h : Fillable M) (i : τ.Id) (bad) (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) (c : Config S) (hi : c.log.Corrupt i) :
    (Rounds.obey i p).serve M.answer c = (fun r => (some r.1, { c with shared := r.2 })) <$> p.serve (S.link bad i) c.shared := by
  induction p generalizing c with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b c hi)
  | ask x k ih =>
    cases x with
    | inl x => exact congrArg (Prog.ask x) (funext fun y => ih y c hi)
    | inr a =>
      rw [Rounds.obey, Prog.ask_eq, serve_seq, serve_call]
      simp only [Model.answer, Option.mem_def, Option.some.injEq, forall_eq', hi, if_true, bind_map_left]
      rw [h.blind _ bad, Prog.ask_eq, serve_seq, serve_call, map_bind]
      exact congrArg _ (funext fun r => ih r.1 { c with shared := r.2 } hi)
/-- The game with `C` corrupt is in the state `s`, while the filled adversary keeps `t` and its game is in the state `c`. -/
structure FillState (C U : Finset τ.Id) (s : Config S) (t : Log S × (τ.Id → Option S.State)) (c : Config S) : Prop where
  log : s.log = t.1
  shared : s.shared = c.shared
  state : ∀ i, s.state i = (t.2 i).getD (c.state i)
  inner : ∀ i, t.1.Corrupt i ↔ i ∈ C
  outer : ∀ i, c.log.Corrupt i ↔ i ∈ U
  held : ∀ i, t.2 i = none ↔ i ∉ U
  pub : c.log.pub = t.1.pub
  sub : ∀ i run x o n, .step i run x o n ∈ c.log.events → Event.step i run x o n ∈ t.1.events
  quiet : ∀ i run x o n, .step i run x o n ∈ t.1.events → n = []
theorem corrupt_step (w : Log S) (i run x o n l) : (w.add (.step i run x o n)).Corrupt l ↔ w.Corrupt l := by
  simp [Log.Corrupt, Log.add]
theorem filling_below (h : Fillable M) (sub : C ⊆ U) (x : Move S) {s t c} (F : FillState C U s t c) {f f'}
    (e : ∀ a s t c, FillState C U s t c → (f (a, s)).Below (f' ((a, t), c))) :
    (M.answer x s >>= f).Below ((filling M C x t).serve M.answer c >>= f') := by
  obtain ⟨w, st, z⟩ := s
  obtain ⟨w', held⟩ := t
  obtain rfl : w = w' := F.log
  obtain rfl : z = c.shared := F.shared
  rcases x with x | ⟨i, run, x⟩ | i | ⟨l, x⟩
  · simp only [filling, Model.answer, serve_map, serve_call, bind_map_left]
    exact Prog.Below.right _ fun a => e _ _ _ _ F
  · simp only [filling, Model.answer, F.inner i]
    split_ifs with a
    swap; · exact e _ _ _ _ F
    have q (k z bad) := Runs.serve (h := S.link bad i) (J := fun _ => True) (ok' := fun _ => True)
      (fun _ _ _ _ => Runs.all _) (h.silent i run x k (st i)) (s := z) trivial
    have qs (y : S.Out × List (Note τ)) (hy : y.2 = []) (i' run' x' o n)
        (b : Event.step i' run' x' o n ∈ (w.add (.step i run x y.1 y.2)).events) : n = [] := by
      rcases List.mem_cons.1 b with b | b
      · cases b; exact hy
      · exact F.quiet _ _ _ _ _ b
    have es := F.state i
    rcases hi : held i with _ | u
    · have hU := (F.held i).1 hi
      simp only [hi, Option.getD_none] at es
      simp only [Option.elim, serve_seq, serve_map, serve_call, bind_map_left, Model.answer, bind_assoc]
      rw [if_pos ⟨fun b => hU ((F.outer i).1 b), h.shorter _ _ F.sub _ _ _ a.2.1, fun b y ⟨o, n, d⟩ => a.2.2 b y ⟨o, n, F.sub _ _ _ _ _ d⟩⟩,
        link_blind h c.log.Corrupt w.Corrupt, ← es]
      simp only [bind_assoc]
      refine Prog.Below.right _ fun k => below_runs (q k _ _) fun r hr => e _ _ _ _ ⟨rfl, rfl, fun l => ?_,
        fun l => (corrupt_step ..).trans (F.inner l), fun l => (corrupt_step ..).trans (F.outer l), fun l => ?_, F.pub,
        fun _ _ _ _ _ b => ?_, qs _ hr.1⟩
      · by_cases b : l = i
        · simp [b]
        · simpa [update_of_ne b] using F.state l
      · by_cases b : l = i
        · simpa [b] using hU
        · simpa [update_of_ne b] using F.held l
      · exact (List.mem_cons.1 b).elim (fun b => b ▸ List.mem_cons_self) fun b => List.mem_cons_of_mem _ (F.sub _ _ _ _ _ b)
    · have hU : i ∈ U := by_contra fun b => by cases hi.symm.trans ((F.held i).2 b)
      simp only [hi, Option.getD_some] at es
      simp only [Option.elim, serve_seq, serve_map, serve_sample, bind_map_left, bind_assoc,
        serve_obey h i w.Corrupt _ c ((F.outer i).2 hU), ← es]
      refine Prog.Below.right _ fun k => below_runs (q k _ _) fun r hr => e _ _ _ _ ⟨rfl, rfl, fun l => ?_,
        fun l => (corrupt_step ..).trans (F.inner l), F.outer, fun l => ?_, F.pub,
        fun _ _ _ _ _ b => List.mem_cons_of_mem _ (F.sub _ _ _ _ _ b), qs _ hr.1⟩
      · by_cases b : l = i
        · simp [b]
        · simpa [update_of_ne b] using F.state l
      · by_cases b : l = i
        · simpa [b] using hU
        · simpa [update_of_ne b] using F.held l
  · simp only [filling, Model.answer, h.static, false_and, if_false]
    exact e _ _ _ _ F
  · simp only [filling, Model.answer, F.inner]
    split_ifs with a
    swap; · exact e _ _ _ _ F
    simp only [serve_map, serve_call, bind_map_left, Model.answer]
    rw [if_pos fun i hi => (F.outer i).2 (sub (a i hi)), h.blind c.log.Corrupt w.Corrupt, bind_map_left]
    exact Prog.Below.right _ fun r => e _ _ _ _ { F with shared := rfl }
theorem filled_run (h : Fillable M) (sub : C ⊆ U) (p : Prog (Move S) Move.Reply α) {s t c} (F : FillState C U s t c) {f f'}
    (e : ∀ a s t c, FillState C U s t c → (f (a, s)).Below (f' ((a, t), c))) :
    (p.serve M.answer s >>= f).Below ((p.serve (filling M C) t).serve M.answer c >>= f') := by
  induction p using Prog.induction_do generalizing s t c with
  | hp a => exact e _ _ _ _ F
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, serve_map, bind_map_left, bind_assoc]
    exact Prog.Below.right _ fun b => ih b F
  | hc x k ih =>
    simp only [serve_seq, serve_call, bind_assoc]
    exact filling_below h sub x F fun a s t c F => ih a F
theorem fill_below (h : Fillable M) (sub : C ⊆ U) {win win' : Goal S α} (e : ∀ a s t c, FillState C U s t c → (win a s).Below (win' a c))
    (A : Adversary S α) : (M.game C win A).Below (M.game U win' (fill M C A)) := by
  simp only [Model.game, Model.play, bind_assoc]
  refine Prog.Below.right _ fun ⟨pub, state, shared⟩ => ?_
  have a : (fun i => if i ∈ C then if i ∈ U then some (state i) else none else none) = fun i => if i ∈ C then some (state i) else none :=
    funext fun i => by by_cases b : i ∈ C; simp [b, sub b]; simp [b]
  simp only [fill, serve_map, bind_map_left, a]
  refine filled_run h sub _ ?_ ?_
  swap; · exact e
  refine ⟨rfl, rfl, fun i => ?_, ?_, ?_, fun i => ?_, rfl, ?_, ?_⟩
  · dsimp only; split_ifs <;> rfl
  all_goals simp [Log.Corrupt]
end General

variable {Γ : Setting}
theorem fillable (Qa Qs : ℕ) : Fillable (model Γ Qa Qs) where
  blind _ _ := rfl
  silent _ _ _ _ _ := Runs.map ((Runs.all _).mono (fun _ => id) fun _ _ => rfl)
  static _ _ := id
  shorter w w' h i run x a := by
    have hj : joins w' ⊆ joins w := fun p hp => by
      simp only [joins, List.mem_toFinset, List.mem_filterMap] at hp ⊢
      obtain ⟨e, he, b⟩ := hp
      cases e with
      | step => exact ⟨_, h _ _ _ _ _ he, b⟩
      | corrupt => simp at b
    have ha : answers w' ⊆ answers w := fun p hp => by
      simp only [answers, List.mem_toFinset, List.mem_filterMap] at hp ⊢
      obtain ⟨e, he, b⟩ := hp
      cases e with
      | step => exact ⟨_, h _ _ _ _ _ he, b⟩
      | corrupt => simp at b
    rcases x with x | x
    · trivial
    cases x <;> first
      | trivial
      | exact le_trans (sum_le_sum_of_subset (insert_subset_insert _ hj)) a
      | exact le_trans (card_le_card (insert_subset_insert _ ha)) a
theorem filled_holds : Filled := fun Γ n C U _ A _ sub _ => by
  refine Prog.Below.pr (fill_below (fillable ..) sub (fun f s t c F => ?_) A) _
  simp only [Model.unapproved, Model.forged, Model.valid, plainWin, bind_assoc, pure_bind]
  by_cases o : f.origin = holding s.log.pub.1
  · rw [F.pub, ← F.log, o]
    refine Prog.Below.right _ fun v => Prog.Below.pure fun a => ⟨a.1.1, fun i run r ⟨out, nt, st⟩ hr hm => a.2 _ .first ?_⟩
    exact ⟨r, ⟨hr.trans o.symm, hm⟩, i, o ▸ mem_univ i, i, rfl, run, out, nt, F.log ▸ F.sub _ _ _ _ _ st⟩
  · refine below_never ((Runs.all _).bind fun v _ => Runs.pure fun a => a.1.2.1.elim o ?_)
    rintro ⟨_, -, i, -, run, aux, -, x, out, nt, st, hn⟩
    rw [F.log] at st; rw [F.quiet _ _ _ _ _ st] at hn; cases hn

end Glaze.Game.Sess
