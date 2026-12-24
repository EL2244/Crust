import Graupel.Adaptive.Keygen.Proof.IdealRun.Link
/-! # The game with one party: each call keeps the relation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Bridge
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Point View Reply Stream Made Others Public Ideal handed Fine keysAt chosenKeys chosenKit)
open Graupel.Keygen.Whole.Bridge (alone put_other answer_step)
open Graupel.Release (Entry)

variable (T N : ℕ) (h : Party) {E : Evaluator} (F : Primitives E) (P : Public) (κ : Made) (I : Ideal) (R : Others) (t₀ : Table)
  (d₀ : Digest) (x : Party → RQ) (K : Party × Party → Key)
/-- The reduction and the ideal game as one host. -/
def both (c : Solo.Call T N F ⊕ Names) (u : Bench × After.Play F T N) :
    Code (Tamper.Named (Solo.Call.Ans T N F) Names c × Bench × After.Play F T N) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (answering T N h F c u.1).serve (below T N F) u.2
/-- The results of one call agree, unless the change came on a view that is not fine. -/
def Agree {ρ : Type} (r : (ρ × Stage T N F) × Answers) (r' : (ρ × Bench × After.Play F T N) × Answers) : Prop :=
  Spoilt P κ I R r.1.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Tie T N h F P κ I R t₀ d₀ x K (r.1.2, r.2) (r'.1.2, r'.2)
/-- One call under the two hosts. -/
abbrev Joint (c : Solo.Call T N F ⊕ Names) (n : Option Names) (s : Solo) (g : Config (scheme F T N)) (l : List Entry)
    (a : Party → RQ) (u : After.Play F T N) (t : Answers) : Prop :=
  Coupled (Agree T N h F P κ I R t₀ d₀ x K) 1 0
    (lawWith (ro dist) (fixed T N h F (total P κ I R) K c (n, s, g, l)) (sow P t))
    (lawWith (ro dist) (both T N h F c (bench T N h F P κ I R n s g a, u)) t)

/-! ## The answers of the two hosts -/
section
variable {T N h F K} {w : Held} {n : Option Names} {s : Solo} {g : Config (scheme F T N)} {l : List Entry} {k : Bench}
  {u : After.Play F T N}
theorem left_move {m : Move (scheme F T N)} (e : s.held = 0) (o : s.Open T N h F m) (y : Keys) :
    fixed T N h F w K (.inl (.move m)) (n, s, g, l) = (fun r => (r.1, n, s, r.2,
      After.entries F T N Tamper.Release.Answered y g m r.1 ++ l)) <$> onQuery ((model F T N).answer m g) := by
  have o' : (s.holding N h n w).Open T N h F m := by cases m <;> exact o
  have e' : ({ s.holding N h n w with held := 0 } : Solo) = s := by cases s; cases e; rfl
  simp only [fixed, Solo.answer, if_pos o', signing, Functor.map_map, e']
  rfl
theorem left_closed {m : Move (scheme F T N)} (e : s.held = 0) (o : ¬ s.Open T N h F m) :
    fixed T N h F w K (.inl (.move m)) (n, s, g, l) = pure (refusal T N F m, n, s, g, l) := by
  have o' : ¬ (s.holding N h n w).Open T N h F m := by cases m <;> exact o
  cases s; cases e
  simp only [fixed, Solo.answer, if_neg o']
  rfl
theorem right_pass {m : Move (scheme F T N)} (o : ∀ i, m ≠ .corrupt i) :
    both T N h F (.inl (.move m)) (k, u) = (fun r => (r.1, k, r.2)) <$> below T N F (.inl (.inl (.inl m))) u := by
  have e : answering T N h F (.inl (.move m)) k = (·, k) <$> pass T N F m := by
    cases m
    exacts [rfl, rfl, (o _ rfl).elim, rfl]
  simp only [both, e, pass, serve_map, serve_call, Functor.map_map]
theorem right_fall {i : Party} (o : i ≠ h) : both T N h F (.inl (.move (.corrupt i))) (k, u) =
    (fun r => r.1.elim (none, k, r.2) fun y => (some (if k.s.changed then y else blank T N i), { k with
        fallen := insert i k.fallen
        s.lift := update k.s.lift i (unlisted k.kit.pub (y.1.secrets.share - k.added i)) }, r.2)) <$>
      below T N F (.inl (.inl (.inl (.corrupt i)))) u := by
  simp only [both, answering, if_neg o, pass, serve_map, serve_call, Functor.map_map]
  refine congrArg (· <$> _) (funext fun r => ?_)
  rcases r with ⟨_ | _, _⟩ <;> rfl
/-- Whether a party may fall reads the events of the log alone. -/
theorem falls_iff {w w' : Log (scheme F T N)} (e : w'.events = w.events) (i : Party) :
    (model F T N).corruptible w' i ∧ ¬ w'.Corrupt i ↔ (model F T N).corruptible w i ∧ ¬ w.Corrupt i := by
  cases w; cases w'; cases e; rfl
/-- The record reads the state of the party that moves. -/
theorem entries_eq (y : Keys) {g' : Config (scheme F T N)} {i : Party} (e : g'.state i = g.state i) (run m r) :
    After.entries F T N Tamper.Release.Answered y g' (.step i run m) r = After.entries F T N Tamper.Release.Answered y g (.step i run m) r := by
  rcases m with m | m
  · rfl
  rcases r with _ | ⟨o, _⟩
  · cases m <;> rfl
  cases m <;> cases o <;> first | rfl | simp only [After.entries, e]
theorem entries_none (y : Keys) (i run m) : After.entries F T N Tamper.Release.Answered y g (.step i run m) none = [] := by
  rcases m with m | m
  · rfl
  · cases m <;> rfl
theorem entries_fall (y : Keys) (i r) : After.entries F T N Tamper.Release.Answered y g (.corrupt i) r = [] := rfl
end

variable {T N h F P κ I R t₀ d₀ x K} {n : Option Names} {s : Solo} {g : Config (scheme F T N)} {l : List Entry} {a : Party → RQ}
  {u : After.Play F T N} {t : Answers} (hg : Good T N h F (total P κ I R) ((n, s, g, l), sow P t)) (hl : s.lift = unlisted P ∘ x)
  (hu : Games T N F P κ I R t₀ d₀ x K s g l a u)
include hl hu
theorem same {ρ : Type} (y : ρ) (t : Answers) : Agree T N h F P κ I R t₀ d₀ x K ((y, n, s, g, l), sow P t)
    ((y, bench T N h F P κ I R n s g a, u), t) := .inr ⟨rfl, rfl, hl, a, rfl, hu⟩
include hg
theorem emptied : ({ s.holding N h n (total P κ I R) with held := 0 } : Solo) = s := by
  have e : s.held = 0 := hg.empty
  cases s; cases e; rfl
omit hl hu in
theorem last (e : s.changed = true) : s.round = 31 := (hg.order.changed e).1
theorem joint_name (σ : Names) : Joint T N h F P κ I R t₀ d₀ x K (.inr σ) n s g l a u t := by
  cases n with
  | some _ => exact Coupled.pure (same hl hu () t)
  | none =>
    refine Coupled.pure (.inr ⟨rfl, rfl, hl, a, rfl, hu.imp id fun e => ?_⟩)
    cases (hg.waits rfl).symm.trans (last hg e.1)
theorem joint_stream (z : Stream) : Joint T N h F P κ I R t₀ d₀ x K (.inl (.stream z)) n s g l a u t := by
  have e : both T N h F (.inl (.stream z)) (bench T N h F P κ I R n s g a, u) =
      (·, bench T N h F P κ I R n s g a, u) <$> (call (Sum.inr z) : Code _).via (plant P) := by
    simp only [both, answering, serve_map, Functor.map_map, via_call]
    exact (congrArg _ (below_relay P T N F (.inr z) u)).trans (Functor.map_map ..)
  have e' : fixed T N h F (total P κ I R) K (.inl (.stream z)) (n, s, g, l) = (·, n, s, g, l) <$> (call (Sum.inr z) : Code _) := by
    simp only [fixed, Solo.answer, Functor.map_map, emptied hg hl hu]
  rw [Joint, e, e']
  exact coupled_code P _ _ _ t fun y t' _ => same hl hu y t'
theorem joint_list (i : Party) : Joint T N h F P κ I R t₀ d₀ x K (.inl (.list i)) n s g l a u t := by
  have e' : fixed T N h F (total P κ I R) K (.inl (.list i)) (n, s, g, l) = pure (s.list i, n, s, g, l) := by
    simp only [fixed, Solo.answer, map_pure, emptied hg hl hu]; rfl
  rw [Joint, e']
  exact Coupled.pure (same hl hu _ t)
theorem joint_point (i : Party) : Joint T N h F P κ I R t₀ d₀ x K (.inl (.point i)) n s g l a u t := by
  have e' : fixed T N h F (total P κ I R) K (.inl (.point i)) (n, s, g, l) =
      pure (if i ∈ fallen T N F g then some (s.point i) else none, n, s, g, l) := by
    simp only [fixed, Solo.answer, map_pure, emptied hg hl hu]; rfl
  have e : both T N h F (.inl (.point i)) (bench T N h F P κ I R n s g a, u) =
      pure (if i ∈ fallen T N F g then some (s.point i) else none, bench T N h F P κ I R n s g a, u) := by
    refine congrArg (fun y => (pure (y, bench T N h F P κ I R n s g a, u) : Code _)) (ite_congr rfl (fun m => congrArg (fun y => some (s.given i + y)) (if_pos m)) fun _ => rfl)
  rw [Joint, e, e']
  exact Coupled.pure (same hl hu _ t)
theorem joint_reply (r : Reply) : Joint T N h F P κ I R t₀ d₀ x K (.inl (.reply r)) n s g l a u t := by
  have e : both T N h F (.inl (.reply r)) (bench T N h F P κ I R n s g a, u) =
      (fun y => (y.1, { bench T N h F P κ I R n s g a with s := y.2 }, u)) <$>
        ((mirror N h P κ I R n (fallen T N F g) s).step T N h (fallen T N F g) r).via (plant P) := by
    simp only [both, answering, serve_map, Functor.map_map]
    exact (congrArg _ (below_via P T N F _ u)).trans (Functor.map_map ..)
  have e' : fixed T N h F (total P κ I R) K (.inl (.reply r)) (n, s, g, l) = (fun y => (y.1, n, { y.2 with held := 0 }, g, l)) <$>
      (s.holding N h n (total P κ I R)).step T N h (fallen T N F g) r := by
    simp only [fixed, Solo.answer, Functor.map_map]
  rw [Joint, e, e']
  by_cases idle : s.round = 21 ∨ s.round = 31
  · have one (s' : Solo) (c : s'.round = s.round) : s'.step T N h (fallen T N F g) r = pure (none, s') :=
      idle.elim (fun d => step_waits T N h _ s' r (c.trans d)) fun d => step_last T N h _ s' r (c.trans d)
    rw [one (s.holding N h n (total P κ I R)) rfl, one (mirror N h P κ I R n (fallen T N F g) s) rfl, map_pure, emptied hg hl hu]
    exact Coupled.pure (same hl hu _ t)
  rcases n with _ | σ
  · exact (idle (.inl (hg.waits rfl))).elim
  rcases hu with hu | hu
  swap
  · exact (idle (.inr (hg.order.changed hu.1).1)).elim
  rw [show (mirror N h P κ I R (some σ) (fallen T N F g) s).step T N h (fallen T N F g) r = _ from
    step_lift T N h _ (s.holding N h (some σ) (total P κ I R)) r (y := mask (fallen T N F g) s.lift) fun j m => if_pos m,
    via_map, Functor.map_map]
  refine coupled_code P _ _ _ t fun y t' hy => ?_
  obtain ⟨k₁, k₂, k₃⟩ := lawWith_leaves (step_keeps T N h _ _ r) _ _ hy
  refine .inr ⟨rfl, rfl, k₂.trans hl, a, ?_, .inl ⟨k₃.trans hu.1, hu.2⟩⟩
  obtain ⟨o, _, _, _, _, _, _, _⟩ := y
  cases k₁; cases k₂
  rfl
theorem joint_change (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value) (d : Rest) :
    Joint T N h F P κ I R t₀ d₀ x K (.inl (.change d)) n s g l a u t := by
  have ready : (mirror N h P κ I R n (fallen T N F g) s).Ready N h ↔ (s.holding N h n (total P κ I R)).Ready N h := by
    rcases n with _ | σ
    · have : s.round = 21 := hg.waits rfl
      exact iff_of_false (fun e => by cases this.symm.trans e.2.1) fun e => by cases this.symm.trans e.2.1
    · rfl
  by_cases c : (s.holding N h n (total P κ I R)).Ready N h
  swap
  · have e' : fixed T N h F (total P κ I R) K (.inl (.change d)) (n, s, g, l) = pure ((), n, s, g, l) := by
      simp only [fixed, Solo.answer, if_neg c, map_pure, emptied hg hl hu]
    have e : answering T N h F (.inl (.change d)) (bench T N h F P κ I R n s g a) = pure ((), bench T N h F P κ I R n s g a) :=
      if_neg (mt ready.1 c)
    rw [Joint, e', both, e]
    exact Coupled.pure (same hl hu _ t)
  rcases hu with ⟨-, rfl, rfl, -, rfl⟩ | hu
  swap
  · exact (c.1 hu.1).elim
  have e' : fixed T N h F (total P κ I R) K (.inl (.change d)) (n, s, g, []) =
      pure ((), n, { s with held := 0, changed := true }, s.seated T N F K d g, []) := by
    simp only [fixed, Solo.answer, if_pos c, map_pure]; rfl
  have e : answering T N h F (.inl (.change d)) (bench T N h F P κ I R n s g 0) = _ := if_pos (ready.2 c)
  rw [Joint, e', both, e, serve_map, serve_call]
  erw [below_change]
  refine Coupled.pure ?_
  by_cases fine : Fine P κ I.tuple R s.view
  · exact .inr ⟨rfl, rfl, hl, _, rfl, games_first (s' := mirror N h P κ I R n (fallen T N F g) s)
      (s'' := { s with held := 0, changed := true }) hc hI fine hl rfl rfl rfl rfl d⟩
  · exact .inl ⟨rfl, fine⟩
theorem joint_step (i run m) : Joint T N h F P κ I R t₀ d₀ x K (.inl (.move (.step i run m))) n s g l a u t := by
  rw [Joint, right_pass fun _ e => by cases e]
  rcases id hu with ⟨c, -, -, -, rfl⟩ | ⟨c, fine, g', rfl, hlog, hs⟩
  · rw [left_closed (s := s) hg.empty (by simp [Solo.Open, c]), below_early]
    exact Coupled.pure (same hl hu _ t)
  rw [left_move (s := s) (m := .step i run m) hg.empty c (keysAt P κ I.tuple R s.view), below_late]
  by_cases bad : g.log.Corrupt i
  · have no (g₁ : Config (scheme F T N)) (e : g₁.log = g.log) : (model F T N).answer (.step i run m) g₁ = pure (none, g₁) :=
      if_neg fun y => y.1 (e ▸ bad)
    rw [no g rfl, no g' hlog]
    refine Coupled.pure ?_
    simp only [entries_none, List.nil_append]
    exact same hl hu _ t
  obtain ⟨e, share⟩ := hs i (mt mem_fallen.1 bad)
  rw [answer_step, answer_step, hlog, e, onQuery_map, onQuery_map]
  simp only [Functor.map_map, entries_eq _ e]
  conv => enter [5, 2, 2]; rw [← plant_onQuery P]
  refine coupled_code P _ _ _ t fun o _ ho => .inr ⟨rfl, rfl, hl, a, ?_, .inr ⟨c, fine, Keygen.Whole.Bridge.put i run m g' o, rfl, ?_, fun j hj => ?_⟩⟩
  · simp only [bench, fallen_put]
  · cases o
    exacts [hlog, congrArg (Log.add · _) hlog]
  · rw [fallen_put] at hj
    by_cases d : j = i
    · subst d
      cases o with
      | none => exact hs j hj
      | some y =>
        have := lawWith_leaves (leaves_via (alone_secrets T N F j run m g.log (g.state j) g.shared) _) _ _ ho y rfl
        exact ⟨(Keygen.Whole.Bridge.put_self ..).trans (Keygen.Whole.Bridge.put_self ..).symm,
          by rw [Keygen.Whole.Bridge.put_self, this]; exact share⟩
    · rw [put_other _ _ _ _ _ d, put_other _ _ _ _ _ d]; exact hs j hj
theorem joint_fall (i : Party) : Joint T N h F P κ I R t₀ d₀ x K (.inl (.move (.corrupt i))) n s g l a u t := by
  by_cases c : i = h
  · have e : answering T N h F (.inl (.move (.corrupt i))) (bench T N h F P κ I R n s g a) =
        pure (none, bench T N h F P κ I R n s g a) := if_pos c
    rw [Joint, left_closed (s := s) (m := .corrupt i) hg.empty (not_not.2 c), both, e]
    exact Coupled.pure (same hl hu _ t)
  rw [Joint, left_move (s := s) (m := .corrupt i) hg.empty c (chosenKeys P κ I), right_fall c]
  have moved {y : RQ} (e : y - a i = x i) : ({ bench T N h F P κ I R n s g a with
      fallen := insert i (fallen T N F g)
      s.lift := update (mask (fallen T N F g) s.lift) i (unlisted P (y - a i)) } : Bench) =
        bench T N h F P κ I R n s { g with log := g.log.add (.corrupt i) } a := by
    rw [e, show unlisted P (x i) = s.lift i by rw [hl]; rfl, mask_insert, bench, bench, fallen_add]; rfl
  by_cases ok : (model F T N).corruptible g.log i ∧ ¬ g.log.Corrupt i
  · have yes (g₁ : Config (scheme F T N)) (e : g₁.log.events = g.log.events) : (model F T N).answer (.corrupt i) g₁ =
        pure (some (g₁.state i), { g₁ with log := g₁.log.add (.corrupt i) }) :=
      congrArg pure (if_pos ((falls_iff e i).2 ok))
    rw [yes g rfl]
    rcases hu with ⟨d, rfl, rfl, st, rfl⟩ | ⟨d, fine, g', rfl, hlog, hs⟩
    · rw [below_early, After.early, yes (waiting T N F t₀ d₀ x K g) rfl]
      refine Coupled.pure (.inr ⟨?_, rfl, hl, 0, moved (sub_zero _), .inl ⟨d, rfl, rfl, st, rfl⟩⟩)
      exact congrArg some ((congrFun st i).trans (if_neg (by simp [bench, mirror, d])).symm)
    · obtain ⟨e, share⟩ := hs i (mt mem_fallen.1 ok.2)
      rw [below_late, yes g' (by rw [hlog])]
      simp -implicitDefEqProofs only [entries_fall]
      refine Coupled.pure (.inr ⟨?_, rfl, hl, a, moved (e ▸ share), .inr ⟨d, fine, _, rfl, congrArg (Log.add · _) hlog, fun j hj => ?_⟩⟩)
      · exact congrArg some (e.symm.trans (if_pos d).symm)
      · exact hs j fun m => hj (fallen_add g i ▸ mem_insert_of_mem m)
  · have no (g₁ : Config (scheme F T N)) (e : g₁.log.events = g.log.events) : (model F T N).answer (.corrupt i) g₁ = pure (none, g₁) :=
      congrArg pure (if_neg (mt (falls_iff e i).1 ok))
    rw [no g rfl]
    rcases id hu with ⟨-, -, -, -, rfl⟩ | ⟨-, -, g', rfl, hlog, -⟩
    · rw [below_early, After.early, no (waiting T N F t₀ d₀ x K g) rfl]
      exact Coupled.pure (same hl hu _ t)
    · rw [below_late, no g' (by rw [hlog])]
      exact Coupled.pure (same hl hu _ t)
theorem joint_oracle (z : Query) : Joint T N h F P κ I R t₀ d₀ x K (.inl (.move (.oracle z))) n s g l a u t := by
  rw [Joint, left_move (s := s) (m := .oracle z) hg.empty trivial (chosenKeys P κ I), right_pass (fun _ e => by cases e),
    below_oracle, Functor.map_map]
  exact coupled_code P (call (Sum.inl z)) (fun y => (y, n, s, g, l)) _ t fun y t' _ => same hl hu y t'
theorem joint (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value) (c : Solo.Call T N F ⊕ Names) :
    Joint T N h F P κ I R t₀ d₀ x K c n s g l a u t := by
  rcases c with ((z | ⟨i, run, m⟩ | i | ⟨_, y⟩) | z | r | i | i | d) | σ
  exacts [joint_oracle hg hl hu z, joint_step hg hl hu i run m, joint_fall hg hl hu i, y.elim, joint_stream hg hl hu z,
    joint_reply hg hl hu r, joint_list hg hl hu i, joint_point hg hl hu i, joint_change hg hl hu hc hI d, joint_name hg hl hu σ]
end Graupel.Adaptive.Keygen.Bridge
