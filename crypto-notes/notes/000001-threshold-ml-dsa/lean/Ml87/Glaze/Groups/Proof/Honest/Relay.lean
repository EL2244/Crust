import Ml87.Glaze.Groups.Proof.Honest.Tools
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Relay` for keys on small groups.
/-! # The honest run of the joined form: the network in the game is a direct run of all members -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
variable {Γ : Setting} {O α : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (g : (x : O) → RO x) (bad : Party Γ.ρ → Prop)
  (code : Codes 𝒮)

/-- The states of all parties, and the state of the resource. -/
abbrev Whole (𝒮 : Scheme (types Γ) O RO) := (Party Γ.ρ → 𝒮.State) × 𝒮.Shared
/-- The answers to the calls of party `i`. -/
def desk (i : Party Γ.ρ) (y : O ⊕ 𝒮.Ask) (z : 𝒮.Shared) : PMF (Two RO 𝒮.Ans y × 𝒮.Shared) := fixed g (𝒮.link bad i y z)
def turn (x : Command (types Γ) ⊕ 𝒮.In) (i : Party Γ.ρ) (s : 𝒮.State) (z : 𝒮.Shared) :
    PMF (((𝒮.Out × List (Note (types Γ))) × 𝒮.State) × 𝒮.Shared) := 𝒮.coins.bind fun u => lawWith (desk g bad i) (code i x u s) z
def turnAt (S : Finset (Party Γ.ρ)) (x : Command (types Γ) ⊕ 𝒮.In) (i : Party Γ.ρ) : StateT (Whole 𝒮) PMF (Option 𝒮.Out) := fun w =>
  if i ∈ S then (turn g bad code x i (w.1 i) w.2).map fun r => (some r.1.1.1, update w.1 i r.1.2, r.2) else .pure (none, w)
/-- The acts of a coordinator, with no game around them. -/
def direct (S : Finset (Party Γ.ρ)) : (x : Act 𝒮) → Whole 𝒮 → PMF (x.Ans × Whole 𝒮)
  | .oracle y, w => .pure (g y, w)
  | .net y, w => (fixed g (𝒮.ideal bad none y w.2)).map fun r => ((), w.1, r.2)
  | .round x, w => each _ (turnAt g bad code S x) w
variable (M : Model 𝒮)
def game (x : Move 𝒮) (c : Config 𝒮) : PMF (x.Reply × Config 𝒮) := fixed g (M.answer x c)

theorem game_obey {i} (p : Prog (O ⊕ 𝒮.Ask) (Two RO 𝒮.Ans) α) (c : Config 𝒮) (hi : c.log.Corrupt i) :
    lawWith (game g M) (Rounds.obey i p) c = (lawWith (desk g c.log.Corrupt i) p c.shared).map fun r => (some r.1, { c with shared := r.2 }) := by
  induction p generalizing c with
  | ret a => simp only [Rounds.obey, lawWith, PMF.pure_map]; rfl
  | draw l k ih => simp only [Rounds.obey, lawWith, PMF.map_bind, ih _ c hi]
  | ask x k ih =>
    cases x with
    | inl x =>
      simp only [Rounds.obey, lawWith, game, desk, Model.answer, Scheme.link, fixed_map, call, fixed, PMF.pure_map, PMF.pure_bind]
      exact ih _ c hi
    | inr x =>
      simp only [Rounds.obey, lawWith, game, desk, Model.answer, Scheme.link, Option.mem_def, Option.some.injEq, forall_eq', hi, if_true,
        fixed_map, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 { c with shared := r.2 } hi)
theorem game_step {i x} (c : Config 𝒮) (h : ¬ c.log.Corrupt i ∧ M.allows c.log i 0 x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i 0 t)) :
    game g M (.step i 0 x) c = (turn g c.log.Corrupt (𝒮.step · 0) x i (c.state i) c.shared).map fun r =>
      (some r.1.1, ⟨c.log.add (.step i 0 x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩) := by
  simp only [game, Model.answer, if_pos h, turn, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  exact (fixed_bind g (Prog.serve _ (𝒮.step i 0 x u (c.state i)) c.shared) _).trans (by
    rw [fixed_serve]; refine congrArg _ (funext fun a => congrArg PMF.pure ?_); congr; exact Subsingleton.elim _ _)

variable (pub : Public × Pair) (ok : Command (types Γ) ⊕ 𝒮.In → Prop) (S : Finset (Party Γ.ρ))
/-- Each step in the log is a step of an honest member on an input of the coordinator. -/
def Trace (w : Log 𝒮) : Prop := ∀ i run x o n, .step i run x o n ∈ w.events → i ∈ S ∧ ¬ bad i ∧ ok x
structure Tied (u : Captured 𝒮 × Config 𝒮) (w : Whole 𝒮) : Prop where
  state : ∀ i, w.1 i = (u.1 i).getD (u.2.state i)
  shared : w.2 = u.2.shared
  kept : ∀ i, u.1 i = none ↔ ¬ bad i
  corrupt : u.2.log.Corrupt = bad
  pub : u.2.log.pub = pub
  trace : Trace bad ok S u.2.log
variable {bad pub ok S code} {code' : Codes 𝒮} (honest : ∀ i, code' i = if bad i then code i else 𝒮.step i 0)
include honest in
theorem relay_round {x} (hx : ok x) (free : ∀ w, Trace bad ok S w → ∀ i, M.allows w i 0 x) {u w} (h : Tied bad pub ok S u w)
    (new : x.isLeft → ∀ j t, ¬ u.2.log.Started j 0 t) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Tied bad pub ok S r.2 r'.2) (under (game g M) (carry code S) (.round x) u)
      (direct g bad code' S (.round x) w) := by
  have e := lawWith_each_state (game g M) (fun l => if l ∈ S then deliver code x l else pure none) u.1 u.2
  refine Cpl.imp (e ▸ cpl_each₂ _ (turnAt g bad code' S x) (fun k u w => Tied bad pub ok S u w ∧
    (x.isLeft → ∀ j : Party Γ.ρ, k ≤ j → ∀ t, ¬ u.2.log.Started j 0 t)) ?_ ⟨h, fun l j _ => new l j⟩ :) fun r r' e => ⟨e.1, e.2.1⟩
  clear e h new
  rintro i ⟨st, c⟩ w ⟨h, new⟩
  have cor : c.log.Corrupt = bad := h.corrupt
  have sh : w.2 = c.shared := h.shared
  by_cases hi : i ∈ S
  · simp only [turnAt, if_pos hi]
    cases hs : st i with
    | none =>
      have good : ¬ bad i := (h.kept i).1 hs
      have e : w.1 i = c.state i := by simp [h.state, hs]
      simp only [deliver, hs, Option.elim_none, lawWith_map, lawWith_call, PMF.map_comp]
      rw [game_step g M c ⟨cor ▸ good, free _ h.trace i, fun l => new l i le_rfl⟩, PMF.map_comp, cor, e, sh]
      simp only [turn, honest i, if_neg good]
      refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro r _ rfl
      refine ⟨rfl, ⟨fun j => ?_, rfl, h.kept, ?_, h.pub, fun j run y o n m => ?_⟩, fun l j hj t ⟨o, n, m⟩ => ?_⟩
      · by_cases e : j = i
        · subst e; simp [hs]
        · simpa [update_of_ne e] using h.state j
      · rw [← h.corrupt]; funext j; simp [Log.Corrupt, Log.add]
      · rcases List.mem_cons.1 m with m | m
        · cases m; exact ⟨hi, good, hx⟩
        · exact h.trace _ _ _ _ _ m
      · rcases List.mem_cons.1 m with m | m
        · obtain rfl : j = i := by injection m
          omega
        · exact new l j (by omega) t ⟨o, n, m⟩
    | some s =>
      have evil : bad i := not_not.1 fun n => by simpa [hs] using (h.kept i).2 n
      have e : w.1 i = s := by simp [h.state, hs]
      simp only [deliver, hs, Option.elim_some, turn, honest i, if_pos evil]
      rw [lawWith_sample_seq, PMF.map_bind, PMF.map_bind]
      refine Cpl.draw _ fun k _ => ?_
      rw [lawWith_seq, game_obey g M _ c (cor ▸ evil), PMF.bind_map, PMF.map_bind, cor, e, sh]
      refine (Cpl.self _).bind (f' := fun r => PMF.pure _) ?_
      rintro r _ ⟨rfl, -⟩
      simp only [Function.comp, lawWith_pure, PMF.pure_map]
      refine Coupled.pure ⟨rfl, ⟨fun j => ?_, rfl, fun j => ?_, h.corrupt, h.pub, h.trace⟩, fun l j hj => new l j (by omega)⟩
      · by_cases e : j = i
        · subst e; simp
        · simpa [update_of_ne e] using h.state j
      · by_cases e : j = i
        · subst e; simp [evil]
        · simpa [update_of_ne e] using h.kept j
  · simp only [turnAt, if_neg hi]
    change Cpl _ (PMF.map _ (PMF.pure _)) _
    rw [PMF.pure_map]
    exact Coupled.pure ⟨rfl, h, fun l j hj => new l j (by omega)⟩
/-- The acts after the first round. -/
def Later (ok : Command (types Γ) ⊕ 𝒮.In → Prop) : Act 𝒮 → Prop | .round x => ok x ∧ x.isRight | _ => True
include honest in
theorem relay_run (free : ∀ x, ok x → ∀ w, Trace bad ok S w → ∀ i, M.allows w i 0 x) (p : Prog (Act 𝒮) Act.Ans α)
    (hp : Only (Later ok) p) {u w} (h : Tied bad pub ok S u w) : Cpl (fun r r' => r.1 = r'.1 ∧ Tied bad pub ok S r.2 r'.2)
      (lawWith (under (game g M) (carry code S)) p u) (lawWith (direct g bad code' S) p w) := by
  refine cpl_run (fun x u w hx h => ?_) p hp h
  cases x with
  | oracle y =>
    simp only [under, carry, lawWith_map, lawWith_call, game, Model.answer, fixed_map, call, fixed, lawWith, PMF.pure_map, PMF.pure_bind, direct]
    exact Coupled.pure ⟨rfl, h⟩
  | net y =>
    simp only [under, carry, lawWith_map, lawWith_call, game, Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true,
      fixed_map, PMF.map_comp, direct, h.corrupt, h.shared]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro r _ rfl
    exact ⟨trivial, h.state, rfl, h.kept, h.corrupt, h.pub, h.trace⟩
  | round x => exact relay_round g M honest hx.1 (free x hx.1) h fun l => by cases x <;> simp_all [Later]
/-- The coordinator sends at most one command, in its first act. -/
def Led (ok : Command (types Γ) ⊕ 𝒮.In → Prop) (p : Prog (Act 𝒮) Act.Ans α) : Prop :=
  Only (Later ok) p ∨ ∃ x k, p = call (R := Act.Ans) (.round x) >>= k ∧ ok x ∧ ∀ y, Only (Later ok) (k y)
/-- **The game with the network is the direct run.** -/
theorem play_cpl (C : Finset (Party Γ.ρ)) (honest : ∀ i, code' i = if i ∈ C then code i else 𝒮.step i 0) {ok : Public × Pair → Command (types Γ) ⊕ 𝒮.In → Prop}
    (free : ∀ pub x, ok pub x → ∀ w, Trace (· ∈ C) (ok pub) S w → ∀ i, M.allows w i 0 x)
    (K : Public × Pair → Prog (Act 𝒮) Act.Ans α) (led : ∀ pub, Led (ok pub) (K pub)) :
    Cpl (fun r r' => r.1 = r'.2 ∧ r.2.log.pub = r'.1 ∧ r.2.log.Corrupt = (· ∈ C) ∧ Trace (· ∈ C) (ok r'.1) S r.2.log)
      (fixed g (M.play C (carrying S K code)))
      ((fixed g 𝒮.setup).bind fun x => (lawWith (direct g (· ∈ C) code' S) (K x.1) x.2).map fun r => (x.1, r.1)) := by
  replace honest (i) : code' i = @ite _ (i ∈ C) (propDecidable _) (code i) (𝒮.step i 0) := by convert honest i
  rw [Model.play, fixed_bind]
  refine Cpl.draw _ ?_
  rintro ⟨pub, st, sh⟩ -
  have h : Tied (· ∈ C) pub (ok pub) S (fun i => @ite _ (i ∈ C) (@decidableMem _ (fun _ _ => propDecidable _) i C) (some (st i)) none,
      ⟨⟨pub, C.toList.map .corrupt⟩, st, sh⟩) (st, sh) :=
    ⟨fun i => by dsimp only; split_ifs <;> rfl, rfl, fun i => by simp, funext fun i => by simp [Log.Corrupt], rfl,
      fun i run x o n m => by simp at m⟩
  simp only [carrying, fixed_serve]
  change Cpl _ (lawWith (game g M) _ _) _
  rw [lawWith_map, lawWith_serve', PMF.map_comp]
  refine Coupled.map (Cpl.imp (Rel := fun r r' => r.1 = r'.1 ∧ Tied (· ∈ C) pub (ok pub) S r.2 r'.2) ?_
    fun r r' e => ⟨e.1, e.2.pub, e.2.corrupt, e.2.trace⟩)
  rcases led pub with l | ⟨x, k, e, hx, l⟩
  · exact relay_run g M honest (free pub) _ l h
  · rw [e, lawWith_call_seq, lawWith_call_seq]
    refine (relay_round g M honest hx (free pub x hx) h fun _ j t ⟨o, n, m⟩ => by simp at m).bind fun r r' e => ?_
    have := relay_run g M honest (free pub) _ (l r.1) e.2
    rwa [e.1] at this ⊢

end Glaze.Game.Joined.Run
