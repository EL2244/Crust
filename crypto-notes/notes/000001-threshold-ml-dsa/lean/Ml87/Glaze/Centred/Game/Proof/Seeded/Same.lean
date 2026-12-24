import Ml87.Glaze.Centred.Game.Proof.Seeded.Blind
import Ml87.Glaze.Common.Hops.Proof.Basic
-- A copy of `Glaze.Centred.Game.Proof.Seeded.Same` at the constants of ML-DSA-87.
/-! # A scheme with another set-up runs as the scheme itself -/
noncomputable section
namespace Glaze.Game.Seeding
open Common hiding Vec
open Common.Threshold Common.Prog Classical Function
open scoped ENNReal
variable {τ : Types} {O Z σ α u : Type} {RO : O → Type} {V : Z → Type} {S : Scheme τ O RO}
  {setup : Prog Z V (τ.Pub × (τ.Id → S.State × σ) × S.Shared)} (M : Model S) (ν : (z : Z) → PMF (V z))

section Logs
variable (w : Log (reseeded S setup))
theorem started_eq : w.Started = (sameLog w).Started := by
  funext i n t
  simp only [Log.Started, sameLog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = (sameLog w).Corrupt := by
  funext i
  simp only [Log.Corrupt, sameLog, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (sameLog w).Noted := by
  funext i n y
  simp only [Log.Noted, sameLog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = (sameLog w).Party := rfl
theorem honest_eq : (sameModel M).Honest w = M.Honest (sameLog w) := by
  funext h c; simp only [Model.Honest, party_eq, corrupt_eq, noted_eq, sameModel]
theorem enough_eq : (sameModel M).Enough w = M.Enough (sameLog w) := by funext h p; simp only [Model.Enough, honest_eq]
theorem agreed_eq : (sameModel M).Agreed w = M.Agreed (sameLog w) := by
  funext s h n; simp only [Model.Agreed, enough_eq, party_eq, started_eq]
theorem reach_eq : (sameModel M).Reach w = M.Reach (sameLog w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq M w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq M w).symm ▸ a)
theorem line_eq : (sameModel M).Line w = M.Line (sameLog w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq M w ▸ a) c (started_eq w ▸ noted_eq w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq M w).symm ▸ a) c ((started_eq w).symm ▸ (noted_eq w).symm ▸ b)
theorem protects_eq : (sameModel M).Protects w = M.Protects (sameLog w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq, reach_eq, party_eq, started_eq, noted_eq]; rfl
theorem approved_eq : w.Approved = (sameLog w).Approved := by funext c r; simp only [Log.Approved, party_eq, started_eq]
theorem released_eq : w.Released = (sameLog w).Released := by
  funext y c r; simp only [Log.Released, party_eq, started_eq, noted_eq]
theorem answered_eq : w.Answered = (sameLog w).Answered := by funext c r; simp only [Log.Answered, released_eq]
theorem echoed_eq : w.Echoed = (sameLog w).Echoed := by funext c r; simp only [Log.Echoed, party_eq, noted_eq]
theorem trivial_eq : (sameModel M).Trivial w = M.Trivial (sameLog w) := by
  funext did x h m; simp only [Model.Trivial, enough_eq, honest_eq, echoed_eq, answered_eq]
theorem new_eq : (sameModel M).New w = M.New (sameLog w) := by
  funext did x level f; simp only [Model.New, trivial_eq, line_eq]
end Logs

/-- The state of the game without the seeds. -/
def sameState (g : Config (reseeded S setup)) : Config S := ⟨sameLog g.log, fun i => (g.state i).1, g.shared⟩
theorem goal_eq (l) (f) (g : Config (reseeded S setup)) :
    (sameModel M).unapproved l f g = onOracles (M.unapproved l f (sameState g)) := by
  simp only [Model.unapproved, Model.forged, Model.valid, protects_eq, new_eq, approved_eq, onOracles, via_bind, via_pure]; rfl
theorem keeps_left (p : Prog O RO α) (T : Tab V) : (onOracles p).serve (keeps ν) T = (·, T) <$> p := by
  rw [onOracles, serve_via]
  simp only [serve_call, keeps]
  rw [serve_still (fun x => call x), via_self]
theorem link_eq (bad : τ.Id → Prop) (i : τ.Id) (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) (z : S.Shared) :
    (p.via fun | .inl y => call (R := Two (Two RO V) S.Ans) (.inl (.inl y)) | .inr y => call (R := Two (Two RO V) S.Ans) (.inr y)).serve
      ((reseeded S setup).link bad i) z = onOracles (p.serve (S.link bad i) z) := by
  rw [serve_via, onOracles, via_serve]
  congr 1; funext x s
  rcases x with y | y
  · simp only [serve_call, Scheme.link, via_map, via_call]
  · simp only [serve_call, Scheme.link]; rfl
theorem answer_eq (x : Move (reseeded S setup)) (g : Config (reseeded S setup)) (T : Tab V) :
    (fun r => ((r.1.1, r.2), sameState r.1.2)) <$> ((sameModel M).answer x g).serve (keeps ν) T =
      (passing ν x T).serve M.answer (sameState g) := by
  rcases x with (y | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · simp only [Model.answer, passing, serve_map, serve_call, keeps, Functor.map_map]
  · simp only [Model.answer, passing, serve_map, serve_call, keeps, Functor.map_map]
    rcases T z with _ | v
    · simp only [Option.elim_none, serve_map, serve_sample, Functor.map_map]
    · simp only [Option.elim_some, serve_pure, LawfulApplicative.map_pure]
  · simp only [Model.answer, passing, serve_map, serve_call, corrupt_eq, started_eq]
    split
    · next h =>
      refine .trans ?_ (congrArg _ (if_pos h).symm)
      simp only [serve_seq, serve_sample, serve_pure, _root_.map_bind, _root_.bind_map_left, LawfulApplicative.map_pure, sameState]
      refine congrArg _ (funext fun c => ?_)
      erw [link_eq, keeps_left, _root_.bind_map_left]
      refine congrArg _ (funext fun r => ?_)
      have e : (fun j => (update g.state i (r.1.2, (g.state i).2) j).1) = update (fun j => (g.state j).1) i r.1.2 := by
        funext j; by_cases e : j = i
        · subst e; simp
        · simp [update_of_ne e]
      rw [e]; rfl
    · next h => refine .trans ?_ (congrArg _ (if_neg h).symm); rfl
  · simp only [Model.answer, passing, sameModel, false_and, if_false, serve_pure, LawfulApplicative.map_pure]
  · simp only [Model.answer, passing, serve_map, serve_call, corrupt_eq]
    split
    · next h =>
      refine .trans ?_ (congrArg _ (if_pos h).symm)
      simp only [serve_map, keeps_left, Functor.map_map]; rfl
    · next h => refine .trans ?_ (congrArg _ (if_neg h).symm); rfl
theorem run_eq (p : Prog (Move (reseeded S setup)) Move.Reply α) (g : Config (reseeded S setup)) (T : Tab V) :
    (fun r => ((r.1.1, r.2), sameState r.1.2)) <$> (p.serve (sameModel M).answer g).serve (keeps ν) T =
      (p.serve (passing ν) T).serve M.answer (sameState g) := by
  induction p using Prog.induction_do generalizing g T with
  | hp a => rfl
  | hs _ l k ih => simp only [serve_seq, serve_sample, _root_.bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, _root_.map_bind, ih, ← answer_eq, _root_.bind_map_left]

/-- The chance of a win after a set-up, where the adversary sees `view` and the further oracles start from the table `T`. -/
def after (E : Env O RO) (C : Finset τ.Id) (win : Goal S α) (A : Adversary (reseeded S setup) α) (x : τ.Pub × (τ.Id → S.State) × S.Shared)
    (seeds : τ.Id → σ) (T : Tab V) : ℝ≥0∞ := E.law (do
  let r ← ((A (x.1, fun i => if i ∈ C then some (x.2.1 i, seeds i) else none)).serve (passing ν) T).serve M.answer
    ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩
  win r.1.1 r.2) True
theorem keeps_right (H : (x : O) → u → PMF (RO x × u)) (p : Prog Z V α) (T : Tab V) (s : u) (φ : (α × Tab V) × u → ℝ≥0∞) :
    mean (lawWith H ((p.via fun z => call (R := Two RO V) (.inr z)).serve (keeps ν) T) s) φ = mean (lawWith (ro ν) p T) fun r => φ (r, s) := by
  induction p using Prog.induction_do generalizing T with
  | hp a => simp only [via_pure, serve_pure, mean_lawWith_pure]
  | hs _ l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, _root_.bind_map_left, mean_lawWith_sample_seq, ih]
  | hc x k ih =>
    have e : keeps (V := RO) ν (.inr x) T = (T x).elim ((fun v => (v, update T x (some v))) <$> sample (ν x)) fun v => pure (v, T) := by
      simp only [keeps]; cases T x <;> rfl
    simp only [via_bind, via_call, serve_seq, serve_call, mean_lawWith_seq, e, mean_cell, ih, lawWith_call]
/-- The game with the other set-up. -/
theorem game_eq (E : Env O RO) (C : Finset τ.Id) (l) (A : Adversary (reseeded S setup) (Forgery τ)) :
    E.law (aside ν ((sameModel M).game C ((sameModel M).unapproved l) A)) True = mean (lawWith (ro ν) setup fun _ => none) fun r =>
      after M ν E C (M.unapproved l) A (r.1.1, fun i => (r.1.2.1 i).1, r.1.2.2) (fun i => (r.1.2.1 i).2) r.2 := by
  simp only [after, Env.law_true]
  rw [mean_comm]
  refine congrArg _ (funext fun s => ?_)
  simp only [aside, Model.game, Model.play, LawfulMonad.bind_assoc, serve_seq, _root_.map_bind, goal_eq, keeps_left, Functor.map_map]
  rw [mean_lawWith_seq, keeps_right]
  refine congrArg _ (funext fun r => ?_)
  have e : (⟨⟨r.1.1, C.toList.map .corrupt⟩, fun i => (r.1.2.1 i).1, r.1.2.2⟩ : Config S) =
      sameState (setup := setup) ⟨⟨r.1.1, C.toList.map .corrupt⟩, r.1.2.1, r.1.2.2⟩ := by
    simp only [sameState, sameLog, List.map_map]; rfl
  simp only [e, ← run_eq, _root_.bind_map_left, id_map']
theorem blind_after {ε : ℝ≥0∞} {q : ℕ} (E : Env O RO) (C : Finset τ.Id) (win : Goal S α) {A : Adversary (reseeded S setup) α}
    (h : ∀ x, Law.Calls Move.isOracle (A x) q) (x seeds) : Blind ε q (after M ν E C win A x seeds) := by
  have := Blind.draw (ε := ε) E.start fun s _ => blind_passing (ν := ν) (under E.answer M.answer)
    (h (x.1, fun i => if i ∈ C then some (x.2.1 i, seeds i) else none))
    (φ := fun a t => mean (lawWith E.answer (win a t.1) t.2) fun r => ind r.1) (fun _ _ => mean_ind_le_one ..)
    (⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩, s)
  convert this using 2 with T
  simp only [after, Env.law_true, mean_lawWith_seq, mean_lawWith_serve E.answer]
/-- The reduction makes the moves of the adversary, short of its calls of the further oracles. -/
theorem calls_passing {o : Move S → Bool} {o' : Move (reseeded S setup) → Bool} (h₁ : ∀ y, o (.oracle y) → o' (.oracle (.inl y)))
    (h₂ : ∀ i run x, o (.step i run x) → o' (.step i run x)) (h₃ : ∀ c x, o (.ideal c x) → o' (.ideal c x))
    {p : Prog (Move (reseeded S setup)) Move.Reply α} {m : ℕ} (hp : Law.Calls o' p m) (T : Tab V) : Law.Calls o (p.serve (passing ν) T) m := by
  have le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  induction p generalizing m T with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb) T
  | ask x k ih =>
    have next (r T) {m'} (l : m - (o' x).toNat ≤ m') := Law.calls_mono (ih r (hp.2 r) T) l
    rcases x with (y | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · exact ⟨(le (h₁ y)).trans hp.1, fun r => next r T (Nat.sub_le_sub_left (le (h₁ y)) _)⟩
    · simp only [Prog.serve, passing]
      rcases T z with _ | v
      · exact fun v _ => next v _ (Nat.sub_le ..)
      · exact next v _ (Nat.sub_le ..)
    · exact ⟨(le (h₂ i run x)).trans hp.1, fun r => next r T (Nat.sub_le_sub_left (le (h₂ i run x)) _)⟩
    · exact next none T (Nat.sub_le ..)
    · exact ⟨(le (h₃ c x)).trans hp.1, fun r => next r T (Nat.sub_le_sub_left (le (h₃ c x)) _)⟩

end Glaze.Game.Seeding
