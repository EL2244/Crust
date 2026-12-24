import Glaze.Finer.Game.Proof.Parts.Tables
-- A copy of `Glaze.Game.Proof.Parts.Game` for cells of 11 bits and more signers.
/-! # The game on parts is the game on whole answers -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.Prog Classical Function
variable {τ : Types} {O α : Type} {RO : O → Type} {κ : (z : O) → Cut (RO z)} {S : Scheme τ O RO} {ok : Command τ ⊕ S.In → Prop}
  {early : Command τ ⊕ S.In → S.State → Option (S.Out × List (Note τ))} (M : Model S)

section Logs
variable (w : Log (partScheme κ S early))
theorem started_eq : w.Started = (wholeLog κ w).Started := by
  funext i n t
  simp only [Log.Started, wholeLog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
theorem corrupt_eq : w.Corrupt = (wholeLog κ w).Corrupt := by
  funext i
  simp only [Log.Corrupt, wholeLog, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (wholeLog κ w).Noted := by
  funext i n y
  simp only [Log.Noted, wholeLog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, k⟩ => ⟨_, _, m, ⟨_, h, rfl⟩, k⟩, fun ⟨x, o, m, ⟨e, h, c⟩, k⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, _, h, k⟩
theorem party_eq : w.Party = (wholeLog κ w).Party := rfl
theorem honest_eq : (partModel (early := early) κ ok M).Honest w = M.Honest (wholeLog κ w) := by
  funext h c; simp only [Model.Honest, party_eq, corrupt_eq, noted_eq, partModel]
theorem enough_eq : (partModel (early := early) κ ok M).Enough w = M.Enough (wholeLog κ w) := by funext h p; simp only [Model.Enough, honest_eq]
theorem agreed_eq : (partModel (early := early) κ ok M).Agreed w = M.Agreed (wholeLog κ w) := by
  funext s h n; simp only [Model.Agreed, enough_eq, party_eq, started_eq]
theorem reach_eq : (partModel (early := early) κ ok M).Reach w = M.Reach (wholeLog κ w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih (agreed_eq (ok := ok) M w ▸ a)
  · induction l with
    | first => exact .first
    | next _ a ih => exact .next ih ((agreed_eq (ok := ok) M w).symm ▸ a)
theorem line_eq : (partModel (early := early) κ ok M).Line w = M.Line (wholeLog κ w) := by
  funext s h₀ h
  refine propext ⟨fun l => ?_, fun l => ?_⟩
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih (agreed_eq (ok := ok) M w ▸ a) c (started_eq w ▸ noted_eq w ▸ b)
  · induction l with
    | first => exact .first
    | next _ a c b ih => exact .next ih ((agreed_eq (ok := ok) M w).symm ▸ a) c ((started_eq w).symm ▸ (noted_eq w).symm ▸ b)
theorem protects_eq : (partModel (early := early) κ ok M).Protects w = M.Protects (wholeLog κ w) := by
  funext s h; simp only [Model.Protects, Model.Fit, Log.Born, honest_eq, reach_eq, party_eq, started_eq, noted_eq]; rfl
theorem approved_eq : w.Approved = (wholeLog κ w).Approved := by funext c r; simp only [Log.Approved, party_eq, started_eq]
theorem released_eq : w.Released = (wholeLog κ w).Released := by
  funext y c r; simp only [Log.Released, party_eq, started_eq, noted_eq]
theorem answered_eq : w.Answered = (wholeLog κ w).Answered := by funext c r; simp only [Log.Answered, released_eq]
theorem echoed_eq : w.Echoed = (wholeLog κ w).Echoed := by funext c r; simp only [Log.Echoed, party_eq, noted_eq]
theorem trivial_eq : (partModel (early := early) κ ok M).Trivial w = M.Trivial (wholeLog κ w) := by
  funext did x h m; simp only [Model.Trivial, enough_eq, honest_eq, echoed_eq, answered_eq]
theorem new_eq : (partModel (early := early) κ ok M).New w = M.New (wholeLog κ w) := by
  funext did x level f; simp only [Model.New, trivial_eq, line_eq]
end Logs

def wholeState (g : Config (partScheme κ S early)) : Config S := ⟨wholeLog κ g.log, g.state, g.shared⟩
theorem goal_eq (l) (f) (g : Config (partScheme κ S early)) :
    (partModel (early := early) κ ok M).unapproved l f g = (M.unapproved l f (wholeState g)).via (gather κ) := by
  simp only [Model.unapproved, Model.forged, Model.valid, protects_eq, new_eq, approved_eq, via_bind, via_pure]; rfl
theorem link_eq (bad : τ.Id → Prop) (i : τ.Id) (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) (z : S.Shared) :
    (p.via fun | .inl z => onOracles (gather κ z) | .inr y => call (R := Two (Part.Ans κ) S.Ans) (.inr y)).serve
      ((partScheme κ S early).link bad i) z = (p.serve (S.link bad i) z).via (gather κ) := by
  rw [serve_via, via_serve]
  congr 1; funext x s
  rcases x with y | y
  · simp only [onOracles, serve_via, serve_call, Scheme.link, via_map, via_call]
    rw [serve_still (fun x => call x), via_self]
  · simp only [serve_call, Scheme.link]
/-- A step that may answer at once. -/
def prompt (early : Command τ ⊕ S.In → S.State → Option (S.Out × List (Note τ))) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (g : Config S) :
    Prog O RO (Option (S.Out × List (Note τ)) × Config S) :=
  if ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then do
    let c ← sample S.coins
    let r ← (early x (g.state i)).elim ((S.step i run x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared)
      fun y => pure ((y, g.state i), g.shared)
    pure (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩)
  else pure (none, g)
/-- A move, where the parties call for whole answers and the adversary calls for parts. -/
def mixed (ok : Command τ ⊕ S.In → Prop) : (x : Move (partScheme κ S early)) → Config S → Prog (Part κ ⊕ O) (Two (Part.Ans κ) RO) (x.Reply × Config S) :=
  let whole {β : Type} (p : Prog O RO β) : Prog (Part κ ⊕ O) (Two (Part.Ans κ) RO) β := p.via fun z => call (R := Two (Part.Ans κ) RO) (.inr z)
  fun
  | .oracle y, g => (·, g) <$> call (R := Two (Part.Ans κ) RO) (.inl y)
  | .step i run x, g => if ok x then whole (prompt M early i run x g) else pure (none, g)
  | .corrupt i, g => whole (M.answer (.corrupt i) g)
  | .ideal c x, g => whole (M.answer (.ideal c x) g)
theorem answer_parts (x : Move (partScheme κ S early)) (g : Config (partScheme κ S early)) :
    (fun r => (r.1, wholeState r.2)) <$> (partModel (early := early) κ ok M).answer x g = (mixed M ok x (wholeState g)).via (onParts κ) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · rfl
  · by_cases c : ok x
    swap
    · simp only [mixed, Model.answer, partModel, c, false_and, and_false, if_false]; rfl
    simp only [mixed, prompt, via_via, via_call, onParts, Model.answer, corrupt_eq, started_eq, partModel, c, true_and, if_true]
    split
    · next h =>
      refine .trans ?_ (congrArg _ (if_pos h).symm)
      simp only [via_bind, via_sample, via_pure, _root_.map_bind, LawfulApplicative.map_pure]
      refine congrArg _ (funext fun c => ?_)
      show _ = Prog.via _ (Option.elim (early x (g.state i)) _ _) >>= _
      rcases early x (g.state i) with _ | y
      · erw [Option.elim_none, Option.elim_none, link_eq]
        rfl
      · rfl
    · next h => refine .trans ?_ (congrArg _ (if_neg h).symm); rfl
  · simp only [mixed, Model.answer, corrupt_eq, via_pure, LawfulApplicative.map_pure]
    split
    · next h => exact congrArg _ (if_pos h).symm
    · next h => exact congrArg _ (if_neg h).symm
  · simp only [mixed, via_via, via_call, onParts, Model.answer, corrupt_eq]
    split
    · next h => refine .trans ?_ (congrArg _ (if_pos h).symm); simp only [via_map, Functor.map_map]; rfl
    · next h => refine .trans ?_ (congrArg _ (if_neg h).symm); rfl

/-- No later program tells the two apart on a random oracle. -/
def Like (ν : (z : O) → PMF (RO z)) (p q : Prog O RO α) : Prop := ∀ (β : Type) (k : α → Prog O RO β) T,
  (lawWith (ro ν) (p >>= k) T).map Prod.fst = (lawWith (ro ν) (q >>= k) T).map Prod.fst
namespace Like
variable {ν : (z : O) → PMF (RO z)} {β σ Q : Type} {R : Q → Type}
theorem right (p : Prog O RO α) {f g : α → Prog O RO β} (h : ∀ a, Like ν (f a) (g a)) : Like ν (p >>= f) (p >>= g) := fun γ k T => by
  simp only [LawfulMonad.bind_assoc, lawWith_seq _ p, PMF.map_bind]
  exact congrArg _ (funext fun r => h r.1 γ k r.2)
theorem left {p q : Prog O RO α} (h : Like ν p q) (f : α → Prog O RO β) : Like ν (p >>= f) (q >>= f) := fun γ k T => by
  simp only [LawfulMonad.bind_assoc]; exact h γ _ T
theorem trans {p q r : Prog O RO α} (h : Like ν p q) (h' : Like ν q r) : Like ν p r := fun γ k T => (h γ k T).trans (h' γ k T)
theorem skip (a : α) (p : Prog O RO β) : Like ν (pure a) ((fun _ => a) <$> p) := fun γ k T => by
  rw [bind_map_left, pure_bind]
  induction p using Prog.induction_do generalizing T with
  | hp b => rw [pure_bind]
  | hs _ l f ih => simp only [LawfulMonad.bind_assoc, lawWith_sample_seq, PMF.map_bind, ← ih, PMF.bind_const]
  | hc z f ih =>
    simp only [LawfulMonad.bind_assoc, lawWith_call_seq, PMF.map_bind, ← ih]
    refine ext_mean fun φ => ?_
    simp only [mean_map, mean_bind]
    rcases e : T z with _ | v
    · rw [ro_none _ e, mean_map]; exact ro_early ν z _ T e fun _ _ _ => rfl
    · rw [ro_some _ e, mean_pure]
theorem serve {h h' : (x : Q) → σ → Prog O RO (R x × σ)} (e : ∀ x s, Like ν (h x s) (h' x s)) (p : Prog Q R α) (s : σ) :
    Like ν (p.serve h s) (p.serve h' s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => exact fun _ _ _ => rfl
  | hs _ l f ih => simp only [serve_seq, serve_sample, bind_map_left]; exact right _ fun b => ih b s
  | hc x f ih => simp only [serve_seq, serve_call]; exact (right _ fun r => ih r.1 r.2).trans ((e x s).left _)
end Like
theorem prompt_like {ν : (z : O) → PMF (RO z)} (h : Early S early) (i run x) (g : Config S) :
    Like ν (prompt M early i run x g) (M.answer (.step i run x) g) := by
  simp only [prompt, Model.answer]
  split
  swap; · exact fun _ _ _ => rfl
  refine .right _ fun c => .left ?_ _
  rcases e : early x (g.state i) with _ | y
  · exact fun _ _ _ => rfl
  · obtain ⟨p, hp⟩ := h i run x c _ y e
    rw [hp, serve_map, onOracles, serve_via]
    simp only [serve_call, Scheme.link]
    rw [serve_still (fun x => call x), via_self, Functor.map_map]
    exact .skip _ p
theorem sameGame : SameGame := fun τ O RO κ ν S early ok M C l A fair soon => by
  let whole {β : Type} (p : Prog O RO β) : Prog (Part κ ⊕ O) (Two (Part.Ans κ) RO) β := p.via fun z => call (R := Two (Part.Ans κ) RO) (.inr z)
  let mix := whole S.setup >>= fun y => (A (y.1, fun i => if i ∈ C then some (y.2.1 i) else none)).serve (mixed M ok)
    ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩ >>= fun r => whole (M.unapproved l r.1 r.2)
  have a : (partModel κ ok M).game C ((partModel κ ok M).unapproved l) A = mix.via (onParts κ) := by
    simp only [mix, whole, Model.game, Model.play, via_bind, via_via, via_call, onParts, LawfulMonad.bind_assoc, goal_eq, via_serve]
    refine congrArg _ (funext fun y => ?_)
    have e : (⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩ : Config S) =
        wholeState (κ := κ) (early := early) ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩ := by
      simp only [wholeState, wholeLog, List.map_map]; rfl
    rw [e, ← serve_abs wholeState (answer_parts M), _root_.bind_map_left]
  have b : Like ν (mix.via (onWholes κ)) (M.game C (M.unapproved l) (readWhole κ ok A)) := by
    simp only [mix, whole, Model.game, Model.play, via_bind, via_via, via_call, onWholes, LawfulMonad.bind_assoc, via_serve, via_self, readWhole,
      serve_via]
    refine .right _ fun y => .left (.serve (fun x g => ?_) _ _) _
    rcases x with y | ⟨i, run, x⟩ | _ | _
    · exact fun _ _ _ => rfl
    · by_cases c : ok x <;> simp only [mixed, c, if_true, if_false, via_via, via_call, onWholes, via_self, serve_call]
      exacts [prompt_like M soon i run x g, fun _ _ _ => rfl]
    all_goals simp only [mixed, via_via, via_call, onWholes, via_self, serve_call]; exact fun _ _ _ => rfl
  show (Env.law _ _ True).toReal = (Env.law _ _ True).toReal
  rw [a]
  simp only [Env.law, Env.random, PMF.pure_bind]
  have := b _ pure fun _ => none
  rw [bind_pure, bind_pure] at this
  exact congrArg (fun μ : PMF Prop => (μ True).toReal) ((parts_wholes fair mix fun _ => none).trans this)

end Glaze.Game.OnParts
