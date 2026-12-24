import Common.Threshold.Statement.History
import Common.Threshold.Proof.Copies
import Common.Threshold.Proof.Adaptive
/-! # Proof that history shows nothing to a static adversary -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {h : S.Tossed}

/-- The two logs show the same set-up, starts, notes and corrupt machines. -/
structure SameLog (wk : Log (S.keeping h)) (w : Log S) : Prop where
  pub : w.pub = wk.pub
  started : w.Started = wk.Started
  noted : w.Noted = wk.Noted
  corrupt : w.Corrupt = wk.Corrupt
section Transfer
variable {wk : Log (S.keeping h)} {w : Log S} (e : SameLog wk w) {bears : Committee τ → Finset τ.Card → Prop}
  {ok : Command τ ⊕ S.In → Prop}
/-- The static model with the bound `bears` and the rule `ok`. -/
abbrev Model.ruled (S : Scheme τ O RO) (bears : Committee τ → Finset τ.Card → Prop) (ok : Command τ ⊕ S.In → Prop) :
    Model S := { tolerates := bears, allows _ _ _ x := ok x }
include e
theorem SameLog.party : w.Party = wk.Party := by funext c P; simp only [Log.Party, e.pub]; rfl
theorem SameLog.honest : (Model.ruled S bears ok).Honest w = (Model.ruled (S.keeping h) bears ok).Honest wk := by
  funext a c; simp only [Model.Honest, e.party, e.corrupt, e.noted]
theorem SameLog.enough : (Model.ruled S bears ok).Enough w = (Model.ruled (S.keeping h) bears ok).Enough wk := by
  funext a P; simp only [Model.Enough, e.honest]
theorem SameLog.agreed : (Model.ruled S bears ok).Agreed w = (Model.ruled (S.keeping h) bears ok).Agreed wk := by
  funext s a c; simp only [Model.Agreed, e.enough, e.party, e.started]
theorem SameLog.released : w.Released = wk.Released := by
  funext y c r; simp only [Log.Released, e.party, e.started, e.noted]
theorem SameLog.answered : w.Answered = wk.Answered := by funext c r; simp only [Log.Answered, e.released]
theorem SameLog.approved : w.Approved = wk.Approved := by funext c r; simp only [Log.Approved, e.party, e.started]
theorem SameLog.echoed : w.Echoed = wk.Echoed := by funext c r; simp only [Log.Echoed, e.party, e.noted]; rfl
theorem SameLog.protects {s : Bool} {a : Holding τ} (p : (Model.ruled (S.keeping h) bears ok).Protects wk s a) :
    (Model.ruled S bears ok).Protects w s a := by
  refine ⟨by simp only [Log.Born, e.party, e.started, e.noted, e.pub]; exact p.1, fun b r => ?_⟩
  have : (Model.ruled (S.keeping h) bears ok).Reach wk s a b := by
    induction r with
    | first => exact .first
    | next _ x ih => exact .next ih (e.agreed ▸ x)
  simpa only [Model.Fit, e.honest] using p.2 b this
theorem SameLog.new {d : τ.Card → Request τ → Prop} {exact : Bool} {l : Fin 5} {f : Forgery τ}
    (n : (Model.ruled (S.keeping h) bears ok).New wk d exact l f) : (Model.ruled S bears ok).New w d exact l f := by
  intro b r t
  refine n b ?_ (by simpa only [Model.Trivial, e.enough, e.honest, e.answered, e.echoed] using t)
  clear t
  induction r with
  | first => exact .first
  | next _ x hc y ih => exact .next ih (e.agreed ▸ x) hc (by simpa only [e.party, e.started, e.noted] using y)
end Transfer

/-- A step that records the answers of the resources is the step itself, once the record is dropped. -/
theorem serve_record {β σ : Type} (H : (x : O ⊕ S.Ask) → σ → Prog O RO (Two RO S.Ans x × σ))
    (K : (x : O ⊕ S.Ask) → List (Σ x, S.Ans x) → Prog (O ⊕ S.Ask) (Two RO S.Ans) (Two RO S.Ans x × List (Σ x, S.Ans x)))
    (hK : ∀ x l, ∃ u : Two RO S.Ans x → List (Σ x, S.Ans x), K x l = (fun a => (a, u a)) <$> call x)
    (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) β) (l : List (Σ x, S.Ans x)) (z : σ) :
    p.serve H z = (fun r => (r.1.1, r.2)) <$> (p.serve K l).serve H z := by
  induction p generalizing l z with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b l z)
  | ask x k ih =>
    obtain ⟨u, hu⟩ := hK x l
    simp only [Prog.serve, hu, Prog.serve_bind, serve_call, Prog.bind_map', Prog.map_bind']
    exact congrArg _ (funext fun r => ih r.1 _ _)

theorem keeping_step {σ : Type} (H : (x : O ⊕ S.Ask) → σ → Prog O RO (Two RO S.Ans x × σ)) (i : τ.Id) (run : ℕ)
    (y : Command τ ⊕ S.In) (c : S.Coins) (s : (S.keeping h).State) (z : σ) : (S.step i run y c s.1).serve H z =
      (fun r => ((r.1.1, r.1.2.1), r.2)) <$> ((S.keeping h).step i run y c s).serve H z := by
  refine (serve_record H _ ?_ _ [] z).trans (Eq.symm ((congrArg _ (serve_map H _ _ z)).trans (Prog.bind_map' _ _ _)))
  rintro (o | a) l <;> exact ⟨_, rfl⟩

/-- How the game with no erasure follows the plain game. -/
structure Erased (gk : Config (S.keeping h)) (g : Config S) : Prop where
  log : SameLog gk.log g.log
  state : ∀ i, g.state i = (gk.state i).1
  shared : g.shared = gk.shared

theorem Erased.next {gk : Config (S.keeping h)} {g : Config S} (e : Erased gk g) (i : τ.Id) (run : ℕ)
    (y : Command τ ⊕ S.In) (o : S.Out × List (Note τ)) (s : (S.keeping h).State) (z : S.Shared) :
    Erased (gk.next i run y o s z) (g.next i run y o s.1 z) := by
  refine ⟨⟨e.log.pub, ?_, ?_, ?_⟩, fun j => ?_, rfl⟩
  · funext j run' t
    exact propext ((g.next_started ..).trans (by rw [e.log.started]; exact (gk.next_started i run y o s z j run' t).symm))
  · funext j run' t
    exact propext ((g.next_noted ..).trans (by rw [e.log.noted]; exact (gk.next_noted i run y o s z j run' t).symm))
  · funext j
    exact propext ((g.next_corrupt ..).trans (by rw [e.log.corrupt]; exact (gk.next_corrupt i run y o s z j).symm))
  · by_cases hj : j = i
    · subst hj; rw [Config.next_self]; exact congrArg Prod.fst (gk.next_self j run y o s z).symm
    · rw [Config.next_ne _ _ _ _ _ _ _ hj]; exact (e.state j).trans (congrArg Prod.fst (gk.next_ne i run y o s z hj).symm)

theorem erased_answer (bears : Committee τ → Finset τ.Card → Prop) (ok : Command τ ⊕ S.In → Prop) (x : Move (S.keeping h))
    (gk : Config (S.keeping h)) (g : Config S) (e : Erased gk g) :
    ∃ P : Prog O RO ((x.Reply × Config (S.keeping h)) × (x.Reply × Config S)),
      (Model.ruled (S.keeping h) bears ok).answer x gk = Prod.fst <$> P ∧
      (forgetMove h x).serve (Model.ruled S bears ok).answer g = Prod.snd <$> P ∧
      Leaves (fun r => (r.1.1 = r.2.1 ∧ Erased r.1.2 r.2.2) ∨ False) P := by
  cases x with
  | oracle o => exact ⟨(fun v => ((v, gk), (v, g))) <$> call o, rfl, rfl, fun _ => .inl ⟨rfl, e⟩⟩
  | corrupt i =>
    refine ⟨.ret ((none, gk), (none, g)), ?_, rfl, .inl ⟨rfl, e⟩⟩
    simp only [Model.answer, false_and, if_false]; rfl
  | ideal c a =>
    by_cases hc : ∀ i ∈ c, gk.log.Corrupt i
    · refine joint_of (S.ideal gk.log.Corrupt c a gk.shared) (fun r => (some r.1, { gk with shared := r.2 }))
        (fun r => (some r.1, { g with shared := r.2 })) (fun r => .inl ⟨rfl, e.log, e.state, rfl⟩) ?_ ?_
      · simp only [Model.answer, if_pos hc]; rfl
      · refine (serve_call _ _ _).trans ?_
        simp only [Model.answer, e.log.corrupt, e.shared, if_pos hc]; rfl
    · refine ⟨.ret ((none, gk), (none, g)), ?_, (serve_call _ _ _).trans ?_, .inl ⟨rfl, e⟩⟩
      · simp only [Model.answer, if_neg hc]; rfl
      · simp only [Model.answer, e.log.corrupt, if_neg hc]; rfl
  | step i run y =>
    by_cases hc : ¬ gk.log.Corrupt i ∧ ok y ∧ (y.isLeft → ∀ t, ¬ gk.log.Started i run t)
    · refine joint_of (runM (S.keeping h) gk.log.Corrupt i run y (gk.state i) gk.shared)
        (fun r => (some r.1.1, gk.next i run y r.1.1 r.1.2 r.2)) (fun r => (some r.1.1, g.next i run y r.1.1 r.1.2.1 r.2))
        (fun r => .inl ⟨rfl, e.next i run y r.1.1 r.1.2 r.2⟩) (answer_step_ok _ i run y gk hc) ?_
      · refine (serve_call _ _ _).trans ((answer_step_ok (Model.ruled S bears ok) i run y g
          (by rw [e.log.corrupt, e.log.started]; exact hc)).trans ?_)
        refine congrArg (Prog.draw S.coins) (funext fun c => ?_)
        have hl : (S.keeping h).link gk.log.Corrupt i = S.link gk.log.Corrupt i := by funext x z; cases x <;> rfl
        show ((S.step i run y c (g.state i)).serve (S.link g.log.Corrupt i) g.shared).bind _ =
          (((S.keeping h).step i run y c (gk.state i)).serve ((S.keeping h).link gk.log.Corrupt i) gk.shared).bind _
        rw [hl, e.state, e.shared, e.log.corrupt]
        exact (congrArg (Prog.bind · _) (keeping_step (h := h) _ i run y c (gk.state i) gk.shared)).trans
          (Prog.bind_map' _ _ _)
    · refine ⟨.ret ((none, gk), (none, g)), answer_step_stop _ _ _ _ _ hc, (serve_call _ _ _).trans
        (answer_step_stop (Model.ruled S bears ok) i run y g (by rw [e.log.corrupt, e.log.started]; exact hc)), .inl ⟨rfl, e⟩⟩

theorem keeping_forged (bears : Committee τ → Finset τ.Card → Prop) (ok : Command τ ⊕ S.In → Prop) (E : Env O RO)
    (C : Finset τ.Id) (A : Adversary (S.keeping h) (Forgery τ)) (l : Fin 5) (Pk : Log (S.keeping h) → Forgery τ → Prop)
    (P : Log S → Forgery τ → Prop) (hP : ∀ wk w a, SameLog wk w → Pk wk a → P w a) :
    (Model.ruled (S.keeping h) bears ok).adv E C ((Model.ruled (S.keeping h) bears ok).forged l Pk) A ≤
      (Model.ruled S bears ok).adv E C ((Model.ruled S bears ok).forged l P) (forget h A) := by
  refine Prog.Le.pr E ?_
  simp only [Model.game, Model.play, forget, Prog.bind_eq, Prog.bind_assoc, serve_via]
  refine (Prog.bind_map' _ S.setup _).symm ▸ Prog.Le.bind fun x => ?_
  have hin : (fun i => (if i ∈ C then some (x.2.1 i) else none).map (·, ([] : List (S.State × S.Coins × List (Σ x, S.Ans x))))) =
      fun i => if i ∈ C then some (x.2.1 i, []) else none := by funext i; split_ifs <;> rfl
  erw [hin]
  refine Prog.Le.serve_sim _ _ Erased (fun _ => False) (fun y gk g e _ => erased_answer bears ok y gk g e)
    (fun _ _ h => h.elim) _ _ (fun a gk g e _ => ?_) (fun _ _ h => h.elim) _ _ _ (.inl ⟨⟨rfl, ?_, ?_, ?_⟩, fun _ => rfl, rfl⟩)
  · simp only [Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left, e.log.pub]
    exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨hv, hp⟩, hn⟩ => ⟨⟨hv, e.log.protects hp⟩, hP _ _ a e.log hn⟩
  · funext i run t; simp [Log.Started]
  · funext i run t; simp [Log.Noted]
  · funext i; simp [Log.Corrupt]

theorem Proof.keepingStatic : KeepingStatic := by
  intro τ O RO S h bears ok E C A l
  exact ⟨keeping_forged bears ok E C A l _ _ fun wk w a e n => e.approved ▸ e.new n,
    keeping_forged bears ok E C A l _ _ fun wk w a e n => e.answered ▸ e.new n,
    keeping_forged bears ok E C A l _ _ fun wk w a e n y => e.released ▸ e.new (n y)⟩

theorem Proof.adaptiveHistory : AdaptiveHistory := by
  intro τ O RO S _ _ h c₀ f E A a b c d Ma Ms static
  have e : (Model.one c₀ (c₀.T - 1) False : Model (S.keeping h)) =
      Model.ruled (S.keeping h) (fun c B => c = c₀ ∧ #B ≤ c₀.T - 1) (Model.noResharing (S := S)) := by
    have : Model.noResharing (S := S.keeping h) = Model.noResharing (S := S) := by
      funext x; rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
    simp only [Model.one, this]
  obtain ⟨-, -, h₁, h₂⟩ := Proof.adaptiveOne τ O RO (S.keeping h) c₀ f E A a b c d
  simp only [e] at h₁ h₂
  exact ⟨h₁.trans (sum_le_sum fun G _ => (Proof.keepingStatic τ O RO S h _ _ E G _ 0).1),
    h₂.trans (sum_le_sum fun G _ => (Proof.keepingStatic τ O RO S h _ _ E G _ 0).2.1)⟩
end Common.Threshold
