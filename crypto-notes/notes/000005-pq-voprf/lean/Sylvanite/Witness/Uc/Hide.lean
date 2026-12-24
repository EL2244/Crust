import Sylvanite.Witness.Uc.Erase
/-! In the ideal world an environment that does not see the outputs learns only the lengths of the inputs, whatever the
simulator does. -/
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Simulator M W Leak) {free : Q → Prop} {α : Type} {v : Bool} {lim : ℕ∞}

/-- Equal answers, related states and equal states of the model. -/
abbrev Alike {β σ τ : Type} (Φ : σ → σ → Prop) (o o' : (β × σ) × τ) : Prop :=
  o.1.1 = o'.1.1 ∧ Φ o.1.2 o'.1.2 ∧ o.2 = o'.2

theorem sim_same {G G' σ τ : Type} {RG : G → Type} {RG' : G' → Type}
    {h : ∀ q, τ → PMF (RG' q × τ)} {k k' : ∀ q, σ → Comp G' RG' (RG q × σ)} (Φ : σ → σ → Prop)
    (step : ∀ q s s' u, Φ s s' → Lift (Alike Φ) 0 ((k q s).run h u) ((k' q s').run h u))
    (A : Comp G RG α) {s s'} (hs : Φ s s') (u : τ) :
    ((Prod.fst <$> A.sim k s).run h u).map Prod.fst = ((Prod.fst <$> A.sim k' s').run h u).map Prod.fst := by
  simp only [run_map, run_sim, PMF.map_comp]
  exact run_fst_eq (h := compose k h) (h' := compose k' h) (fun x y => Φ x.1 y.1 ∧ x.2 = y.2)
    (by rintro q ⟨s, u⟩ ⟨s', _⟩ ⟨e, rfl⟩; exact Lift.map_iff (step q s s' u e)) A ⟨hs, rfl⟩

/-- It is enough to relate the two wrappers under each fixed oracle. -/
theorem ideal_wrap_eq {ok} (hW : W.M.Pointwise ok) {G σ : Type} {RG : G → Type}
    {k k' : ∀ q, σ → Env M free Leak (RG q × σ)} {s₀ : σ}
    (Φ : (Point → O) → σ × X.σ × Fn → σ × X.σ × Fn → Prop) (h₀ : ∀ F, Φ F (s₀, X.init, {}) (s₀, X.init, {}))
    (step : ∀ (τ : Type) (h : ∀ q : W.M.E ⊕ (Q ⊕ Point), τ → PMF (SumR W.M.RE (SumR R fun _ => O) q × τ))
      (F : Point → O), (∀ p t, h (.inr (.inr p)) t = PMF.pure (F p, t)) → ∀ q s s' u, Φ F s s' →
      Lift (Alike (Φ F)) 0 ((wrapStep S X v lim k q s).run h u) ((wrapStep S X v lim k' q s').run h u))
    (A : M.Adv G RG α) : ideal S X v lim (Prod.fst <$> wrap k A s₀) =
      ideal S X v lim (Prod.fst <$> wrap k' A s₀) := by
  have e : ∀ k : ∀ q, σ → Env M free Leak (RG q × σ), ideal S X v lim (Prod.fst <$> wrap k A s₀) =
      W.M.run (Prod.fst <$> A.sim (wrapStep S X v lim k) (s₀, X.init, {})) := fun k => by
    rw [ideal_eq, sim_map, sim_wrap]; simp only [map_def, bind_assoc', pure_bind']
  rw [e, e]
  refine hW.run_eq fun H _ τ e t => ?_
  rw [at_run, at_run]
  exact sim_same (Φ fun p => H (.inr p))
    (step τ (W.M.at H e t).step _ fun _ _ => rfl) A (h₀ _) t

theorem erase_cases {f f' : Fn} (e : f.erase = f'.erase) : ∃ ss, f' = { f with sessions := ss } ∧
    ss.map (Option.map Session.erase) = f.sessions.map (Option.map Session.erase) := by
  cases f; cases f'
  simp only [Fn.erase, Fn.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, e, rfl, rfl, rfl⟩ := e
  exact ⟨_, rfl, e.symm⟩

theorem closedAt_erase (j : ℕ) (f : Fn) :
    (closedAt lim j f).map (Option.map Session.erase) = closedAt lim j f.erase := by
  have hr : f.erase.rejected = f.rejected := rfl
  simp only [closedAt, get_erase, hr]
  rcases f.sessions[j]?.join with _ | s
  · rfl
  dsimp only [Option.map]
  split_ifs
  · rfl
  · rw [List.map_set]; rfl

theorem begun_erase (f : Fn) (k t) {x x'} (e : SameLengths x x') (req) :
    (begun f k t x req).map Session.erase = (begun f k t x' req).map Session.erase := by
  unfold begun
  rcases f.held[k]?.join with _ | r
  · rfl
  · cases req <;> simp [Session.erase, zeroed_eq e]

section run
variable {τ : Type} {h : ∀ q : W.M.E ⊕ (Q ⊕ Point), τ → PMF (SumR W.M.RE (SumR R fun _ => O) q × τ)}
  {F : Point → O} (hF : ∀ p t, h (.inr (.inr p)) t = PMF.pure (F p, t))

include hF in
theorem value_len (i t) {x x' : Bytes} (e : x.length = x'.length) (s : X.σ × Fn) (u : τ) :
    Lift (fun a b => (a.1.1.1, a.1.1.2.isSome) = (b.1.1.1, b.1.1.2.isSome) ∧ a.1.2 = b.1.2 ∧ a.2 = b.2) 0
      ((functionality (free := free) S X v lim (.value i t x) s).run h u)
      ((functionality (free := free) S X v lim (.value i t x') s).run h u) := by
  have key : ∀ n n', n = n' → (sim X (.inr (.permit i t n)) s :
      W.M.Prog ((List Leak × Bool) × X.σ × Fn)) = sim X (.inr (.permit i t n')) s := by
    rintro _ _ rfl; rfl
  simp only [functionality]
  split_ifs
  · exact Lift.pure ⟨rfl, rfl, rfl⟩
  simp only [run_bind]
  erw [key _ _ e]
  refine Lift.bind_same _ fun o _ => ?_
  split_ifs
  · exact Lift.pure ⟨rfl, rfl, rfl⟩
  · simp only [run_map, run_read hF, PMF.pure_map]
    exact Lift.pure ⟨rfl, rfl, rfl⟩

def Blind {σ} (s s' : σ × X.σ × Fn) : Prop := s.2.1 = s'.2.1 ∧ s.2.2.erase = s'.2.2.erase

theorem erase_with {f g : Fn} {ss ss'} (e : f = g)
    (hs : List.map (Option.map Session.erase) ss = ss'.map (Option.map Session.erase)) :
    Fn.erase { f with sessions := ss } = Fn.erase { g with sessions := ss' } := by
  simp [Fn.erase, e, hs]

theorem closed_erase {f f' : Fn} (e : f.erase = f'.erase) (j) :
    (closedAt lim j f).map (Option.map Session.erase) = (closedAt lim j f').map (Option.map Session.erase) := by
  rw [closedAt_erase, closedAt_erase, e]

include hF in
theorem hide_step (q) (t : X.σ) (f : Fn) (ss) (u : τ)
    (hs : f.sessions.map (Option.map Session.erase) = ss.map (Option.map Session.erase)) :
    Lift (Alike (Blind X)) 0 ((wrapStep (free := free) S X v lim (hide false) q ((), t, f)).run h u)
      ((wrapStep S X v lim (hide true) q ((), t, { f with sessions := ss })).run h u) := by
  have e : f.erase = Fn.erase { f with sessions := ss } := erase_with rfl hs
  rcases q with q | ⟨q, hq⟩ | ⟨i, tag, x₀, x₁⟩ | ⟨k, tag, x₀, x₁⟩ | ⟨j, r⟩
  · simp only [wrapStep, sim_eq, run_map, PMF.map_comp]
    exact Lift.of_map _ _ _ fun c _ => ⟨rfl, ⟨rfl, (by simp only [Function.comp, Fn.erase, hs])⟩, rfl⟩
  · simp only [wrapStep, hide, call, sim_map, sim_ask, idealStep]
    rw [plain_erase S X hq t f, plain_erase S X hq t { f with sessions := ss }, ← e]
    simp only [run_map, PMF.map_comp]
    exact Lift.of_map _ _ _ fun c _ => ⟨rfl, ⟨rfl, erase_with rfl hs⟩, rfl⟩
  · simp only [wrapStep, hide]
    dsimp only [cond]
    by_cases c : x₀.length ≠ x₁.length
    · simp only [if_pos c]; exact Lift.pure ⟨rfl, ⟨rfl, e⟩, rfl⟩
    simp only [if_neg c, call, sim_map, sim_ask, idealStep]
    rw [plain_erase S X (q := .value i tag x₀) trivial t f,
      plain_erase S X (q := .value i tag x₁) trivial t { f with sessions := ss }, ← e]
    simp only [run_map, PMF.map_comp]
    exact Lift.map_iff ((value_len S X hF i tag (not_not.1 c) (t, f.erase) u).mono (fun a b hab =>
      ⟨hab.1, ⟨(congrArg Prod.fst hab.2.1 :), erase_with (congrArg Prod.snd hab.2.1) hs⟩, hab.2.2⟩) le_rfl)
  · simp only [wrapStep, hide]
    dsimp only [cond]
    by_cases c : SameLengths x₀ x₁
    swap
    · simp only [if_pos c]; exact Lift.pure ⟨rfl, ⟨rfl, e⟩, rfl⟩
    simp only [if_neg (not_not.2 c), call, sim_map, sim_ask, idealStep]
    rw [start_erase S X k tag x₀ t f, start_erase S X k tag x₁ t { f with sessions := ss }, ← e,
      zeroed_eq c]
    simp only [run_map, PMF.map_comp]
    exact Lift.of_map _ _ _ fun o _ => ⟨rfl, ⟨rfl, by
      simp only [Function.comp, Fn.erase, List.map_append, hs, List.map_singleton,
        begun_erase f k tag c]
      rfl⟩, rfl⟩
  · simp only [wrapStep, hide, call, sim_map, sim_ask, idealStep, run_map]
    rw [finish_erase S X hF, finish_erase S X hF, ← e]
    simp only [PMF.map_comp]
    exact Lift.of_map _ _ _ fun o _ => ⟨by simp, ⟨rfl,
      by simp only [Function.comp, Fn.erase, closed_erase e j]⟩, rfl⟩
end run

/-- With outputs withheld, the ideal world does not depend on the inputs beyond their lengths. -/
theorem ideal_hide {ok} (hW : W.M.Pointwise ok) (A : M.Adv (Hide free) (Hide.Ans R Leak) α) :
    ideal S X v lim (hidden false A) = ideal S X v lim (hidden true A) :=
  ideal_wrap_eq S X hW (fun _ => Blind X) (fun _ => ⟨rfl, rfl⟩) (by
    rintro τ h F hF q ⟨_, t, f⟩ ⟨_, _, f'⟩ u ⟨rfl, e⟩
    obtain ⟨ss, rfl, hs⟩ := erase_cases (f := f) (f' := f') e
    exact hide_step S X hF q t f ss u hs.symm) A

/-- Two environments with the same result in the ideal world differ in the real one by at most the sum of their advantages. -/
theorem real_adv_le {Z Z' : Env M free Leak Bool} (h : ideal S X v lim Z = ideal S X v lim Z') :
    adv (real S lim Z) (real S lim Z') ≤ ucAdv S X v lim Z + ucAdv S X v lim Z' := by
  unfold ucAdv
  rw [← h]
  refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_)
  · refine (le_add_adv _ (ideal S X v lim Z)).trans ?_
    refine (add_le_add (le_add_adv _ (real S lim Z')) le_rfl).trans (le_of_eq ?_)
    rw [adv_comm (ideal ..)]; ring
  · refine (le_add_adv _ (ideal S X v lim Z)).trans ?_
    refine (add_le_add (le_add_adv _ (real S lim Z)) le_rfl).trans (le_of_eq ?_)
    rw [adv_comm (ideal ..)]; ring

theorem real_hide {ok} (hW : W.M.Pointwise ok) (A : M.Adv (Hide free) (Hide.Ans R Leak) Bool) :
    adv (real S lim (hidden false A)) (real S lim (hidden true A)) ≤
      ucAdv S X v lim (hidden false A) + ucAdv S X v lim (hidden true A) :=
  real_adv_le S X (ideal_hide S X hW A)

end Sylvanite.Final.Uc
