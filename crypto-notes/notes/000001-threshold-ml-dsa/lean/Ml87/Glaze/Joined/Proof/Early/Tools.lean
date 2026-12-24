import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Joined.Proof.Twin
import Ml87.Glaze.Joined.Proof.Trials.Logs
import Ml87.Glaze.Joined.Statement.Early
-- A copy of `Glaze.Joined.Proof.Early.Tools` at the constants of ML-DSA-87.
/-! # Hidden draws beside a state, and the logs of two sessions -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open scoped ENNReal

section
variable {Q α β σ₁ σ₂ υ₁ υ₂ : Type} {R : Q → Type} {K : σ₂ → PMF σ₁ → Prop}
/-- The left state is a draw from a distribution that `K` ties to the right state, and the results are equal. -/
def Mix (K : σ₂ → PMF σ₁ → Prop) (l : PMF (α × σ₁)) (r : PMF (α × σ₂)) : Prop :=
  ∀ (F : α × σ₁ → ℝ≥0∞) (F' : α × σ₂ → ℝ≥0∞), (∀ a y μ, (a, y) ∈ r.support → K y μ → mean μ (fun z => F (a, z)) = F' (a, y)) → mean l F = mean r F'
theorem Mix.pure {a : α} {y μ} (h : K y μ) : Mix K (μ.map (a, ·)) (.pure (a, y)) := fun F F' e => by rw [mean_map, mean_pure]; exact e a y μ (by simp) h
/-- A common draw, and a tied pair after it. -/
theorem Mix.draw (d : PMF β) {l : β → PMF (α × σ₁)} {r : β → PMF (α × σ₂)} (h : ∀ b ∈ d.support, Mix K (l b) (r b)) : Mix K (d.bind l) (d.bind r) := fun F F' e => by
  rw [mean_bind, mean_bind]
  exact mean_congr d fun b hb => h b hb F F' fun a y μ m => e a y μ ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩)
theorem Mix.of_eq {l l' : PMF (α × σ₁)} {r r' : PMF (α × σ₂)} (e : l = l') (e' : r = r') (h : Mix K l' r') : Mix K l r := e ▸ e' ▸ h
theorem Mix.bind {K' : υ₂ → PMF υ₁ → Prop} {l : PMF (α × σ₁)} {r : PMF (α × σ₂)} {f : α × σ₁ → PMF (β × υ₁)} {g : α × σ₂ → PMF (β × υ₂)} (h : Mix K l r)
    (k : ∀ a y μ, (a, y) ∈ r.support → K y μ → Mix K' (μ.bind fun z => f (a, z)) (g (a, y))) : Mix K' (l.bind f) (r.bind g) := fun F F' e => by
  rw [mean_bind, mean_bind]
  exact h _ _ fun a y μ m hy => (mean_bind μ (fun z => f (a, z)) F).symm.trans
    (k a y μ m hy F F' fun b y' μ' m' => e b y' μ' ((PMF.mem_support_bind_iff ..).2 ⟨_, m, m'⟩))
theorem Mix.map {K' : υ₂ → PMF υ₁ → Prop} {l : PMF (α × σ₁)} {r : PMF (α × σ₂)} (h : Mix K l r) (c : α → β) (f : α → σ₁ → υ₁) (g : α → σ₂ → υ₂)
    (k : ∀ a y μ, (a, y) ∈ r.support → K y μ → K' (g a y) (μ.map (f a))) : Mix K' (l.map fun x => (c x.1, f x.1 x.2)) (r.map fun x => (c x.1, g x.1 x.2)) := fun F F' e => by
  rw [mean_map, mean_map]
  exact h _ _ fun a y μ m hy => (mean_map μ (f a) fun z => F (c a, z)).symm.trans (e _ _ _ ((PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩) (k a y μ m hy))
/-- One program under two hosts. -/
theorem Mix.run {P : Q → Prop} {h₁ : (x : Q) → σ₁ → PMF (R x × σ₁)} {h₂ : (x : Q) → σ₂ → PMF (R x × σ₂)} (step : ∀ x y μ, P x → K y μ → Mix K (μ.bind (h₁ x)) (h₂ x y))
    {p : Prog Q R α} (hp : Only P p) {y μ} (h : K y μ) : Mix K (μ.bind (lawWith h₁ p)) (lawWith h₂ p y) := by
  induction p generalizing y μ with
  | ret a => exact .pure h
  | draw d k ih => exact .of_eq (PMF.bind_comm μ d fun z b => lawWith h₁ (k b) z) rfl (.draw d fun b hb => ih b (hp b hb) h)
  | ask x k ih => exact .of_eq (PMF.bind_bind μ (h₁ x) fun r => lawWith h₁ (k r.1) r.2).symm rfl ((step x y μ hp.1 h).bind fun a _ _ _ hy => ih a (hp.2 a) hy)

/-! ## Programs whose calls meet a property -/
variable {Q' σ : Type} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop}
theorem only_all (h : ∀ x, P x) (p : Prog Q R α) : Only P p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨h x, ih⟩
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P p) (k : ∀ a, Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_map {p : Prog Q R α} (f : α → β) (h : Only P p) : Only P (f <$> p) := only_bind h fun _ => trivial
theorem only_call {x : Q} (h : P x) : Only P (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem only_sample (d : PMF α) : Only P (sample d : Prog Q R α) := fun _ _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_serve {p : Prog Q R α} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Only P p) (hh : ∀ x s, P x → Only P' (h x s)) (s : σ) : Only P' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact only_bind (hh x s hp.1) fun r => ih r.1 (hp.2 _) r.2
theorem only_mono {P₂ : Q → Prop} {p : Prog Q R α} (h : Only P p) (m : ∀ x, P x → P₂ x) : Only P₂ p := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨m x h.1, fun r => ih r (h.2 r)⟩
end

variable {Γ : Setting} {τ τ' : Testing} {S S' : Session Γ} {C : Finset (Party Γ.ρ)}
open Trials (asked answered allows_list allows_answer)
/-- Two logs that the model reads alike. -/
structure Logs (C : Finset (Party Γ.ρ)) (w : Log (scheme₂ Γ τ S)) (w' : Log (scheme₂ Γ τ' S')) : Prop where
  pub : w.pub = w'.pub
  bad : w.Corrupt = (· ∈ C)
  bad' : w'.Corrupt = (· ∈ C)
  started : w.Started = w'.Started
  noted : w.Noted = w'.Noted
  asked : asked w = asked w'
  answered : answered w = answered w'
variable {w : Log (scheme₂ Γ τ S)} {w' : Log (scheme₂ Γ τ' S')} {Qa Qs : ℕ}
theorem Logs.start (pub) : Logs C (⟨pub, C.toList.map .corrupt⟩ : Log (scheme₂ Γ τ S)) (⟨pub, C.toList.map .corrupt⟩ : Log (scheme₂ Γ τ' S')) :=
  ⟨rfl, by funext l; simp [Log.Corrupt], by funext l; simp [Log.Corrupt], by funext _ _ _; simp [Log.Started], by funext _ _ _; simp [Log.Noted],
    by simp [Trials.asked, List.filterMap_map], by simp [Trials.answered, List.filterMap_map]⟩
/-- Replies that differ in the links alone. -/
def Alike (y y' : Said₂ Γ) : Prop := y = y' ∨ ∃ l l' t, y = .links l t ∧ y' = .links l' t
theorem Logs.add (h : Logs C w w') (i run x) {y y'} (a : Alike y y') : Logs C (w.add (.step i run x y [])) (w'.add (.step i run x y' [])) := by
  refine ⟨h.pub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.bad]; funext j; simp [Log.Corrupt, Log.add]
  · rw [← h.bad']; funext j; simp [Log.Corrupt, Log.add]
  · funext j n t
    have := congrFun (congrFun (congrFun h.started j) n) t
    simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq, exists_or, eq_iff_iff] at this ⊢
    exact or_congr (by simp) this
  · funext j n t
    have := congrFun (congrFun (congrFun h.noted j) n) t
    simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq, or_and_right, exists_or, eq_iff_iff] at this ⊢
    exact or_congr (by simp) this
  · have := h.asked
    simp only [Trials.asked, Log.add, List.filterMap_cons] at this ⊢
    rw [this]
    rcases x with x | x
    · rfl
    cases x <;> rfl
  · have := h.answered
    simp only [Trials.answered, Log.add, List.filterMap_cons] at this ⊢
    rw [this]
    obtain rfl | ⟨l, l', t, rfl, rfl⟩ := a
    · rcases x with x | x
      · rfl
      cases x <;> try rfl
      cases y <;> first | rfl | (rename_i y; cases y <;> rfl)
    · rcases x with x | x
      · rfl
      cases x <;> rfl
theorem Logs.allows (h : Logs C w w') (i run x) : (model₂ Γ τ S Qa Qs).allows w i run x = (model₂ Γ τ' S' Qa Qs).allows w' i run x := by
  rcases x with x | x
  · rfl
  cases x <;> first | rfl | rw [allows_list, allows_list, h.asked] | rw [allows_answer, allows_answer, h.answered]
theorem Logs.goal {g : Config (scheme₂ Γ τ S)} {g' : Config (scheme₂ Γ τ' S')} (h : Logs C g.log g'.log) (f) :
    (model₂ Γ τ S Qa Qs).unapproved 0 f g = (model₂ Γ τ' S' Qa Qs).unapproved 0 f g' := by
  obtain ⟨w, _, _⟩ := g; obtain ⟨w', _, _⟩ := g'
  replace h : Logs C w w' := h
  have party : w.Party = w'.Party := rfl
  have honest : (model₂ Γ τ S Qa Qs).Honest w = (model₂ Γ τ' S' Qa Qs).Honest w' := by
    funext _ _; simp only [Model.Honest, party, h.bad, h.bad', h.noted]; rfl
  have enough : (model₂ Γ τ S Qa Qs).Enough w = (model₂ Γ τ' S' Qa Qs).Enough w' := by funext _ _; simp only [Model.Enough, honest]
  have agreed : (model₂ Γ τ S Qa Qs).Agreed w = (model₂ Γ τ' S' Qa Qs).Agreed w' := by funext _ _ _; simp only [Model.Agreed, enough, party, h.started]
  have reach : (model₂ Γ τ S Qa Qs).Reach w = (model₂ Γ τ' S' Qa Qs).Reach w' := by
    funext s h₀ x
    refine propext ⟨fun l => ?_, fun l => ?_⟩
    · induction l with
      | first => exact .first
      | next _ a ih => exact .next ih (agreed ▸ a)
    · induction l with
      | first => exact .first
      | next _ a ih => exact .next ih (agreed.symm ▸ a)
  have line : (model₂ Γ τ S Qa Qs).Line w = (model₂ Γ τ' S' Qa Qs).Line w' := by
    funext s h₀ x
    refine propext ⟨fun l => ?_, fun l => ?_⟩
    · induction l with
      | first => exact .first
      | next _ a c b ih => exact .next ih (agreed ▸ a) c (h.started ▸ h.noted ▸ b)
    · induction l with
      | first => exact .first
      | next _ a c b ih => exact .next ih (agreed.symm ▸ a) c (h.started.symm ▸ h.noted.symm ▸ b)
  have protects : (model₂ Γ τ S Qa Qs).Protects w = (model₂ Γ τ' S' Qa Qs).Protects w' := by
    funext s x; simp only [Model.Protects, Model.Fit, Log.Born, honest, reach, party, h.started, h.noted, h.pub]; rfl
  have approved : w.Approved = w'.Approved := by funext c r; simp only [Log.Approved, party, h.started]
  have answered : w.Answered = w'.Answered := by funext c r; simp only [Log.Answered, Log.Released, party, h.started, h.noted]
  have echoed : w.Echoed = w'.Echoed := by funext c r; simp only [Log.Echoed, party, h.noted]
  have new : (model₂ Γ τ S Qa Qs).New w = (model₂ Γ τ' S' Qa Qs).New w' := by
    funext did x level f; simp only [Model.New, Model.Trivial, enough, honest, echoed, answered, line]
  simp only [Model.unapproved, Model.forged, Model.valid, protects, new, approved, h.pub]

/-! ## The game, flat -/
variable {σ : Type} (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ))
/-- What answers the calls of the code of party `i`. -/
def below (τ : Testing) (S : Session Γ) (i : Party Γ.ρ) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Ideal S × σ → PMF (Two (Hashes₂ Γ) Ask₂.Ans y × Ideal S × σ)
  | .inl y, z => (E y z.2).map fun r => (r.1, z.1, r.2)
  | .inr (.inl y), z => (S.own (· ∈ C) i y z.1.1).map fun r => (r.1, (r.2, z.1.2), z.2)
  | .inr (.inr y), z => (board τ (· ∈ C) (some i) y z.1.2).map fun r => (r.1, (z.1.1, r.2), z.2)
def Runs (Qa Qs : ℕ) (w : Log (scheme₂ Γ τ S)) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) : Prop :=
  i ∉ C ∧ (model₂ Γ τ S Qa Qs).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
theorem Logs.runs (h : Logs C w w') (i run x) : Runs (C := C) Qa Qs w i run x = Runs (C := C) Qa Qs w' i run x := by
  simp only [Runs, h.allows, h.started]
variable {g : Config (scheme₂ Γ τ S)} {u : σ}
theorem host_oracle (y) : under E (model₂ Γ τ S Qa Qs).answer (.oracle y) (g, u) = (E y u).map fun r => (r.1, g, r.2) := by
  simp only [under, Model.answer, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem host_corrupt (i) : under E (model₂ Γ τ S Qa Qs).answer (.corrupt i) (g, u) = .pure (none, g, u) := by
  simp only [under, Model.answer, model₂, Model.static, false_and, if_false, lawWith_pure, PMF.pure_map]
theorem host_ideal (bad : g.log.Corrupt = (· ∈ C)) (c x) : under E (model₂ Γ τ S Qa Qs).answer (.ideal c x) (g, u) =
    if ∀ i ∈ c, i ∈ C then (ideal₂ τ S (· ∈ C) c x g.shared).map fun r => (some r.1, { g with shared := r.2 }, u) else .pure (none, g, u) := by
  simp only [under, Model.answer, bad]
  split
  · simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [lawWith_pure, PMF.pure_map]
theorem host_step (bad : g.log.Corrupt = (· ∈ C)) (i run x) : under E (model₂ Γ τ S Qa Qs).answer (.step i run x) (g, u) =
    if Runs (C := C) Qa Qs g.log i run x then (lawWith (below (C := C) E τ S i) (step₂ S.late i run x (g.state i)) (g.shared, u)).map fun r =>
      (some (r.1.1, []), ⟨g.log.add (.step i run x r.1.1 []), update g.state i r.1.2, r.2.1⟩, r.2.2) else .pure (none, g, u) := by
  simp only [under, Model.answer, bad]
  by_cases h : Runs (C := C) Qa Qs g.log i run x
  · rw [if_pos h, if_pos (show _ ∧ _ from h)]
    refine ext_mean fun φ => ?_
    simp only [mean_map, mean_lawWith_seq, mean_lawWith_sample, pure, mean_pure, mean_lawWith_serve, mean_lawWith_map, lawWith_via, lawWith, mean_pure]
    refine congrArg₂ mean (congrArg (lawWith · _ _) (funext₂ fun y z => ?_)) (funext fun r => by congr!)
    · rcases y with y | y | y <;> simp only [lawWith_call, under, Scheme.link, below, lawWith_map, lawWith_sample, PMF.map_comp, ideal₂, Option.elim_some] <;> rfl
  · rw [if_neg h, if_neg (show ¬ (_ ∧ _) from h), lawWith_pure, PMF.pure_map]
/-- The advantage as a mean over the flat game. -/
theorem law_game (n : Numbers) (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))) (u : σ) :
    mean (lawWith E ((model₂ Γ τ S n.Qa n.Qs).game C ((model₂ Γ τ S n.Qa n.Qs).unapproved 0) A) u) (fun r => ind r.1) =
      mean (lawWith E dealing u) fun d => mean S.start fun z => mean (lawWith (under E (model₂ Γ τ S n.Qa n.Qs).answer)
        (A (d.1.1, fun i => if i ∈ C then some (d.1.2 i, fun _ => none) else none)) (⟨⟨d.1.1, C.toList.map .corrupt⟩, fun i => (d.1.2 i, fun _ => none), z, {}⟩, d.2)) fun r =>
          mean (lawWith E ((model₂ Γ τ S n.Qa n.Qs).unapproved 0 r.1 r.2.1) r.2.2) fun r => ind r.1 := by
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc, pure_bind, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_serve]
theorem advantage_eq {n : Numbers} {A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))} {A' : Adversary (scheme₂ Γ τ' S') (Forgery (types Γ))}
    (h : ∀ (σ : Type) (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ)) u,
      mean (lawWith E ((model₂ Γ τ S n.Qa n.Qs).game C ((model₂ Γ τ S n.Qa n.Qs).unapproved 0) A) u) (fun r => ind r.1) =
      mean (lawWith E ((model₂ Γ τ' S' n.Qa n.Qs).game C ((model₂ Γ τ' S' n.Qa n.Qs).unapproved 0) A') u) fun r => ind r.1) : advantage₂ n C A = advantage₂ n C A' := by
  suffices ∀ E : Env (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ), E.Pr ((model₂ Γ τ S n.Qa n.Qs).game C ((model₂ Γ τ S n.Qa n.Qs).unapproved 0) A) =
      E.Pr ((model₂ Γ τ' S' n.Qa n.Qs).game C ((model₂ Γ τ' S' n.Qa n.Qs).unapproved 0) A') from this (world₂ Γ).env
  intro E
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  exact congrArg _ (congrArg _ (funext fun u => h _ _ u))

end Glaze.Game.Joined.Delay
