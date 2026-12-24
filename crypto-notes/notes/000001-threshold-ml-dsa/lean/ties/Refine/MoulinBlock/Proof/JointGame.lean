import Refine.MoulinBlock.Statement.Joint
import Refine.MoulinBlock.Proof.GameOnline
/-! # Two later games that follow one another give one chance in the engine's real game -/
noncomputable section
namespace Refine.MoulinBlock.Joint
open Common Common.Threshold _root_.Moulin Classical Function Refine.Feed
open Refine.MoulinUnaided (Setup)
open _root_.Block (τ Caps scheme capped model protocol)
open _root_.Block.Joined
open _root_.MoulinBlock.Engine (After Face Rest Tossed)

section
variable {O Q α β β' σ σ' : Type} {RO : O → Type} {R : Q → Type} {E : Env O RO}
theorem both_map {Rel : β → β' → Prop} {γ γ' : Type} {Rel' : γ → γ' → Prop} {p : Prog O RO β} {p' : Prog O RO β'} {f : β → γ} {f' : β' → γ'}
    (e : Both E Rel p p') (h : ∀ a a', Rel a a' → Rel' (f a) (f' a')) : Both E Rel' (f <$> p) (f' <$> p') :=
  e.bind fun a a' r => .pure (h a a' r)
theorem both_ite {Rel : β → β' → Prop} {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {p q : Prog O RO β} {p' q' : Prog O RO β'}
    (h : c ↔ c') (a : Both E Rel p p') (b : Both E Rel q q') : Both E Rel (@ite _ c i p q) (@ite _ c' i' p' q') := by
  by_cases k : c
  · rwa [if_pos k, if_pos (h.1 k)]
  · rwa [if_neg k, if_neg (k ∘ h.2)]
/-- Hosts that keep a relation on their states serve each program alike. -/
theorem both_serve {L : σ → σ' → Prop} {h : (x : Q) → σ → Prog O RO (R x × σ)} {h' : (x : Q) → σ' → Prog O RO (R x × σ')}
    (e : ∀ x s s', L s s' → Both E (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2) (h x s) (h' x s')) (p : Prog Q R α) {s s'} (l : L s s') :
    Both E (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2) (p.serve h s) (p.serve h' s') := by
  induction p using Prog.induction_do generalizing s s' with
  | hp a => exact .pure ⟨rfl, l⟩
  | hs β d k ih => exact Both.right (sample d) fun b => ih b l
  | hc x k ih =>
    rw [serve_seq, serve_seq, serve_call, serve_call]
    refine (e x s s' l).bind ?_
    rintro ⟨a, s⟩ ⟨_, s'⟩ ⟨rfl, l⟩
    exact ih a l
end
theorem real_eq {G : Engine.Setup} {F : Face G} {α σ' : Type} (K : After F α) {init answer enter last} (L : K.σ → σ' → Prop)
    (hi : Both (.random K.ν) (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2) K.init init)
    (ha : ∀ x w w', L w w' → Both (.random K.ν) (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2) (K.answer x w) (answer x w'))
    (he : ∀ v e w w', L w w' → Both (.random K.ν) (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2) (K.enter v e w) (enter v e w'))
    (hl : ∀ a w w', L w w' → Both (.random K.ν) Eq (K.last a w) (last a w')) (ρ A) :
    (After.real ⟨σ', K.Z, K.V, K.ν, init, answer, enter, last⟩ ρ).chance A = (K.real ρ).chance A := by
  have a (x w w') (l : L w w') : Both (.random K.ν) (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2) (K.around x w)
      (After.around ⟨σ', K.Z, K.V, K.ν, init, answer, enter, last⟩ x w') := by
    cases x
    exacts [ha _ _ _ l, both_map (.refl _) fun _ _ e => ⟨e, l⟩, he _ _ _ _ l]
  refine Hop.chance_congr ?_
  rw [← Env.law_random, ← Env.law_random]
  refine (Both.law (E := .random K.ν) ?_).symm
  simp only [Game.play, Hop.play, After.real, After.under, (Hop.plays.1 _ _ _).1]
  refine Both.bind (Rel := fun y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ y.2.2.1 = y'.2.2.1 ∧ L y.2.2.2 y'.2.2.2)
    (Both.right _ fun b => hi.bind fun y y' e => (both_serve a _ e.2).bind fun r r' f => .pure ⟨by rw [e.1, f.1], f.1, rfl, f.2⟩) ?_
  rintro ⟨i, t⟩ ⟨_, t'⟩ ⟨rfl, l⟩
  refine (both_serve (L := fun t t' => t.1 = t'.1 ∧ t.2.1 = t'.2.1 ∧ L t.2.2 t'.2.2) ?_ (A i) l).bind
    fun r r' e => both_map (Rel := Eq) (by rw [← e.1]; exact hl r.1 _ _ e.2.2.2) fun _ _ e => by rw [e]
  rintro x ⟨m, w, s⟩ ⟨_, _, s'⟩ ⟨rfl, rfl, l⟩
  exact both_map (both_serve a _ l) fun r r' e => ⟨by rw [e.1], rfl, by rw [e.1], e.2⟩

variable [g : Grade] (σ : Setup) (T : Tossing) (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem model_with : modelWith (onCode σ Q) (model Q) = capped _ Q := by
  simp only [modelWith, model, capped, started_back]; rfl
theorem follows (ok : σ.lenient) : Feed.Follows (.random IdealSigner.Oracle.law) (onCode σ Q) fun i => Played.Link i :=
  Feed.Follows.onBoard (P := protocol Q) (fun _ _ => ⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩) fun _ _ x _ _ s h => by
    obtain ⟨m, κ⟩ := s; obtain ⟨rfl, h⟩ := h; exact Played.near_step σ (fun h => near_fed _ h) h ok x
abbrev Joins (w : Config (scheme Q)) (w' : Config (onCode σ Q).scheme) : Prop := Linked (fun i => Played.Link i) w w'
theorem answer_eq (ok : σ.lenient) (x : Move (scheme Q)) {w w'} (l : Joins σ Q w w') :
    Both (.random IdealSigner.Oracle.law) (fun r r' => r.1 = r'.1 ∧ Joins σ Q r.2 r'.2) ((model Q).answer x w) (answer σ Q x w') := by
  have key (y) := answer_both (M := model Q) (follows σ Q ok) (fun _ _ k => k) y l
  rw [model_with] at key
  cases x with
  | oracle z => have := key (.oracle z); rwa [Code.pass, serve_call] at this
  | step i n x => have := key (.step i n x); rwa [Code.pass, serve_call] at this
  | ideal c x => have := key (.ideal c x); rwa [Code.pass, serve_call] at this
  | corrupt i => rw [Model.answer, if_neg fun k => k.1]; exact .pure ⟨rfl, l⟩
theorem gate_eq (ok : σ.lenient) (live) (x : Move (scheme Q)) {w w'} (l : Joins σ Q w w') :
    Both (.random IdealSigner.Oracle.law) (fun r r' => r.1 = r'.1 ∧ Joins σ Q r.2 r'.2) (gate Q live (model Q).answer x w)
      (gate Q live (answer σ Q) x w') := by
  cases x <;> simp only [gate]
  any_goals exact answer_eq σ Q ok _ l
  all_goals split_ifs <;> first | exact answer_eq σ Q ok _ l | exact .pure ⟨rfl, l⟩
/-- Goals that agree on linked states are met with one chance. -/
theorem chance_eq (ok : σ.lenient) (lay : layoutOf σ T = layout (Z := Z) (C := C) (R := R)) {α : Type} {win : Goal (scheme Q) α}
    {win' : Goal (onCode σ Q).scheme α} (hw : ∀ a w w', Joins σ Q w w' → win a w = win' a w') (n A) :
    chance σ T Q win' n A = Path.played Q Z C R win n A := by
  unfold chance around Path.played
  rw [lay]
  let L (w : (Config (scheme Q) × Lives) × Tossed (Z.setup C R)) (w' : (Config (onCode σ Q).scheme × Lives) × Tossed (Z.setup C R)) :=
    Joins σ Q w.1.1 w'.1.1 ∧ w.1.2 = w'.1.2 ∧ w.2 = w'.2
  have he (v e w w') (l : L w w') : Both (.random IdealSigner.Oracle.law) (fun r r' => r.1 = r'.1 ∧ L r.2 r'.2)
      ((rest Q Z C R).handOver v e w) ((later σ Q win' Z C R).handOver v e w') := by
    obtain ⟨⟨c, a⟩, t⟩ := w; obtain ⟨⟨c', _⟩, _⟩ := w'; obtain ⟨j, rfl, rfl⟩ := l
    simp only [Rest.handOver, if_true]
    refine both_map (Rel := fun r r' => Joins σ Q r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2) ?_ fun _ _ e => ⟨rfl, e.1, e.2, rfl⟩
    rw [← j.shared]
    split_ifs
    · exact both_map (Rel := Eq) (.refl _) fun _ _ e => by subst e; exact ⟨⟨j.log, j.state, rfl⟩, rfl⟩
    · exact .pure ⟨j, rfl⟩
  refine real_eq (Path.judged Q Z C R win) L (.pure ⟨rfl, ?_⟩) ?_ he ?_ _ _
  · exact ⟨⟨congrArg (Log.mk (S := scheme Q) ()) (List.map_map (g := backEvent) (f := .corrupt)).symm,
      fun _ => ⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩, rfl⟩, rfl, rfl⟩
  · rintro (x | ⟨_ | v, ⟨ρ, y⟩ | ⟨a, u, out⟩⟩) w w' l
    · obtain ⟨⟨c, a⟩, t⟩ := w; obtain ⟨⟨c', _⟩, _⟩ := w'; obtain ⟨j, rfl, rfl⟩ := l
      exact both_map (both_map (Rel' := fun r r' => r.1 = r'.1 ∧ Joins σ Q r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2) (gate_eq σ Q ok a x j)
        fun _ _ e => ⟨e.1, e.2, rfl⟩) fun _ _ e => ⟨e.1, e.2.1, e.2.2, rfl⟩
    · exact both_ite (by rw [l.2.2]) (both_map (Rel := Eq) (.refl _) fun _ _ e => by subst e; exact ⟨rfl, l.1, l.2.1, by rw [l.2.2]⟩)
        (.pure ⟨rfl, l⟩)
    · exact .pure ⟨rfl, l⟩
    · exact .pure ⟨rfl, l⟩
    · exact both_ite (and_congr Iff.rfl (by rw [l.2.2])) (Both.right _ fun _ => he _ _ _ _ l) (.pure ⟨rfl, l⟩)
  · intro a w w' l
    show Both _ _ (_ <$> win a w.1.1) (_ <$> win' a w'.1.1)
    rw [hw a _ _ l.1]; exact .refl _
theorem forged_same (ok : σ.lenient) (lay : layoutOf σ T = layout (Z := Z) (C := C) (R := R)) (n) (A : Attacker Q Z C R) :
    forged σ T Q n A = forgery Q n A :=
  chance_eq σ T Q ok lay (win := (model Q).unanswered 4) (fun f w w' e => by
    rw [← model_with]
    simp only [Model.unanswered, Model.forged, Model.valid, e.log, protects_back, new_back, answered_back]) n A
end Refine.MoulinBlock.Joint
