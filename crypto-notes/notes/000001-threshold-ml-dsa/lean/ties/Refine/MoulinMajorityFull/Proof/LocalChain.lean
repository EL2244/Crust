import Refine.MoulinMajorityFull.Proof.LocalRulesChain
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {α : Type}

theorem upto_replay_gen (X : Tables) (m : Option Bytes) (k : Got → Prog Query Query.Ans α) (r : Got) (σ : List Answer) :
    ∀ (p : Prog Query Query.Ans α) (past made : List Answer) (left : Option (Option Bytes)) (l₀ : Line),
      upto X p ⟨past, none, made, none, left, false⟩ = (.waits m k, l₀) →
      upto X p ⟨past ++ .got r :: σ, none, made, none, left, false⟩ =
        upto X (k r) { l₀ with past := σ, host := none, out := none, stopped := false } := by
  intro p
  induction p with
  | ret a => intro past made left l₀ hup; simp [upto] at hup
  | draw p k' ih => intro past made left l₀ hup; exact ih _ past made left l₀ hup
  | ask q k' ih =>
    intro past made left l₀ hup
    cases q with
    | fn g => exact ih _ past made left l₀ hup
    | ora z => exact ih _ past made left l₀ hup
    | leave m' =>
      simp only [upto, Line.leave, Bool.false_eq_true, if_false] at hup
      simp only [upto, Line.leave, Bool.false_eq_true, if_false]
      exact ih () past made (some m') l₀ hup
    | spent => simp [upto] at hup
    | trade m' =>
      simp only [upto, Line.trade, Bool.false_eq_true, if_false] at hup
      simp only [upto, Line.trade, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp only [Prod.mk.injEq, Upto.waits.injEq] at hup
        obtain ⟨⟨rfl, hk⟩, rfl⟩ := hup
        cases hk
        rfl
      · cases a with
        | got r' => exact ih r' rest made none l₀ hup
        | _ => simp at hup
    | fresh pu =>
      simp only [upto, Line.fresh, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [upto, Line.fresh, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | fresh y => exact ih _ rest made left l₀ hup
        | _ => simp at hup
    | lacks a' =>
      simp only [upto, Line.lacks, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [upto, Line.lacks, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | lacks b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | create a' x =>
      simp only [upto, Line.create, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [upto, Line.create, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | create b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | filled e =>
      simp only [upto, Line.filled, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [upto, Line.filled, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | sound b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | dec ct =>
      simp only [upto, Line.dec, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [upto, Line.dec, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | dec c => exact ih c rest made left l₀ hup
        | _ => simp at hup

theorem upto_host_replay (X : Tables) : ∀ (p : Prog Query Query.Ans α) (h : Host) (made₀ : List Answer)
    (left : Option (Option Bytes)) (m : Option Bytes) (k : Got → Prog Query Query.Ans α) (l : Line),
    upto X p ⟨[], some h, made₀, none, left, false⟩ = (.waits m k, l) →
    ∃ new, l.made = made₀ ++ new ∧ ∀ made₁, ∃ l', upto X p ⟨new, none, made₁, none, left, false⟩ = (.waits m k, l') ∧
      l'.left = l.left := by
  intro p
  induction p with
  | ret a => intro h made₀ left m k l hup; simp [upto] at hup
  | draw p k' ih => intro h made₀ left m k l hup; exact ih _ h made₀ left m k l hup
  | ask q k' ih =>
    intro h made₀ left m k l hup
    cases q with
    | fn g => exact ih _ h made₀ left m k l hup
    | ora z => exact ih _ h made₀ left m k l hup
    | spent => simp [upto] at hup
    | leave m' =>
      simp only [upto, Line.leave, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih () h made₀ (some m') m k l hup
      exact ⟨new, hn, fun made₁ => by
        obtain ⟨l', h1, h2⟩ := hr made₁
        exact ⟨l', by simpa only [upto, Line.leave, Bool.false_eq_true, if_false] using h1, h2⟩⟩
    | trade m' =>
      simp only [upto, Line.trade, Bool.false_eq_true, if_false, Prod.mk.injEq, Upto.waits.injEq] at hup
      obtain ⟨⟨rfl, hk⟩, rfl⟩ := hup
      cases hk
      exact ⟨[], by simp, fun made₁ => ⟨_, rfl, rfl⟩⟩
    | fresh pu =>
      simp only [upto, Line.fresh, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      obtain ⟨l', h1, h2⟩ := hr made₁
      exact ⟨l', by simpa only [upto, Line.fresh, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using h1, h2⟩
    | lacks a' =>
      simp only [upto, Line.lacks, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      obtain ⟨l', h1, h2⟩ := hr made₁
      exact ⟨l', by simpa only [upto, Line.lacks, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using h1, h2⟩
    | create a' x =>
      simp only [upto, Line.create, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      obtain ⟨l', h1, h2⟩ := hr made₁
      exact ⟨l', by simpa only [upto, Line.create, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using h1, h2⟩
    | filled e =>
      simp only [upto, Line.filled, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      obtain ⟨l', h1, h2⟩ := hr made₁
      exact ⟨l', by simpa only [upto, Line.filled, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using h1, h2⟩
    | dec ct =>
      simp only [upto, Line.dec, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      obtain ⟨l', h1, h2⟩ := hr made₁
      exact ⟨l', by simpa only [upto, Line.dec, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using h1, h2⟩

theorem chain_waits (X : Tables) (p : Prog Query Query.Ans α) (τ : List Answer) (m : Option Bytes)
    (k : Got → Prog Query Query.Ans α) (l₀ : Line) (hp : upto X p (Line.start τ none) = (.waits m k, l₀)) (r : Got) (h : Host)
    (m' : Option Bytes) (k' : Got → Prog Query Query.Ans α) (l : Line) (hr : resume X k r h l₀.left = (.waits m' k', l)) :
    ∃ l', upto X p (Line.start (τ ++ .got r :: l.made) none) = (.waits m' k', l') ∧ l'.left = l.left := by
  have hm := upto_made X p (Line.start τ none) rfl
  rw [hp] at hm
  obtain ⟨new, hn, hrep⟩ := upto_host_replay X (k r) h [] l₀.left m' k' l hr
  obtain ⟨l', h1, h2⟩ := hrep []
  refine ⟨l', ?_, h2⟩
  rw [show Line.start (τ ++ .got r :: l.made) none = ⟨τ ++ .got r :: l.made, none, [], none, none, false⟩ from rfl,
    upto_replay_gen X m k r l.made p τ [] none l₀ hp]
  obtain ⟨past, host, made, out, left, stopped⟩ := l₀
  simp only at hm
  rw [show made = [] from hm.1, show host = none from hm.2, hn]
  simpa using h1
theorem pointsAsked_replay_gen (X : Tables) (m : Option Bytes) (k : Got → Prog Query Query.Ans α) (r : Got) (σ : List Answer)
    (h : Option Host) : ∀ (p : Prog Query Query.Ans α) (past made : List Answer) (left : Option (Option Bytes)) (l₀ : Line),
      upto X p ⟨past, none, made, none, left, false⟩ = (.waits m k, l₀) →
      pointsAsked X p ⟨past ++ .got r :: σ, h, made, none, left, false⟩ =
        pointsAsked X p ⟨past, none, made, none, left, false⟩ ++ pointsAsked X (k r) { l₀ with past := σ, host := h, out := none, stopped := false } := by
  intro p
  induction p with
  | ret a => intro past made left l₀ hup; simp [upto] at hup
  | draw p k' ih => intro past made left l₀ hup; exact ih _ past made left l₀ hup
  | ask q k' ih =>
    intro past made left l₀ hup
    cases q with
    | fn g => simp only [pointsAsked, List.cons_append]; rw [ih _ past made left l₀ hup]
    | ora z => simp only [pointsAsked, List.cons_append]; rw [ih _ past made left l₀ hup]
    | leave m' =>
      simp only [upto, Line.leave, Bool.false_eq_true, if_false] at hup
      simp only [pointsAsked, Line.leave, Bool.false_eq_true, if_false]
      exact ih () past made (some m') l₀ hup
    | spent => simp [upto] at hup
    | trade m' =>
      simp only [upto, Line.trade, Bool.false_eq_true, if_false] at hup
      simp only [pointsAsked, Line.trade, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp only [Prod.mk.injEq, Upto.waits.injEq] at hup
        obtain ⟨⟨rfl, hk⟩, rfl⟩ := hup
        cases hk
        rfl
      · cases a with
        | got r' => exact ih r' rest made none l₀ hup
        | _ => simp at hup
    | fresh pu =>
      simp only [upto, Line.fresh, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [pointsAsked, Line.fresh, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | fresh y => exact ih _ rest made left l₀ hup
        | _ => simp at hup
    | lacks a' =>
      simp only [upto, Line.lacks, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [pointsAsked, Line.lacks, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | lacks b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | create a' x =>
      simp only [upto, Line.create, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [pointsAsked, Line.create, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | create b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | filled e =>
      simp only [upto, Line.filled, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [pointsAsked, Line.filled, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | sound b => exact ih b rest made left l₀ hup
        | _ => simp at hup
    | dec ct =>
      simp only [upto, Line.dec, Line.onHost, Bool.false_eq_true, if_false] at hup
      simp only [pointsAsked, Line.dec, Line.onHost, Bool.false_eq_true, if_false]
      rcases past with _ | ⟨a, rest⟩
      · simp at hup
      · cases a with
        | dec c => exact ih c rest made left l₀ hup
        | _ => simp at hup
theorem pointsAsked_host_replay (X : Tables) : ∀ (p : Prog Query Query.Ans α) (h : Host) (made₀ : List Answer)
    (left : Option (Option Bytes)) (m : Option Bytes) (k : Got → Prog Query Query.Ans α) (l : Line),
    upto X p ⟨[], some h, made₀, none, left, false⟩ = (.waits m k, l) →
    ∃ new, l.made = made₀ ++ new ∧ ∀ made₁, pointsAsked X p ⟨new, none, made₁, none, left, false⟩ =
      pointsAsked X p ⟨[], some h, made₀, none, left, false⟩ := by
  intro p
  induction p with
  | ret a => intro h made₀ left m k l hup; simp [upto] at hup
  | draw p k' ih => intro h made₀ left m k l hup; exact ih _ h made₀ left m k l hup
  | ask q k' ih =>
    intro h made₀ left m k l hup
    cases q with
    | fn g =>
      obtain ⟨new, hn, hr⟩ := ih _ h made₀ left m k l hup
      exact ⟨new, hn, fun made₁ => by simp only [pointsAsked]; rw [hr made₁]⟩
    | ora z =>
      obtain ⟨new, hn, hr⟩ := ih _ h made₀ left m k l hup
      exact ⟨new, hn, fun made₁ => by simp only [pointsAsked]; rw [hr made₁]⟩
    | spent => simp [upto] at hup
    | leave m' =>
      simp only [upto, Line.leave, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih () h made₀ (some m') m k l hup
      exact ⟨new, hn, fun made₁ => by simpa only [pointsAsked, Line.leave, Bool.false_eq_true, if_false] using hr made₁⟩
    | trade m' =>
      simp only [upto, Line.trade, Bool.false_eq_true, if_false, Prod.mk.injEq, Upto.waits.injEq] at hup
      obtain ⟨⟨rfl, hk⟩, rfl⟩ := hup
      cases hk
      exact ⟨[], by simp, fun made₁ => rfl⟩
    | fresh pu =>
      simp only [upto, Line.fresh, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      simpa only [pointsAsked, Line.fresh, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using hr made₁
    | lacks a' =>
      simp only [upto, Line.lacks, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      simpa only [pointsAsked, Line.lacks, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using hr made₁
    | create a' x =>
      simp only [upto, Line.create, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      simpa only [pointsAsked, Line.create, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using hr made₁
    | filled e =>
      simp only [upto, Line.filled, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      simpa only [pointsAsked, Line.filled, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using hr made₁
    | dec ct =>
      simp only [upto, Line.dec, Line.onHost, Bool.false_eq_true, if_false] at hup
      obtain ⟨new, hn, hr⟩ := ih _ _ _ left m k l hup
      refine ⟨_ :: new, by simpa using hn, fun made₁ => ?_⟩
      simpa only [pointsAsked, Line.dec, Line.onHost, Bool.false_eq_true, if_false, if_true, ↓reduceIte] using hr made₁

theorem chain_points (X : Tables) (p : Prog Query Query.Ans α) (τ : List Answer) (m : Option Bytes)
    (k : Got → Prog Query Query.Ans α) (l₀ : Line) (hp : upto X p (Line.start τ none) = (.waits m k, l₀)) (r : Got) (h : Host) :
    pointsAsked X p (Line.start (τ ++ [.got r]) (some h)) =
      pointsAsked X p (Line.start τ none) ++ pointsAsked X (k r) { Line.start [] (some h) with left := l₀.left } := by
  have hm := upto_made X p (Line.start τ none) rfl
  rw [hp] at hm
  rw [show Line.start (τ ++ [.got r]) (some h) = ⟨τ ++ .got r :: [], some h, [], none, none, false⟩ from rfl,
    pointsAsked_replay_gen X m k r [] (some h) p τ [] none l₀ hp]
  obtain ⟨past, host, made, out, left, stopped⟩ := l₀
  simp only at hm
  rw [show made = [] from hm.1]
  rfl

theorem chain_points_next (X : Tables) (p : Prog Query Query.Ans α) (τ : List Answer) (m : Option Bytes)
    (k : Got → Prog Query Query.Ans α) (l₀ : Line) (hp : upto X p (Line.start τ none) = (.waits m k, l₀)) (r : Got) (h : Host)
    (m' : Option Bytes) (k' : Got → Prog Query Query.Ans α) (l : Line) (hr : resume X k r h l₀.left = (.waits m' k', l)) :
    pointsAsked X p (Line.start (τ ++ .got r :: l.made) none) =
      pointsAsked X p (Line.start τ none) ++ pointsAsked X (k r) { Line.start [] (some h) with left := l₀.left } := by
  have hm := upto_made X p (Line.start τ none) rfl
  rw [hp] at hm
  obtain ⟨new, hn, hrep⟩ := pointsAsked_host_replay X (k r) h [] l₀.left m' k' l hr
  rw [show Line.start (τ ++ .got r :: l.made) none = ⟨τ ++ .got r :: l.made, none, [], none, none, false⟩ from rfl,
    pointsAsked_replay_gen X m k r l.made none p τ [] none l₀ hp]
  obtain ⟨past, host, made, out, left, stopped⟩ := l₀
  simp only at hm
  rw [show made = [] from hm.1, hn]
  simp only [List.nil_append]
  exact congrArg (_ ++ ·) (hrep [])
end Refine.MoulinMajorityFull
