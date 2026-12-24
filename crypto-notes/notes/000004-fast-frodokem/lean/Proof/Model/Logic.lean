/-! # Runs -/

namespace FrodoAsm

/-- `after r P`: the relation `r` from a state has a successor, and `P` holds of every one. -/
def after {S : Type} (r : S → Prop) (P : S → Prop) : Prop := (∃ s', r s') ∧ ∀ s', r s' → P s'

theorem after_eq {S : Type} (s : S) (P : S → Prop) : after (Eq s) P ↔ P s := by
  constructor
  · rintro ⟨_, h⟩; exact h _ rfl
  · intro h; exact ⟨⟨_, rfl⟩, fun s' hs' => hs' ▸ h⟩

/-- A condition after a relation passes to a condition that it implies. -/
theorem after_mono {S : Type} {r : S → Prop} {P Q : S → Prop} (h : ∀ s' : S, P s' → Q s')
    (hr : after r P) : after r Q :=
  ⟨hr.1, fun (s' : S) (hs' : r s') => h s' (hr.2 s' hs')⟩

/-- `surely step P s`: every run from `s` comes to a state of `P`, and none stops before it
does. This is the operator AF of the logic CTL, defined in the manner of `Acc`: at `s`, `P`
holds or there is a successor, and if `P` does not hold, every successor is sure. -/
inductive surely {S : Type} (step : S → S → Prop) (P : S → Prop) : S → Prop
  | intro {s : S} (live : P s ∨ ∃ s', step s s')
      (next : ¬ P s → ∀ s', step s s' → surely step P s') : surely step P s

variable {S : Type} {step : S → S → Prop}

/-- A state of `P` is sure. -/
theorem surely.now {P : S → Prop} {s : S} (h : P s) : surely step P s :=
  ⟨.inl h, fun hn => absurd h hn⟩

/-- A state that has a successor, and only sure ones, is sure. -/
theorem surely.later {P : S → Prop} {s : S} (ex : ∃ s', step s s')
    (all : ∀ s', step s s' → surely step P s') : surely step P s :=
  ⟨.inr ex, fun _ => all⟩

/-- Induction on a sure state, with the two cases `surely.now` and `surely.later`. -/
@[elab_as_elim, induction_eliminator]
theorem surely.induct {P : S → Prop} {motive : (s : S) → surely step P s → Prop}
    (now : ∀ {s : S} (h : P s), motive s (.now h))
    (later : ∀ {s : S} (ex : ∃ s', step s s') (all : ∀ s', step s s' → surely step P s'),
      (∀ s' (hs' : step s s'), motive s' (all s' hs')) → motive s (.later ex all))
    {s : S} (hs : surely step P s) : motive s hs :=
  surely.rec (motive := motive)
    (fun {t} live next ih => (Classical.em (P t)).elim now fun hn =>
      later (live.resolve_left hn) (next hn) (ih hn))
    hs

/-- A sure state is sure by `surely.now` or by `surely.later`. -/
@[elab_as_elim, cases_eliminator]
theorem surely.cases {P : S → Prop} {motive : (s : S) → surely step P s → Prop}
    (now : ∀ {s : S} (h : P s), motive s (.now h))
    (later : ∀ {s : S} (ex : ∃ s', step s s') (all : ∀ s', step s s' → surely step P s'),
      motive s (.later ex all))
    {s : S} (hs : surely step P s) : motive s hs :=
  surely.induct (motive := motive) now (fun ex all _ => later ex all) hs

/-- What is sure from every state of a sure condition is sure. -/
theorem surely_trans {P Q : S → Prop} (h : ∀ s, P s → surely step Q s) {s : S}
    (hs : surely step P s) : surely step Q s := by
  induction hs with
  | now hp => exact h _ hp
  | later ex _ ih => exact .later ex ih

theorem surely_mono {P Q : S → Prop} (h : ∀ s, P s → Q s) {s : S} (hs : surely step P s) :
    surely step Q s :=
  surely_trans (fun s hp => .now (h s hp)) hs

end FrodoAsm
