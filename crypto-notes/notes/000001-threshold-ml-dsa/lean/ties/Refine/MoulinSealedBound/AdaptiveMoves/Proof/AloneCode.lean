import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Plan
/-! # A step of the code reads and writes one process -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves.Local
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting)
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types holding)
open Refine.Moulin (Tables slice part)
variable {G : Setup} {β γ δ : Type} {T : Site} {X : Tables} {pk : Party G → Bytes} {i : Party G} {seed hedge : Dig}

theorem after_map {r : Result β} {f : β → Option δ} {f₀ : β → Option γ} {g : γ → δ} (h : ∀ x, f x = (f₀ x).map g) : after r f = (after r f₀).map g := by
  unfold after; split_ifs
  exacts [h _, rfl]
theorem reading_map {ρ} {u : Option δ} {u₀ : Option γ} {f : committee.Committee → Option δ} {f₀ : committee.Committee → Option γ} {g : γ → δ} (e : u = u₀.map g) (h : ∀ x, f x = (f₀ x).map g) :
    Moves.reading T pk ρ u f = (Moves.reading T pk ρ u₀ f₀).map g := by
  refine after_map fun x => ?_
  cases x with
  | none => dsimp only; split_ifs; exacts [rfl, e]
  | some c => exact h c
theorem sharing_map {named c key} {f : committee.Shared → Option δ} {f₀ : committee.Shared → Option γ} {g : γ → δ} (h : ∀ x, f x = (f₀ x).map g) :
    Moves.sharing X named c key f = (Moves.sharing X named c key f₀).map g := after_map fun _ => after_map fun _ => h _
theorem ite_map {c : Prop} {_ : Decidable c} {a b : Option δ} {a₀ b₀ : Option γ} {g : γ → δ} (h : a = a₀.map g) (h' : b = b₀.map g) :
    (if c then a else b) = (if c then a₀ else b₀).map g := by split_ifs; exacts [h, h']
/-- The machine u, with the other processes taken from l. -/
def back (l : ℕ → Option (Moves.Seat G)) (p : ℕ) (w : Said G × Moves.Bench G) : Said G × Moves.Bench G := (w.1, { w.2 with procs := update l p (w.2.procs p) })
variable {armed : List (Request (types G Unit))} {shares : List (KeyInfo × committee.Share)} {l l₀ : ℕ → Option (Moves.Seat G)} {p : ℕ}
theorem back_same (h : l₀ p = l p) (y : Said G) (a s) : some (y, (⟨a, s, l⟩ : Moves.Bench G)) = (some (y, ⟨a, s, l₀⟩)).map (back l p) := by
  simp only [Option.map_some, back, h, update_eq_self]
theorem back_put (y : Said G) (a s o) : some (y, (⟨a, s, update l p o⟩ : Moves.Bench G)) = (some (y, ⟨a, s, update l₀ p o⟩)).map (back l p) := by
  simp only [Option.map_some, back, update_self]
theorem opens_back (h : l₀ p = l p) (task period u joins) : Moves.opens T X pk i seed hedge ⟨armed, shares, l⟩ p task period u joins =
    (Moves.opens T X pk i seed hedge ⟨armed, shares, l₀⟩ p task period u joins).map (back l p) := by
  have no := back_same h {} armed shares
  unfold Moves.opens
  dsimp only
  by_cases c : l p ≠ none
  · rw [if_pos c, if_pos (h ▸ c)]; exact no
  rw [if_neg c, if_neg (h ▸ c)]
  refine reading_map no fun c => after_map fun source => ?_
  cases joins with
  | some key =>
    refine ite_map (reading_map no fun old => sharing_map fun shared => after_map fun y => ?_) no
    rcases y with ⟨s, m⟩ | _
    swap; · exact no
    dsimp only
    generalize Option.bind (decodeParts task) _ = o
    rcases o with _ | ⟨_ | _ | _, _⟩ <;> first | rfl | exact ite_map (back_put ..) rfl
  | none =>
    refine ite_map (after_map fun y => ?_) ?_
    · rcases y with ⟨s, m⟩ | _
      exacts [ite_map (back_put ..) rfl, no]
    generalize List.find? _ shares = z
    rcases z with _ | ⟨key, share⟩
    · exact no
    refine ite_map ?_ (after_map fun y => ?_)
    · generalize Finset.min (α := Party G) _ = o
      rcases o with _ | j
      · exact no
      refine reading_map no fun new => after_map fun y => ?_
      rcases y with ⟨s, m⟩ | _
      swap; · exact no
      dsimp only
      generalize Option.bind (decodeParts task) _ = o
      rcases o with _ | ⟨_ | _ | _, _⟩ <;> first | rfl | exact ite_map (back_put ..) rfl
    · rcases y with ⟨s, m⟩ | _
      swap; · exact no
      dsimp only
      generalize Option.bind (decodeParts task) _ = o
      rcases o with _ | ⟨_ | _ | _, _⟩ <;> first | rfl | exact ite_map (back_put ..) rfl
theorem feeds_back (h : l₀ p = l p) (s y) : Moves.feeds T X pk i ⟨armed, shares, l⟩ p s y = (Moves.feeds T X pk i ⟨armed, shares, l₀⟩ p s y).map (back l p) := by
  have no := back_same h {} armed shares
  have stores {r : Result (Option committee.Share)} {f : committee.Share → Said G} {a} {sh : committee.Share → _} {o} :
      after r (Option.map fun x => (f x, (⟨a, sh x, update l p o⟩ : Moves.Bench G))) = (after r (Option.map fun x => (f x, ⟨a, sh x, update l₀ p o⟩))).map (back l p) :=
    after_map fun x => by cases x; exacts [rfl, back_put ..]
  cases s with
  | making s stored rid age =>
    cases y with
    | reply y =>
      refine ite_map (after_map fun _ => back_put ..) (after_map fun ⟨r, s⟩ => ?_)
      rcases r with (m | ⟨x, m⟩) | _
      exacts [back_put .., after_map fun _ => stores, back_put ..]
    | _ => exact no
  | moving s t stored rid age =>
    cases y with
    | reply y =>
      refine ite_map (after_map fun _ => back_put ..) (after_map fun ⟨r, s⟩ => ?_)
      rcases r with (m | ⟨_ | x, m⟩) | _
      exacts [back_put .., back_put .., after_map fun _ => stores, back_put ..]
    | _ => exact no
  | «using» e kept =>
    simp only [Moves.feeds, Option.map_map]
    exact congrArg (Option.map · _) (funext fun z => by simp only [comp, back, update_self])
theorem files_back (h : l₀ p = l p) (k report y s) : Moves.files X ⟨armed, shares, l⟩ p k report y s = (Moves.files X ⟨armed, shares, l₀⟩ p k report y s).map (back l p) := by
  have no := back_same h {} armed shares
  rcases s with _ | _ | ⟨⟨t, rid, age, st⟩, _ | share⟩
  iterate 3 exact no
  unfold Moves.files
  dsimp only
  generalize t.afterCommit = t'
  cases st <;> cases t' <;> try exact no
  refine ite_map (after_map fun own => ite_map no (after_map fun ⟨r, b⟩ => ?_)) no
  rcases r with ⟨s, m⟩ | _ <;> exact back_put ..
theorem step_back (h : l₀ p = l p) (x) (hx : match x with | .inl _ => True | .inr (.open q ..) | .inr (.feed q _) | .inr (.file q ..) => q = p | .inr (.copy ..) => False) :
    Moves.step T X pk i seed hedge ⟨armed, shares, l⟩ x = (Moves.step T X pk i seed hedge ⟨armed, shares, l₀⟩ x).map (back l p) := by
  rcases x with c | ⟨q, task, period, u, joins⟩ | _ | ⟨q, y⟩ | ⟨q, k, report, y⟩
  · cases c <;> exact back_same h ..
  · subst hx; exact opens_back h ..
  · exact hx.elim
  all_goals
    subst hx
    simp only [Moves.step, h]
    cases l q
    · exact back_same h ..
  exacts [feeds_back h .., files_back h ..]
end Refine.MoulinSealedBound.AdaptiveMoves.Local
