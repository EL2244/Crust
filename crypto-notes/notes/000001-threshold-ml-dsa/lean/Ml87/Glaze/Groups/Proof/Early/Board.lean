import Ml87.Glaze.Groups.Proof.Early.Steps
-- A copy of `Ml87.Glaze.Joined.Proof.Early.Board` for keys on small groups.
/-! # The board with shares kept back -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Common.Channels (Twin)
variable {Γ : Setting} {τ : Testing} (C : Finset (Party Γ.ρ))

/-- The sheet with the shares `c` in its leaves. -/
def reshare (c : ℕ → Quartet) (y : Sheet) : Sheet := { y with leaf := fun n => (y.leaf n).map fun x => { x with E := (c (n / 4)).1, μ := (c (n / 4)).2 } }
abbrev Shares (Γ : Setting) := Sid × Party Γ.ρ → ℕ → Quartet
def filled (co : Shares Γ) (r : Node Γ) (v : Option (Party Γ.ρ) × Sheet) : Option (Party Γ.ρ) × Sheet := (v.1, if ∃ i ∈ v.1, i ∉ C then reshare (co (r.1, r.2.1)) v.2 else v.2)
/-- The board with the shares `co` in the sheets of honest parties. -/
def raise (co : Shares Γ) (b : Board Γ) : Board Γ := { b with bound := fun r => (b.bound r).map (·.map (filled C co r)) }
/-- An honest party bound nodes in its own place of a pool that it holds. -/
def Owned (has : Sid × Party Γ.ρ → Prop) (b : Board Γ) : Prop := ∀ r i y, b.bound r = some (some (some i, y)) → i ∉ C → r.2.1 = i ∧ has (r.1, i)
variable {C} {co : Shares Γ} {has : Sid × Party Γ.ρ → Prop} {b : Board Γ} {c : Option (Party Γ.ρ)}
theorem raise_update (h : Owned C has b) {y} (no : ¬ has y) (v) : raise C (update co y v) b = raise C co b := by
  refine congrArg (fun z => { b with bound := z }) (funext fun r => ?_)
  rcases e : b.bound r with _ | _ | ⟨j, s⟩ <;> try rfl
  simp only [Option.map_some, filled]
  split
  · next q =>
    obtain ⟨i, rfl, hi⟩ := q
    obtain ⟨e₁, e₂⟩ := h r i s e hi
    rw [update_of_ne (by rintro rfl; exact no (e₁ ▸ e₂))]
  · rfl
theorem bound_iff {r : Node Γ} {y} : (raise C co b).bound r = some (some (c, y)) ↔ ∃ y', b.bound r = some (some (c, y')) ∧ y = (filled C co r (c, y')).2 := by
  simp only [raise]
  rcases b.bound r with _ | _ | ⟨j, s⟩ <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, false_and, exists_false, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun e => by cases e; exact ⟨s, ⟨rfl, rfl⟩, rfl⟩, by rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩; rfl⟩
theorem raise_or {q : Node Γ → Prop} {d : ∀ r, Decidable (q r)} {v v' : Node Γ → Option (Option (Option (Party Γ.ρ) × Sheet))} {k} (e : ∀ r, q r → v r = (v' r).map (·.map (filled C co r))) :
    Board.mk (fun r => @ite _ (q r) (d r) (((raise C co b).bound r).or (v r)) ((raise C co b).bound r)) k b.proved b.tied =
      raise C co ⟨fun r => @ite _ (q r) (d r) ((b.bound r).or (v' r)) (b.bound r), k, b.proved, b.tied⟩ := by
  refine congrArg (Board.mk · k b.proved b.tied) (funext fun r => ?_)
  dsimp only
  split
  · next h => rw [e r h, Option.map_or]; rfl
  · rfl
theorem owned_or (h : Owned C has b) {q : Node Γ → Prop} {d : ∀ r, Decidable (q r)} {v : Node Γ → Option (Option (Option (Party Γ.ρ) × Sheet))} {k}
    (e : ∀ r i y, q r → v r = some (some (some i, y)) → i ∉ C → r.2.1 = i ∧ has (r.1, i)) : Owned C has ⟨fun r => @ite _ (q r) (d r) ((b.bound r).or (v r)) (b.bound r), k, b.proved, b.tied⟩ := by
  intro r i y z hi
  dsimp only at z
  split at z
  · next c =>
    cases w : b.bound r with
    | none => rw [w] at z; exact e r i y c z hi
    | some _ => rw [w] at z; exact h r i y (w.trans z) hi
  · exact h r i y z hi
theorem choose_congr {α : Type} {P P' : α → Prop} (e : ∀ x, P x ↔ P' x) (h : ∃ x, P x) (h' : ∃ x, P' x) : h.choose = h'.choose := by
  obtain rfl : P = P' := funext fun x => propext (e x)
  rfl
/-- The answers agree, and the boards stay tied. -/
def Boards (C : Finset (Party Γ.ρ)) (co : Shares Γ) (has : Sid × Party Γ.ρ → Prop) {α : Type} (a a' : α × Board Γ) : Prop := a.1 = a'.1 ∧ a.2 = raise C co a'.2 ∧ Owned C has a'.2
theorem twin_commit (h : Owned C has b) {i id B κ ν e e'} (own : i ∉ C → has (id, i))
    (same : ∀ n, (e n).map (fun l : Leaf => { l with entry.d := 1 }) = (filled C co (id, i, 0, 0) (some i, ⟨hat κ, ν, fun n => (e' n).map fun l : Leaf => { l with entry.d := 1 }⟩)).2.leaf n) :
    Twin (Boards C co has) (board τ (· ∈ C) (some i) (.commit id B κ ν e) (raise C co b)) (board τ (· ∈ C) (some i) (.commit id B κ ν e') b) := by
  refine .maps _ fun x _ => ⟨rfl, raise_or fun r q => ?_, owned_or h fun r j y q z hj => ?_⟩
  · obtain ⟨_, _, k, s⟩ := r
    obtain ⟨rfl, rfl, -⟩ := q
    rw [funext same]
    simp only [filled, Option.map_some]; split <;> rfl
  · cases z; exact ⟨q.2.1, q.1 ▸ own hj⟩
theorem twin_prove (h : Owned C has b) {r : Node Γ} {s radius mine mine'} (same : (∃ i ∈ c, i ∉ C) → mine = none ∧ mine' = some (co (r.1, r.2.1) (s.n / 4))) :
    Twin (Boards C co has) (board τ (· ∈ C) c (.prove r s radius mine) (raise C co b)) (board τ (· ∈ C) c (.prove r s radius mine') b) := by
  have note (t : Option Trial) {t' k k'} (z : t = t') : Boards C co has (t, @ite _ (t = none) k (raise C co b) { raise C co b with proved := update (raise C co b).proved (r, s.shown) (some radius) })
      (t', @ite _ (t' = none) k' b { b with proved := update b.proved (r, s.shown) (some radius) }) := by
    subst z
    by_cases e : t = none
    · rw [if_pos e, if_pos e]; exact ⟨rfl, rfl, h⟩
    · rw [if_neg e, if_neg e]; exact ⟨rfl, rfl, h⟩
  have free : (∀ i y, (raise C co b).bound r ≠ some (some (some i, y))) ↔ ∀ i y, b.bound r ≠ some (some (some i, y)) :=
    ⟨fun z i y e => z i _ (bound_iff.2 ⟨y, e, rfl⟩), fun z i y e => let ⟨y', e, _⟩ := bound_iff.1 e; z i y' e⟩
  by_cases q : ∃ i ∈ c, i ∉ C
  · simp only [board, if_pos q, (same q).1, (same q).2, Option.elim_none, Option.elim_some, free]
    have iff (x) : (∃ y, (raise C co b).bound r = some (some (c, y)) ∧ y.Proves x s radius) ↔
        ∃ y, b.bound r = some (some (c, y)) ∧ (y.holding (co (r.1, r.2.1) (s.n / 4))).Proves x s radius := by
      simp only [bound_iff, filled, if_pos q]
      exact ⟨fun ⟨_, ⟨y, e, rfl⟩, p⟩ => ⟨y, e, p⟩, fun ⟨y, e, p⟩ => ⟨_, ⟨y, e, rfl⟩, p⟩⟩
    split
    · next e =>
      rw [dif_pos (e.imp fun x => (iff x).1)]
      exact .congr (congrArg (fun x : Leaf => (τ x.entry.a).map _) (choose_congr iff _ (e.imp fun x => (iff x).1))) rfl (.maps _ fun t _ => note t rfl)
    · next e => rw [dif_neg fun z => e (z.imp fun x => (iff x).2)]; exact .pure (note _ (by congr!))
  · simp only [board, if_neg q, free]
    have iff (x) : (∃ y, (raise C co b).bound r = some (some (c, y)) ∧ y.Proves x s radius) ↔ ∃ y, b.bound r = some (some (c, y)) ∧ y.Proves x s radius := by
      simp only [bound_iff, filled, if_neg q]
      exact ⟨fun ⟨_, ⟨y, e, rfl⟩, p⟩ => ⟨y, e, p⟩, fun ⟨y, e, p⟩ => ⟨_, ⟨y, e, rfl⟩, p⟩⟩
    split
    · next e => rw [dif_pos (e.imp fun x => (iff x).1)]; exact .maps _ fun t _ => note t rfl
    · next e => rw [dif_neg fun z => e (z.imp fun x => (iff x).2)]; exact .pure (note _ (by congr!))
/-- The calls that read no shares. -/
def Blind : Post Γ → Prop | .commit .. | .prove .. => False | _ => True
theorem twin_blind (h : Owned C has b) {x : Post Γ} (hx : Blind x) : Twin (Boards C co has) (board τ (· ∈ C) c x (raise C co b)) (board τ (· ∈ C) c x b) := by
  cases x with
  | commit | prove => exact hx.elim
  | bind id l x y k =>
    refine .pure ⟨rfl, ?_, ?_⟩ <;> dsimp only <;> split
    · next q =>
      subst q
      refine raise_or fun r _ => ?_
      cases y r.2.2.1 <;> simp [filled]
    · rfl
    · next q => subst q; exact owned_or h fun r i y _ z => by obtain ⟨_, -, z⟩ := Option.map_eq_some_iff.1 z; cases z
    · exact h
  | accept id l x => exact .pure ⟨rfl, raise_or fun _ _ => rfl, owned_or h nofun⟩
  | verify => exact .pure ⟨rfl, rfl, h⟩
  | verifyKey => exact .pure ⟨rfl, rfl, h⟩
  | proveKey =>
    refine .pure ⟨rfl, ?_, ?_⟩
    · exact (@apply_ite _ _ (raise C co) _ (_) { b with tied := insert _ b.tied } b).symm
    · dsimp only; split <;> exact h
/-- The calls of the adversary. -/
theorem twin_bad (h : Owned C has b) (hc : ∀ i ∈ c, i ∈ C) (x : Post Γ) : Twin (Boards C co has) (board τ (· ∈ C) c x (raise C co b)) (board τ (· ∈ C) c x b) := by
  have no : ¬ ∃ i ∈ c, i ∉ C := fun ⟨i, a, z⟩ => z (hc i a)
  cases x
  case commit =>
    cases c with
    | none => exact .pure ⟨rfl, rfl, h⟩
    | some i => exact twin_commit h (absurd (hc i rfl)) fun n => by rw [filled, if_neg no]
  case prove => exact twin_prove h (absurd · no)
  all_goals exact twin_blind h trivial

end Glaze.Game.Joined.Delay
