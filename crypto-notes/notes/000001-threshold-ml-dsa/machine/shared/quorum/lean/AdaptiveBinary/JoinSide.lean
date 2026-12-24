import AdaptiveBinary.Join
import AdaptiveBinary.SideStmt
import MoulinBinary.JoinHidden
import MoulinBinary.JoinHeard
import MoulinBinary.JoinAligned
import MoulinBinary.JoinParted
/-! The other statements under adaptive corruption on machine code, from those on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor
open E2E (Y)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
theorem Short.left {τ : Type} {s : State Store τ} (h : Short s.2.1) : Short s.left :=
  ⟨h.ek, h.secret, fun x m => h.files x (List.mem_filter.1 m).1, h.procs⟩
theorem stand_map {σ τ α β : Type} (s : State σ τ) (h : β → Nat) (f : α → β) (l : List α) :
    s.stand h (l.map f) = (s.stand (fun x => h (f x)) l).map f := by
  unfold State.stand; rw [← List.map_take, List.filter_map]; rfl
theorem stand_take {σ τ α : Type} (s : State σ τ) (h : α → Nat) (l : List α) : (s.stand h l).take 128 = s.stand h l :=
  List.take_of_length_le (Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..))
theorem one_le_ind {p : Prop} [Decidable p] (h : p) : 1 ≤ ind (decide p) := by rw [decide_eq_true h, ind_true]
noncomputable abbrev both (p q : Prop) : Bool := decide (p ∧ q)
theorem of_both {p q : Prop} (h : both p q = true) : p ∧ q := of_decide_eq_true h
theorem ends_lost (O : Oracle) : Ends O Twins id (fun (_ : Unit) s => lost s.1 (codeMachine code) (s.left, s.2.2))
    fun _ s => lost s.1 (prog code) (s.left, s.2.2) where
  le _ W w t t' _ _ r := by
    have e : State.left (W, w, t') = State.left (W, w, t) := rfl
    dsimp only; rw [e]; exact lost_le O _ r
  flag _ s f := by rw [lost, if_pos (show s.left.flag = true from f), under_ret, ind_true]
variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hB hT
theorem sureA_on {red} (h : SureA (fun e => opened (code e)) red) : SureOnA B code (liftA (answer tr) id red) := fun W A z ν γ a =>
  below_le (wins_leR (stepsL hB hT) some ends_lost A a.2 (fun d => (a.1.1 d).1) ⟨nofun, nofun⟩) (h W _ z ν γ (within_wrap id a.1))
theorem hiddenA_on {red} (h : HiddenA (fun e => opened (code e)) red) : HiddenOnA B code (liftA (answer tr) id red) := fun W A z ν γ a =>
  bounds_le (wins_leR (stepsL hB hT) some (fun O => ⟨fun o W w t t' _ _ r => by
    simp only [under_ret]
    exact ind_le_of (ind_nonneg _) fun c => one_le_ind (found_of r c), fun o s f => by
    rw [under_ret]; exact one_le_ind (.inl f)⟩) A a.2 (fun d => (a.1.1 d).1) ⟨nofun, nofun⟩) (h W _ z ν γ (within_wrap id a.1))
theorem heardA_on {red} (h : HeardA (fun e => opened (code e)) red) : HeardOnA B code (liftA (answer tr) (·.1) red) := fun W A z ν γ a =>
  below_le (wins_leR (fun O => (steps0 hB hT O).rel) some (fun O => ⟨fun o W w t _ hW hw e =>
    e ▸ heard_via hB hT hW O (.ret o) _ trivial (Short.left (s := (W, w, t)) hw), fun o s f => last_flag (w := s.left) O f o⟩)
    A a.2 (fun d => (a.1.1 d).1) rfl) (h W _ z ν γ (within_wrap _ a.1))
theorem alignedA_on {red} (h : AlignedA (fun e => opened (code e)) red) : AlignedOnA B code (liftA (answer tr) (List.map (·.1)) red) :=
  fun W A z ν γ a => below_le (wins_leR (fun O => (steps0 hB hT O).rel) some (fun O => ⟨fun o W w t _ hW hw e => by
    subst e
    simp only [stand_map, under_map]
    generalize State.stand (W, w, t) _ o = o
    have g := answers_gives (w := w) O (fun e => opened (code e)) (o.map (·.1))
    rw [gives_under g]
    by_cases z : ∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0
    case neg => exact E_le_const _ (ind_nonneg _) fun _ _ => ind_le_of (ind_nonneg _) fun c => absurd c.1 z
    rcases on_gives hB O hw o z _ g with k | k
    · exact E_le_const _ (ind_nonneg _) fun _ _ => Rat.le_trans (ind_le_one _) (one_le_ind (.inr (.inl k)))
    · rw [gives_under k]
      exact ind_le_of (ind_nonneg _) fun c => one_le_ind c.2, fun o s f => by
    rw [under_map, gives_under (answers_gives ..)]; exact one_le_ind (.inl f)⟩)
    A a.2 (fun d => (a.1.1 d).1) rfl) (h W _ z ν γ (within_wrap _ a.1))
theorem ends_try {e : Entry} (he : e ≠ .make) {pts} (O : Oracle) (v : State Store Unit → List (TryOn ι) → _ → Bool)
    (v' : State Store Unit → List Try → _ → Bool)
    (h1 : ∀ s o l, v s o l = true → (∀ x ∈ o, off B code (.call x.1.1 e x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ v' s (o.map (·.1)) l = true)
    (h2 : ∀ s o l, s.2.1.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) → v' s o l = true) : Ends O Eq (List.map (·.1))
    (fun o s => (triesOn B code s.2.1 e pts (s.stand (·.1.1) o)).map (v s (s.stand (·.1.1) o)))
    fun o s => (tries (prog code) s.2.1 e pts (s.stand (·.1) o)).map (v' s (s.stand (·.1) o)) where
  le o W w t _ hW hw r := by
    subst r
    have k := try_via hB he (pts := pts) hT hW O (fun o w => v (W, w, t) o) (fun o w => v' (W, w, t) o) (fun _ _ _ => h1 _ _ _)
      (fun _ w _ => h2 (W, w, t) _ _) (.ret (State.stand (W, w, t) (·.1.1) o)) w trivial hw
    simp only [wrap, Prog.via, Prog.bind, ← List.map_take, stand_take] at k
    simp only [stand_map]
    exact k
  flag o s f := by rw [under_map, gives_under (tries_gives ..), h2 _ _ _ (.inl f), ind_true]
theorem lockedA_on {red} (h : LockedA (fun e => opened (code e)) red) : LockedOnA B code (liftA (answer tr) (List.map (·.1)) red) :=
  fun W A z ν γ a => below_le (wins_leR (fun O => (steps0 hB hT O).rel) some (fun O => ends_try hB hT (e := .free) nofun O
    (fun s o l => both (∀ x ∈ o, off B code (.call x.1.1 .free x.1.2.1 x.1.2.2.1, x.2) = 0) (unlocked s l)) (fun s _ l => decide (unlocked s l))
    (fun _ _ _ c => (of_both c).imp_right decide_eq_true) fun _ _ _ c => decide_eq_true (c.imp_right .inl))
    A a.2 (fun d => (a.1.1 d).1) rfl) (h W _ z ν γ (within_wrap _ a.1))
theorem partedA_on {red} (h : PartedA (fun e => opened (code e)) red) : PartedOnA B code (liftA (answer tr) (List.map (·.1)) red) :=
  fun W A z ν γ a => below_le (wins_leR (fun O => (steps0 hB hT O).rel) some (fun O => ends_try hB hT (e := .phase) nofun O
    (fun s o l => both (∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2.1, x.2) = 0) (unparted s (o.map (·.1.1)) l))
    (fun s o l => decide (unparted s (o.map (·.1)) l)) (fun _ o _ c => have c := of_both c; ⟨c.1, decide_eq_true (map_fst o ▸ c.2)⟩)
    fun _ _ _ c => decide_eq_true (c.imp_right .inl)) A a.2 (fun d => (a.1.1 d).1) rfl) (h W _ z ν γ (within_wrap _ a.1))
end Threshold.Moulin.On
