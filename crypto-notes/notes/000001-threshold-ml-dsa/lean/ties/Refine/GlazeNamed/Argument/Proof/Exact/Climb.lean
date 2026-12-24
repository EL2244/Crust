import Refine.GlazeNamed.Argument.Statement.Exact
import Refine.GlazeNamed.Argument.Proof.GamePaths
/-! # The shared climb as a program -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed each Prog)
open Fips204.Keccak (encodeString leftEncode)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting}

variable (g : (z : Ora₃ Γ) → z.Ans) {α β : Type}

/-- The hash of nodes on the table. -/
def nodeAt (l r : Bytes) : Bytes := .ofFn (g (.node (fix 48 l) (fix 48 r)))
theorem fixed_map (p : Code₃ Γ α) (f : α → β) (a : α) (h : fixed g p = .pure a) : fixed g (f <$> p) = .pure (f a) :=
  fixed_bind g p (fun a => pure (f a)) a h
theorem fixed_joined (l r : Bytes) : fixed g (joined (Γ := Γ) l r) = .pure (nodeAt g l r) := rfl
theorem fixed_sides (i : ℕ) (d s : Bytes) : fixed g (beneath (Γ := Γ) i d s) =
    .pure (if i % 2 = 0 then nodeAt g d s else nodeAt g s d) := by unfold beneath; split <;> rfl
theorem fixed_climbing (l : List (ℕ × Bytes)) (ns : List Bytes) : fixed g (climbing l ns) = .pure (climb (nodeAt g) l ns) := by
  fun_induction climb (nodeAt g) l ns with
  | case1 ns => rfl
  | case2 i d => rfl
  | case3 i d s ns => exact fixed_map g _ _ _ (fixed_sides g i d s)
  | case4 i d j d' rest ns c ih =>
    rw [climbing.eq_def]
    simp only [if_pos c]
    rw [fixed_bind g _ _ _ (fixed_joined g d d')]
    exact fixed_map g _ _ _ ih
  | case5 i d j d' rest c =>
    rw [climbing.eq_def]
    simp only [if_neg c]
    rfl
  | case6 i d j d' rest c s ns ih =>
    rw [climbing.eq_def]
    simp only [if_neg c]
    rw [fixed_bind g _ _ _ (fixed_sides g i d s)]
    exact fixed_map g _ _ _ ih
theorem fixed_rising (turns : List ℕ) (s : List (ℕ × Bytes) × List Bytes) : fixed g (rising turns.length s) =
    .pure ((turns.foldlM (fun s _ => climb (nodeAt g) s.1 s.2) s).map (·, pathOf (nodeAt g) turns.length s)) := by
  induction turns generalizing s with
  | nil => rfl
  | cons a turns ih =>
    rw [List.length_cons, rising, fixed_bind g _ _ _ (fixed_climbing g s.1 s.2), List.foldlM_cons]
    cases hu : climb (nodeAt g) s.1 s.2 with
    | none => rfl
    | some u =>
      rw [Option.elim_some, fixed_map g _ _ _ (ih u)]
      refine congrArg PMF.pure ?_
      show _ = Option.map _ (turns.foldlM _ u)
      rw [Option.map_map]
      refine congrArg (Option.map · _) (funext fun r => Prod.ext rfl (funext fun p => ?_))
      simp only [Function.comp, pathOf, hu, Option.getD_some]

/-! ## Counts -/
/-- The program draws nothing, makes at most n calls, and each result meets P. -/
def Brief (P : α → Prop) : Code₃ Γ α → ℕ → Prop
  | .ret a, _ => P a
  | .draw .., _ => False
  | .ask _ k, n => 1 ≤ n ∧ ∀ r, Brief P (k r) (n - 1)
namespace Brief
variable {P P' : α → Prop} {Q : β → Prop} {p : Code₃ Γ α} {n m : ℕ}
theorem mono (h : Brief P p n) (l : n ≤ m) (i : ∀ a, P a → P' a) : Brief P' p m := by
  induction p generalizing n m with
  | ret a => exact i a h
  | draw => exact h.elim
  | ask z k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem bind {f : α → Code₃ Γ β} (h : Brief P p n) (hf : ∀ a, P a → Brief Q (f a) m) : Brief Q (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (hf a h).mono (by omega) fun _ x => x
  | draw => exact h.elim
  | ask z k ih => exact ⟨by have := h.1; omega, fun r => (ih r (h.2 r)).mono (by have := h.1; omega) fun _ x => x⟩
theorem map {f : α → β} (h : Brief P p n) (hf : ∀ a, P a → Q (f a)) : Brief Q (f <$> p) n := h.bind (m := 0) hf
theorem ora (z : Ora₃ Γ) : Brief (fun _ => True) (ora₃ z) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem each : ∀ {k} {f : Fin k → Code₃ Γ α}, (∀ j, Brief (fun _ => True) (f j) 1) → Brief (fun _ => True) (each k f) k
  | 0, _, _ => trivial
  | k + 1, _, h => ((h 0).bind (Q := fun _ => True) fun a _ => (each fun j => h j.succ).map (f := Fin.cons (α := fun _ => α) a)
      fun _ _ => trivial).mono (by omega) fun _ x => x
theorem ite {c : Prop} [Decidable c] {q : Code₃ Γ α} (h : Brief P p n) (h' : Brief P q n) : Brief P (if c then p else q) n := by
  split <;> assumption
theorem cheap (h : Brief P p n) : Common.NoDraw p ∧ p.Calls (fun _ => true) n := by
  induction p generalizing n with
  | ret a => exact ⟨trivial, trivial⟩
  | draw => exact h.elim
  | ask z k ih => exact ⟨fun r => (ih r (h.2 r)).1, h.1, fun r => (ih r (h.2 r)).2⟩
end Brief
theorem brief_joined (l r : Bytes) : Brief (fun _ => True) (joined (Γ := Γ) l r) 1 := (Brief.ora _).map fun _ _ => trivial
theorem brief_sides (i : ℕ) (d s : Bytes) : Brief (fun _ => True) (beneath (Γ := Γ) i d s) 1 := by
  unfold beneath; split <;> exact brief_joined ..
theorem brief_climbing (l : List (ℕ × Bytes)) (ns : List Bytes) :
    Brief (fun o => ∀ r ∈ o, r.1.length ≤ l.length) (climbing (Γ := Γ) l ns) l.length := by
  have up {i : ℕ} {y : Bytes} {k : ℕ} (o : Option (List (ℕ × Bytes) × List Bytes)) (h : ∀ r ∈ o, r.1.length ≤ k) :
      ∀ r ∈ o.map fun r => ((i, y) :: r.1, r.2), r.1.length ≤ k + 1 := fun r hr => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hr
    exact Nat.succ_le_succ (h u hu)
  fun_induction climbing (Γ := Γ) l ns with
  | case1 ns => intro r hr; cases hr; rfl
  | case2 => exact nofun
  | case3 i d s ns => exact (brief_sides i d s).map fun _ _ r hr => by cases hr; rfl
  | case4 i d j d' rest ns c ih =>
    exact ((brief_joined d d').bind (Q := fun o => ∀ r ∈ o, r.1.length ≤ rest.length + 1) fun _ _ => ih.map fun o h => up o h).mono (by simp only [List.length_cons]; omega)
      fun o h r hr => (h r hr).trans (by simp only [List.length_cons]; omega)
  | case5 i d j d' rest c => exact nofun
  | case6 i d j d' rest c s ns ih =>
    exact ((brief_sides i d s).bind (Q := fun o => ∀ r ∈ o, r.1.length ≤ ((j, d') :: rest).length + 1) fun _ _ => ih.map fun o h => up o h).mono (by simp only [List.length_cons]; omega) fun o h => h
theorem brief_rising (n : ℕ) : ∀ k (s : List (ℕ × Bytes) × List Bytes), s.1.length ≤ n → Brief (fun _ => True) (rising (Γ := Γ) k s) (k * n)
  | 0, _, _ => trivial
  | k + 1, s, h => by
    refine ((brief_climbing s.1 s.2).bind (m := k * n) fun o ho => ?_).mono (by rw [Nat.succ_mul]; omega) fun _ x => x
    cases o with
    | none => trivial
    | some u => exact (brief_rising n k u ((ho u rfl).trans h)).map fun _ _ => trivial
theorem cheap : Cheap := fun Γ b s d x B => by
  refine Brief.cheap (P := fun _ => True) ?_
  unfold rebuilt
  cases decode level192 B with
  | none => trivial
  | some m =>
    rw [Option.elim_some]
    dsimp only
    refine Brief.mono (P := fun _ => True) (n := 1 + (1 + (1 + (27 + (13 * 27 + 0))))) ?_ (by norm_num) fun _ x => x
    refine (Brief.ora _).bind fun γ _ => (Brief.ora _).bind fun e _ => (Brief.ora _).bind fun w _ => ?_
    generalize List.filter _ (List.finRange 8192) = places
    refine Brief.ite trivial (Brief.bind (P := fun _ => True) (Brief.each fun _ => ?_) fun _ _ => ?_)
    · exact Brief.ora _
    refine Brief.bind (P := fun _ => True) (brief_rising 27 13 _ ?_) fun _ _ => trivial
    exact List.length_ofFn.le

end Refine.Glaze.Argument
