import RobustTables.Proof.Run.NoteBook

/-! # The run for `u`: the counts of all programs in the proof -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
namespace Note
section Law
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem law_mono {c : Prog Q R α} {m n : ℕ} (h : Law.Calls o c m) (e : m ≤ n) : Law.Calls o c n := by
  induction c generalizing m n with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) e
  | ask x k ih => exact ⟨h.1.trans e, fun r => ih r (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem law_bind {c : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : Law.Calls o c a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (c >>= f) (a + b) := by
  induction c generalizing a with
  | ret x => exact law_mono (hf x) (Nat.le_add_left _ _)
  | draw q k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih =>
    refine ⟨h.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (h.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := h.1; omega]
theorem law_map {c : Prog Q R α} {f : α → β} {a : ℕ} (h : Law.Calls o c a) : Law.Calls o (f <$> c) a :=
  law_bind (f := fun x => pure (f x)) (b := 0) h fun _ => trivial
/-- A host that makes one marked call at most for a marked call, and none for another. -/
theorem law_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o' (o x).toNat) {c : Prog Q R α} {m : ℕ}
    (hc : Law.Calls o c m) (s : σ) : Law.Calls o' (c.serve h s) m := by
  induction c generalizing m s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (hc b hb) s
  | ask x f ih => exact law_mono (law_bind (hh x s).law fun r => ih r.1 (hc.2 r.1) r.2) (by have := hc.1; omega)
theorem law_or {o₁ o₂ : Q → Bool} {c : Prog Q R α} {a b : ℕ} (h₁ : Law.Calls o₁ c a) (h₂ : Law.Calls o₂ c b) :
    Law.Calls (fun x => o₁ x || o₂ x) c (a + b) := by
  induction c generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h₁ x hx) (h₂ x hx)
  | ask x k ih =>
    have e₁ := h₁.1; have e₂ := h₂.1
    have e : (o₁ x || o₂ x).toNat ≤ (o₁ x).toNat + (o₂ x).toNat ∧ (o₁ x).toNat ≤ (o₁ x || o₂ x).toNat ∧
        (o₂ x).toNat ≤ (o₁ x || o₂ x).toNat ∧ (o₁ x || o₂ x).toNat ≤ 1 := by cases o₁ x <;> cases o₂ x <;> simp
    refine ⟨show (o₁ x || o₂ x).toNat ≤ a + b by omega, fun r => ?_⟩
    cases h : o₁ x
    · exact law_mono (ih r (h₁.2 r) (h₂.2 r)) (by simp only [h, Bool.false_or, Bool.toNat_false] at *; omega)
    · exact law_mono (ih r (h₁.2 r) (h₂.2 r)) (by simp only [h, Bool.true_or, Bool.toNat_true] at *; omega)
/-- A sequence whose second part is counted on the results that the first part can give. -/
theorem calls_leaves {P : α → Prop} {c : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : c.Calls o a) (l : Leaves P c)
    (hf : ∀ x, P x → (f x).Calls o b) : (c >>= f).Calls o (a + b) := by
  induction c generalizing a with
  | ret x => exact (hf x l).mono (Nat.le_add_left _ _)
  | draw q k ih => exact fun x => ih x (h x) (l x)
  | ask x k ih =>
    refine ⟨h.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (h.2 r) (l r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := h.1; omega]
theorem leaves_seq {P : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {P : β → Prop} (c : Prog Q R α) {f : α → β} (hf : ∀ a, P (f a)) : Leaves P (f <$> c) := leaves_seq c hf
theorem leaves_ite {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q R α} (ha : Leaves P a) (hb : Leaves P b) : Leaves P (if c then a else b) := by
  split_ifs <;> assumption
theorem calls_lift {Z : Type} {V : Z → Type} {o : Q ⊕ Z → Bool} {c : Prog Q R α} {n : ℕ} (h : c.Calls (fun z => o (.inl z)) n) :
    (lift (V := V) c).Calls o n := by
  have := Prog.Calls.via (o' := o) (k := 1) (g := fun z => call (R := Two R V) (.inl z)) (fun z => by simpa using Prog.Calls.call (R := Two R V) (.inl z)) h
  rwa [one_mul] at this
theorem calls_unmarked (c : Prog Q R α) (h : ∀ z, o z = false) : c.Calls o 0 := by
  rw [show o = fun _ => false from funext h]; exact Prog.Calls.none c 0
theorem law_aside {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {c : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (h : Law.Calls (Sum.elim o fun _ => false) c n) : Law.Calls o (aside ν c) n := by
  refine law_map (law_serve (fun z T => ?_) h _)
  rcases z with z | z
  · exact (Prog.Calls.call z).map
  · simp only [keeps]; split
    · trivial
    · exact (Prog.Calls.sample _ _).map
end Law

variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem calls_moved {Q σ : Type} {R : Q → Type} {o : Q → Bool} {play : (x : X.Move) → σ → Prog Q R (x.Reply × σ)} {x : X.Move} {n : ℕ}
    (h : ∀ x' s, x'.Tries = x.Tries → (play x' s).Calls o n) (s : σ) : (moved Y play x s).Calls o n := by
  unfold moved; split
  · trivial
  · exact h _ _ rfl
  · exact (h _ _ rfl).map
  · exact h _ _ rfl
section Running
variable {Q : Type} {A : Q → Type} {o : (Q ⊕ Y.Extra C) ⊕ Y.Tool C → Bool} (F : X.Front) (v : Under) (T : Y.Track)
theorem calls_extra (z : Y.Extra C) : (extra z : Y.Over C Q A _).Calls o (o (.inl (.inr z))).toNat := calls_lift (Prog.Calls.call _)
theorem calls_tool (x : Y.Tool C) : (tool x : Y.Over C Q A _).Calls o (o (.inr x)).toNat := Prog.Calls.call _
/-- The count `n` covers the one call of a move that may be marked. -/
def Covers (o : (Q ⊕ Y.Extra C) ⊕ Y.Tool C → Bool) (n : ℕ) : Y.Turn C → Prop
  | .ask z => (o (.inl (.inr z))).toNat ≤ n
  | .reply .. => ∀ κ j a d, (o (.inr (.inr (.commit κ j a d)))).toNat ≤ n
  | .root .. => ∀ κ j ρ, (o (.inr (.inr (.root κ j ρ)))).toNat ≤ n
  | .list .. => ∀ κ j E, (o (.inr (.inr (.list κ j E)))).toNat ≤ n
  | _ => True
theorem calls_running (chain : ∀ z, o (.inl (.inr (.inl z))) = false) (words : ∀ c, o (.inr (.inl c)) = false) {n : ℕ} (x : Y.Turn C)
    (h : Covers o n x) : (running U F v T x : Y.Over C Q A _).Calls o n := by
  have e (z) : (extra (.inl z) : Y.Over C Q A _).Calls o 0 := (calls_extra _).mono (by simp [chain])
  have w (c) : (tool (.inl c) : Y.Over C Q A _).Calls o 0 := (calls_tool _).mono (by simp [words])
  cases x with
  | ask z => exact (Prog.Calls.ite (Prog.Calls.pure _ _) ((calls_extra z).mono h).map).map
  | fix k => trivial
  | offer b k => exact Prog.Calls.ite (Prog.Calls.sample _ _).map trivial
  | start j b x =>
    simp only [running, onBatch]; split
    · exact Prog.Calls.ite (Prog.Calls.ite ((e _).bind_le (fun _ => (w _).bind fun _ => Prog.Calls.pure _ 0) (Nat.zero_le _)) trivial) trivial
    · trivial
  | reply j b y =>
    simp only [running, onBatch]; split
    · refine Prog.Calls.ite ?_ trivial
      split
      · refine Prog.Calls.ite ((e _).bind_le (b := n) (fun _ => Prog.Calls.ite trivial (Prog.Calls.ite ?_ ?_)) (by omega)) trivial
        · exact (w _).bind_le (fun _ => Prog.Calls.pure _ 0) (Nat.zero_le _)
        · exact ((calls_tool _).mono (h _ _ _ _)).bind fun _ => Prog.Calls.pure _ 0
      · trivial
    · trivial
  | root j b ρ =>
    simp only [running, onBatch]; split
    · refine Prog.Calls.ite ?_ trivial
      split
      · exact ((calls_tool _).mono (h _ _ _)).map
      · trivial
    · trivial
  | list j b E =>
    simp only [running, onBatch]; split
    · refine Prog.Calls.ite ?_ trivial
      split
      · exact ((calls_tool _).mono (h _ _ _)).map
      · trivial
    · trivial
/-- A call of an oracle is no pass. -/
theorem ask_passes (z : Y.Extra C) : Leaves (fun r => r.2.2 = none) (running U F v T (.ask z) : Y.Over C Q A _) := leaves_map _ fun _ => rfl
end Running

/-- The simulator makes one call at most for each call of the adversary, of the same class. -/
theorem calls_unrun {α : Type} {P : Y.Player C α} {o : Bytes ⊕ X.Move → Bool} {o' : Y.Calls C → Bool} {n : ℕ} (hP : Law.Calls o' P n)
    (hash : ∀ z, (o (.inl z)).toNat ≤ (o' (.inl z)).toNat) (move : ∀ x x' : X.Move, x'.Tries = x.Tries → (o (.inr x')).toNat ≤ (o' (.inr (.inl x))).toNat)
    (pass : ∀ x j b K, (∀ z, x ≠ .ask z) → (o (.inr (.pass j b K))).toNat ≤ (o' (.inr (.inr x))).toNat) : Law.Calls o (unrun U P) n := by
  refine law_map (law_aside (law_map (law_serve (o := Sum.elim (Sum.elim o fun _ => false) fun _ => false) (fun z s => ?_) (law_serve (fun x s => ?_) hP _) _)))
  · rcases z with z | c | x
    · exact (Prog.Calls.call z).map
    · exact (Prog.Calls.sample _ _).map
    · exact (Prog.Calls.via (k := 0) (m := 0) (fun z => Prog.Calls.call_zero rfl _) (Prog.Calls.none _ 0)).map
  · rcases x with z | x | x
    · exact (calls_lift (calls_lift ((Prog.Calls.call _).mono (hash z)))).map
    · exact (calls_moved (fun x' _ e => (calls_lift (calls_lift ((Prog.Calls.call _).mono (move x x' e)))).map) _).map
    · have run := calls_running (U := U) (A := Two (fun _ => Out) Firm.Move.Reply) (o := Sum.elim (Sum.elim o fun _ => false) fun _ => false) s.1.front ⟨0, 0, -s.1.e⟩ s.2
        (fun _ => rfl) (fun _ => rfl) (n := 0) x (by cases x <;> simp [Covers])
      by_cases a : ∃ z, x = .ask z
      · obtain ⟨z, rfl⟩ := a
        refine (calls_leaves (b := 0) run (ask_passes _ _ _ z) fun r e => ?_).mono (Nat.zero_le _)
        obtain ⟨r, T, y⟩ := r
        obtain rfl : y = none := e
        trivial
      · refine run.bind_le (fun r => ?_) (Nat.zero_add _).le
        obtain ⟨r, T, _ | y⟩ := r
        · trivial
        · exact (calls_lift (calls_lift ((Prog.Calls.call _).mono (pass x _ _ _ fun z e => a ⟨z, e⟩)))).map.map

/-- The holders call the tools once at most for each call of the adversary. -/
theorem calls_host {α : Type} {P : Y.Player C α} {o : (Oracle X ⊕ Y.Extra C) ⊕ Y.Tool C → Bool} {o' : Y.Calls C → Bool} {n : ℕ} (hP : Law.Calls o' P n)
    (N : ℕ) (key : Key) (base : ∀ z, o (.inl (.inl z)) = false) (chain : ∀ z, o (.inl (.inr (.inl z))) = false) (words : ∀ c, o (.inr (.inl c)) = false)
    (h : ∀ x, Covers o (o' (.inr (.inr x))).toNat x) (s) : Law.Calls o (P.serve (host U N key) s) n := by
  have low {β : Type} (c : X.Whole β) (m : ℕ) : (lift (lift c) : Y.Over C (Oracle X) Oracle.Val β).Calls o m :=
    (calls_lift (calls_lift (calls_unmarked c base))).mono (Nat.zero_le _)
  refine law_serve (fun x s => ?_) hP _
  rcases x with z | x | x
  · exact (low _ _).map
  · exact (calls_moved (fun _ _ _ => low _ _) _).map
  · refine (calls_running _ _ _ chain words x (h x)).bind (b := 0) fun r => ?_
    obtain ⟨r, T, _ | y⟩ := r
    · trivial
    · exact (low _ _).map
end Note
open Note

theorem counts {p : Profile} {X : Firm p} (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) : Counts Y C U := by
  intro β α N key g P t h h' m ⟨h₁, h₂, h₃⟩
  refine ⟨⟨calls_unrun h₁ (fun _ => le_rfl) (fun _ _ _ => le_rfl) fun _ _ _ _ _ => le_rfl,
    calls_unrun h₂ (fun _ => le_rfl) (fun _ _ e => (congrArg Bool.toNat e).le) fun _ _ _ _ _ => Nat.zero_le _,
    calls_unrun h₃ (fun _ => le_rfl) (fun _ _ e => by simp [Calls.Tries, e]) fun x _ _ _ a => ?_⟩, law_serve (fun x s => ?_) (law_or h₂ h₃) _, ?_, ?_, ?_, ?_, ?_⟩
  · cases x with
    | ask z => exact absurd rfl (a z)
    | _ => exact le_rfl
  · rcases x with z | x | x
    · exact (Prog.Calls.sample _ _).map
    · exact (calls_moved (fun _ _ _ => (Prog.Calls.sample _ _).map) _).map
    · refine (Prog.Calls.call_one _).bind_le (b := 0) (fun r => ?_) (by simp)
      obtain ⟨r, _ | y⟩ := r
      · trivial
      · exact (Prog.Calls.sample _ _).map.map
  all_goals
    first
      | refine calls_host h₂ N key (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_) _
      | refine calls_host h₃ N key (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_) _
    cases x with
    | ask z => first | exact Bool.toNat_le _ | exact le_rfl
    | reply | root | list => intros _ _ _; first | exact Bool.toNat_le _ | exact Nat.zero_le _ | exact fun _ => Bool.toNat_le _ | exact fun _ => Nat.zero_le _
    | _ => trivial

end RobustTables.Run
