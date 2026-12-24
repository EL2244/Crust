import RobustTables.Proof.Sound.Plan
import Common.Tools.Prog

/-! # Progress: a list has at most two runs of (Z1) -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
open Firm
namespace Counted
variable {p : Profile} {X : Firm p} {α β : Type} {c : Name → ℕ}

/-- On each path the result and the counts of runs of (Z1), by the coin of the list, meet `P`. -/
def Tr : X.Office' α → (Name → ℕ) → (α → (Name → ℕ) → Prop) → Prop
  | .ret a, c, P => P a c
  | .draw _ k, c, P => ∀ b, Tr (k b) c P
  | .ask (.inl _) k, c, P => ∀ r, Tr (k r) c P
  | .ask (.inr x) k, c, P => ∀ r, Tr (k r) (fun n => c n + if x.v.list.coin = n then 1 else 0) P
theorem tr_pure {a : α} {P} (h : P a c) : Tr (pure a : X.Office' α) c P := h
theorem tr_bind {A : X.Office' α} {f : α → X.Office' β} {Q P} (h : Tr A c Q) (k : ∀ a c', Q a c' → Tr (f a) c' P) : Tr (A >>= f) c P := by
  induction A generalizing c with
  | ret a => exact k a c h
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => cases x <;> exact fun r => ih r (h r)
theorem Tr.mono {A : X.Office' α} {Q P} (h : Tr A c Q) (k : ∀ a c', Q a c' → P a c') : Tr A c P := by
  have := tr_bind (f := pure) h k
  rwa [bind_pure] at this
theorem tr_plain (A : X.Office α) : Tr (plain A) c fun _ c' => c' = c := by
  induction A with
  | ret a => exact rfl
  | draw l g ih => exact ih
  | ask x g ih => exact ih
theorem tr_plain_bind {A : X.Office α} {f : α → X.Office' β} {P} (k : ∀ a, Tr (f a) c P) : Tr (plain A >>= f) c P :=
  tr_bind (tr_plain A) fun a _ e => e ▸ k a
theorem tr_run_bind {A : X.Work' α} {f : α → X.Work' β} {Q} {P : Except (Event p) β → (Name → ℕ) → Prop} (h : Tr A.run c Q)
    (e : ∀ x c', Q (.error x) c' → P (.error x) c') (k : ∀ a c', Q (.ok a) c' → Tr (f a).run c' P) : Tr (A >>= f).run c P :=
  tr_bind h fun a c' q => by
    cases a
    · exact e _ _ q
    · exact k _ _ q
theorem tr_works_bind {A : X.Work α} {f : α → X.Work' β} {P : Except (Event p) β → (Name → ℕ) → Prop} (e : ∀ x, P (.error x) c) (k : ∀ a, Tr (f a).run c P) :
    Tr (works A >>= f).run c P := tr_run_bind (tr_plain _) (fun x _ q => q ▸ e x) fun a _ q => q ▸ k a
theorem tr_does_bind {A : X.Office' α} {f : α → X.Work' β} {Q} {P : Except (Event p) β → (Name → ℕ) → Prop} (h : Tr A c Q) (k : ∀ a c', Q a c' → Tr (f a).run c' P) :
    Tr (does' A >>= f).run c P :=
  tr_run_bind (Q := fun r c' => ∃ a, r = .ok a ∧ Q a c') (tr_bind h fun a _ q => ⟨a, rfl, q⟩) (fun _ _ ⟨_, q, _⟩ => nomatch q)
    fun a c' ⟨_, q, q'⟩ => by cases q; exact k a c' q'
theorem tr_ite {t : Prop} [Decidable t] {A B : X.Office' α} {P} (h : t → Tr A c P) (h' : ¬ t → Tr B c P) : Tr (if t then A else B) c P := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem tr_run_ite {t : Prop} [Decidable t] {A B : X.Work' α} {P} (h : t → Tr A.run c P) (h' : ¬ t → Tr B.run c P) : Tr (if t then A else B).run c P := by
  split
  exacts [h ‹_›, h' ‹_›]

section
variable {Q : Type} {R : Q → Type}
theorem leaves_bind {A : Prog Q R α} {f : α → Prog Q R β} {P' : α → Prop} {P : β → Prop} (h : Leaves P' A) (k : ∀ a, P' a → Leaves P (f a)) :
    Leaves P (A >>= f) := by
  induction A with
  | ret a => exact k a h
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact fun r => ih r (h r)
theorem leaves_map {A : Prog Q R α} {f : α → β} {P : β → Prop} (k : ∀ a, P (f a)) : Leaves P (f <$> A) := by
  induction A with
  | ret a => exact k a
  | draw l g ih => exact ih
  | ask x g ih => exact ih
end
/-- The counts in a record. -/
def counts (L : X.Log) (n : Name) : ℕ := L.countP fun | .inr y => decide (y.1.v.list.coin = n) | _ => false
theorem leaves_serve (C : Finset p.Party) (Z : X.Cheats) {A : X.Office' α} {P} (N : X.Net Z.σ) (L : X.Log) (h : Tr A (counts L) P) :
    Leaves (fun r => P r.1 (counts r.2.2)) (A.serve (noting C Z) (N, L)) := by
  induction A generalizing N L P with
  | ret a => exact h
  | draw l g ih => exact fun b => ih b N L (h b)
  | ask x g ih =>
    cases x with
    | inl z =>
      refine leaves_bind (P' := fun r => counts r.2.2 = counts L) (leaves_map fun _ => funext fun n => by simp [counts]) fun r e => ih r.1 r.2.1 r.2.2 (e ▸ h r.1)
    | inr x =>
      refine leaves_bind (P' := fun r => counts r.2.2 = fun n => counts L n + if x.v.list.coin = n then 1 else 0)
        (fun s => leaves_map fun _ => funext fun n => by simp [counts, List.countP_cons]) fun r e => ih r.1 r.2.1 r.2.2 (e ▸ h r.1)
theorem tr_ok {a : α} {P} (h : P (.ok a) c) : Tr (pure a : X.Work' α).run c P := h
theorem tr_own (x : Check p) : Tr (own (A := Two (fun _ => Out) Order.Reply) (V := fun _ => Salt × Vec 5 X.F) x : X.Office' _) c
    fun _ c' => c' = fun n => c n + if x.v.list.coin = n then 1 else 0 := fun _ => rfl
attribute [irreducible] Tr

/-- The count of `n` grows by `m` at most, and the others stay. -/
def Adds (n m : ℕ) (c c' : Name → ℕ) : Prop := c' n ≤ c n + m ∧ ∀ n' ≠ n, c' n' = c n'
theorem Adds.refl (n m : ℕ) (c : Name → ℕ) : Adds n m c c := ⟨Nat.le_add_right _ _, fun _ _ => rfl⟩
theorem tr_laneTest (x : Check p) (k : p.Party → X.R.K) : Tr (laneTest' x k) c fun _ => Adds x.v.list.coin 1 c :=
  tr_bind (tr_own x) fun _ _ e' => (tr_plain _).mono fun _ _ e => by subst e e'; exact ⟨by simp, fun n h => by simp [h.symm]⟩
theorem tr_rescue (v : View p) (i : Fin 16) (a : Chal) (k : p.Party → X.R.K) (Z : p.Party → Vec 5 Fq) :
    Tr (rescue' v i a k Z) c fun _ => Adds v.list.coin 2 c := by
  rw [rescue']
  refine tr_bind (tr_laneTest _ _) fun e c' h => ?_
  have h' : Adds v.list.coin 2 c c' := ⟨h.1.trans (by simp), h.2⟩
  refine tr_ite (fun _ => tr_pure h') fun _ => tr_plain_bind fun a => ?_
  dsimp only
  refine tr_ite (fun _ => ?_) fun _ => tr_bind (tr_laneTest _ _) fun e' c'' h'' => tr_pure ?_
  · rw [pure_bind]; exact tr_pure h'
  exact ⟨by have := h.1; have := h''.1; dsimp only at *; omega, fun n hn => (h''.2 n hn).trans (h.2 n hn)⟩
variable (k : Public) (e : Name → Vec 5 Fq)
theorem tr_release (m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags) (l : List ℕ) (W : X.Walk) :
    Tr (release' k e m l W).run c fun r c' => Adds W.view.list.coin 2 c c' ∧ ∀ W', r = .ok (.inl W') → c' = c ∧ W'.view = W.view := by
  induction l generalizing W with
  | nil => exact tr_ok ⟨.refl .., fun W' h => by cases h; exact ⟨rfl, rfl⟩⟩
  | cons n l ih =>
    have err (x : Event p) : Adds W.view.list.coin 2 c c ∧ ∀ W' : X.Walk, (.error x : Except (Event p) (X.Walk ⊕ Ending p)) = .ok (.inl W') →
        c = c ∧ W'.view = W.view := ⟨.refl .., fun _ h => nomatch h⟩
    rw [release']
    dsimp only
    refine tr_works_bind err fun b => tr_works_bind err fun no => tr_works_bind err fun yes => tr_run_ite (fun _ => ?_) fun _ => tr_run_ite (fun _ => ?_) fun _ => ?_
    · exact ih _
    · refine tr_works_bind err fun lock => tr_works_bind err fun σ => tr_works_bind err fun t => tr_run_ite (fun _ => ?_) fun _ => ?_
      · exact tr_works_bind err fun _ => tr_ok ⟨.refl .., fun _ h => nomatch h⟩
      · refine tr_does_bind (tr_rescue ..) fun r c' h => ?_
        rcases r with _ | ⟨x, z⟩
        · exact tr_ok ⟨h, fun _ h => nomatch h⟩
        · exact tr_works_bind (fun _ => ⟨h, fun _ h => nomatch h⟩) fun _ => tr_ok ⟨h, fun _ h => nomatch h⟩
    · exact tr_works_bind err fun _ => tr_works_bind err fun _ => tr_ok ⟨.refl .., fun _ h => nomatch h⟩
theorem tr_rounds (toss : Toss) (plan : List ℕ) (D : List Fp) (W : X.Walk) :
    Tr (rounds' k e toss plan D W).run c fun _ => Adds W.view.list.coin 2 c := by
  induction plan generalizing D W with
  | nil => exact tr_ok (.refl ..)
  | cons n l ih =>
    have err (_ : Event p) : Adds W.view.list.coin 2 c c := .refl ..
    rw [rounds']
    dsimp only
    refine tr_works_bind err fun picks => ?_
    cases picks.find? (·.2.isNone) with
    | some y => exact tr_works_bind err fun _ => tr_ok (.refl ..)
    | none =>
      refine tr_works_bind err fun m => ?_
      have tail (W₁ : X.Walk) (h₁ : W₁.view.list = W.view.list) (D₁ : List Fp) (L : List ℕ) (fit : Finset p.Party) :
          Tr (if fit = W.view.list.signers then (do
              match ← release' k e m L W₁ with
              | .inl W => rounds' k e toss l D₁ W
              | .inr x => pure x)
            else do works (dispute W₁); works (raise { named := W.view.list.signers \ fit }); pure .stalled : X.Work' (Ending p)).run c
            fun _ => Adds W.view.list.coin 2 c := by
        refine tr_run_ite (fun _ => tr_run_bind (tr_release ..) (fun _ _ h => h₁ ▸ h.1) fun r c' h => ?_) fun _ =>
          tr_works_bind err fun _ => tr_works_bind err fun _ => tr_ok (.refl ..)
        cases r with
        | inl W₂ =>
          obtain ⟨rfl, e₂⟩ := h.2 _ rfl
          have := ih D₁ W₂
          rwa [e₂, h₁] at this
        | inr x => exact tr_ok (h₁ ▸ h.1)
      refine tr_run_ite (fun _ => tr_works_bind err fun fit => ?_) fun _ => ?_
      · exact tail _ (by rfl) _ _ fit
      · rw [pure_bind]; exact tail _ (by rfl) _ _ _
theorem tr_serve (l : Listing p) (plan : List ℕ) : Tr (serve' (X := X) k e l plan) c fun _ => Adds l.coin 2 c := by
  rw [serve']
  refine tr_bind (Q := fun _ => Adds l.coin 2 c) (tr_works_bind (fun _ => .refl ..) fun m => ?_) fun r c' h => tr_plain_bind fun _ => tr_pure h
  dsimp only
  exact tr_run_ite (fun _ => tr_rounds ..) fun _ => tr_works_bind (fun _ => .refl ..) fun _ => tr_ok (.refl ..)

variable (X) in
/-- Counts are at most 2, and zero for coins in stock and for coins of batches that have not begun. -/
def Tidy (B : Books p) (c : Name → ℕ) : Prop := (∀ n, c n ≤ 2) ∧ (∀ n ∈ B.coins, c n = 0 ∧ X.batch (.coin n) ∈ B.batches.map (·.1)) ∧
  ∀ n, X.batch (.coin n) ∉ B.batches.map (·.1) → c n = 0
theorem tr_session {ε : ℝ} (ok : X.Ok ε) (Q : ℕ) (next : Books p → Turn p) (n : ℕ) (B : Books p) (h : Tidy X B c) :
    Tr (session' (X := X) k Q next n B) c fun _ c' => ∀ n, c' n ≤ 2 := by
  induction n generalizing B c with
  | zero => exact tr_pure h.1
  | succ n ih =>
    rw [session']
    refine tr_ite (fun a => ?_) fun _ => by rw [pure_bind]; exact ih B h
    revert a
    cases next B with
    | rest => exact fun a => a.elim
    | batch b size =>
      intro a
      show Tr ((B.afterBatch X b <$> plain _) >>= _) c _
      rw [bind_map_left]
      refine tr_plain_bind fun r => ih _ ?_
      cases r with
      | error x => exact ⟨h.1, fun n hn => ⟨(h.2.1 n hn).1, List.mem_cons_of_mem _ (h.2.1 n hn).2⟩, fun n hn => h.2.2 n fun m => hn (List.mem_cons_of_mem _ m)⟩
      | ok x =>
        refine ⟨h.1, fun n hn => ?_, fun n hn => h.2.2 n fun m => hn (List.mem_cons_of_mem _ m)⟩
        rcases List.mem_append.1 hn with hn | hn
        · exact ⟨(h.2.1 n hn).1, List.mem_cons_of_mem _ (h.2.1 n hn).2⟩
        · obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hn
          have e' : y = .coin n := by cases y <;> simp_all
          have hb : X.batch (.coin n) = b := ((ok.items b).2 _).1 (e' ▸ hy)
          exact ⟨h.2.2 n (hb ▸ a.1), hb ▸ List.mem_cons_self⟩
    | list l plan =>
      intro a
      show Tr ((B.afterList l <$> serve' k B.sum l plan) >>= _) c _
      rw [bind_map_left]
      refine tr_bind (tr_serve ..) fun r c' d => ih _ ?_
      have hc := h.2.1 _ a.2.2.2.2.2.2.1
      have e₁ : (B.afterList l r).coins = B.coins.filter (· ≠ l.coin) := by cases r <;> rfl
      have e₂ : (B.afterList l r).batches = B.batches := by cases r <;> rfl
      rw [Tidy, e₁, e₂]
      refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
      · by_cases e : n = l.coin
        · subst e; simpa [hc.1] using d.1
        · exact d.2 n e ▸ h.1 n
      · obtain ⟨m, e⟩ := List.mem_filter.1 hn
        exact ⟨(d.2 n (by simpa using e)).trans (h.2.1 n m).1, (h.2.1 n m).2⟩
      · exact (d.2 n fun e => hn (e ▸ hc.2)).trans (h.2.2 n hn)

end Counted
open Counted

theorem twice : Twice := fun p X C Z Q ε next n ok => by
  refine leaves_serve (P := fun _ c => ∀ n, c n ≤ 2) C Z _ _ (tr_plain_bind fun k => ?_)
  cases k with
  | none => exact tr_pure fun _ => Nat.zero_le _
  | some k => exact tr_session k ok Q next n {} ⟨fun _ => Nat.zero_le _, fun _ h => (nomatch h), fun _ _ => rfl⟩

end RobustTables.Sound
