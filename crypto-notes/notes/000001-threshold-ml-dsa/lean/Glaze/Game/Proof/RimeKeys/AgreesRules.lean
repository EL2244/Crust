import Glaze.Game.Proof.RimeKeys.AgreesGood
import Glaze.Game.Proof.RimeKeys.AgreesEffects
/-! # Calls in order: rules for runs over the machine with the flag -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant.Order (lv_bind lv_all lv_seq lv_map lv_mono lv_pure lv_ite lv_keeps lv_serve lv_via)
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ} {X : Fin R → Made Γ.ρ}
  {α β : Type} {m m' : Mach Γ R}

theorem flagged (p : Prog (Inner Γ) Inner.Ans α) (u : St Γ R × Prop) (hb : u.2) :
    Leaves (fun r => r.2.2) (p.serve (watch test C j n Qr runs X) u) :=
  lv_keeps (I := fun u : St Γ R × Prop => u.2) (fun _ _ hu => lv_map (lv_all _ fun _ => Or.inl hu)) p hb
namespace Runs
variable {p : Prog (Inner Γ) Inner.Ans α} {P P' : α → Mach Γ R → Prop} {S : β → Mach Γ R → Prop}
theorem pure {a : α} (h : P a m) : Runs test C j n Qr runs X (pure a) m P := fun _ => Or.inr h
theorem bind {f : α → Prog (Inner Γ) Inner.Ans β} (h : Runs test C j n Qr runs X p m P) (hf : ∀ a m', P a m' → Runs test C j n Qr runs X (f a) m' S) :
    Runs test C j n Qr runs X (p >>= f) m S := fun e => by
  rw [serve_seq]
  refine lv_bind (h e) fun r hr => ?_
  by_cases b : r.2.2
  · exact lv_mono (flagged _ _ b) fun _ => Or.inl
  · have e : r.2 = ((r.2.1.1, r.2.1.2), False) := Prod.ext rfl (propext ⟨b, False.elim⟩)
    rw [e]; exact hf _ _ (hr.resolve_left b) _
theorem mono (h : Runs test C j n Qr runs X p m P) (i : ∀ a m', P a m' → P' a m') : Runs test C j n Qr runs X p m P' :=
  fun e => lv_mono (h e) fun _ => Or.imp_right (i _ _)
theorem map {f : α → β} (h : Runs test C j n Qr runs X p m fun a => S (f a)) : Runs test C j n Qr runs X (f <$> p) m S :=
  h.bind (f := fun a => Pure.pure (f a)) fun _ _ => pure
theorem call (eff : Effects test C j n Qr runs X) {y : Inner Γ} (ok : Ok j m) (fits : Fits C j n Qr runs m y) :
    Runs test C j n Qr runs X (call y) m fun a m' => Ok j m' ∧ Effect j y m a m' := fun e => by
  rw [serve_call]
  refine lv_map (lv_mono ((eff y m e).1 ok.1 fits) fun r hr => ?_)
  by_cases s : Sound j r.2.1
  exacts [.inr ⟨⟨hr.1, s⟩, hr.2⟩, .inl (.inr fun c => c.elim hr.1 s)]
end Runs

variable (test C j n Qr runs X) in
/-- The same for the code of party `i` in one run. -/
def Does (i : Party Γ.ρ) (run : ℕ) (p : Code₇ Γ α) (m : Mach Γ R) (Post : α → Mach Γ R → Prop) : Prop :=
  Runs test C j n Qr runs X (p.via fun o => call (R := Inner.Ans) (.act i run o)) m Post
variable {i : Party Γ.ρ} {run : ℕ}
namespace Does
variable {p : Code₇ Γ α} {P P' : α → Mach Γ R → Prop} {S : β → Mach Γ R → Prop}
theorem pure {a : α} (h : P a m) : Does test C j n Qr runs X i run (pure a) m P := Runs.pure h
theorem bind {f : α → Code₇ Γ β} (h : Does test C j n Qr runs X i run p m P) (hf : ∀ a m', P a m' → Does test C j n Qr runs X i run (f a) m' S) :
    Does test C j n Qr runs X i run (p >>= f) m S := by
  unfold Does; rw [via_bind]; exact Runs.bind h hf
theorem mono (h : Does test C j n Qr runs X i run p m P) (i' : ∀ a m', P a m' → P' a m') : Does test C j n Qr runs X i run p m P' := Runs.mono h i'
theorem map {f : α → β} (h : Does test C j n Qr runs X i run p m fun a => S (f a)) : Does test C j n Qr runs X i run (f <$> p) m S :=
  h.bind (f := fun a => Pure.pure (f a)) fun _ _ => pure
theorem ite {c : Prop} [Decidable c] {q : Code₇ Γ α} (ha : c → Does test C j n Qr runs X i run p m P) (hb : ¬ c → Does test C j n Qr runs X i run q m P) :
    Does test C j n Qr runs X i run (if c then p else q) m P := by
  split; exacts [ha ‹c›, hb ‹¬ c›]
theorem op (eff : Effects test C j n Qr runs X) {x : Op₇ Γ} (ok : Ok j m) (fits : Fits C j n Qr runs m (.act i run x)) :
    Does test C j n Qr runs X i run (op₇ x) m fun a m' => Ok j m' ∧ Effect j (.act i run x) m a m' := by
  unfold Does op₇; rw [via_call]; exact Runs.call eff ok fits
theorem each {k : ℕ} {f : Fin k → Code₇ Γ α} {F : Fin k → α → Mach Γ R → Prop} (grow : ∀ l a m m', F l a m → Frame m m' → F l a m')
    (hf : ∀ l m, Ok j m → Does test C j n Qr runs X i run (f l) m fun a m' => Ok j m' ∧ Frame m m' ∧ F l a m') (ok : Ok j m) :
    Does test C j n Qr runs X i run (each k f) m fun a m' => Ok j m' ∧ Frame m m' ∧ ∀ l, F l (a l) m' := by
  induction k generalizing m with
  | zero => exact pure ⟨ok, Frame.refl m, fun l => l.elim0⟩
  | succ k ih =>
    refine (hf 0 m ok).bind fun a m₁ h₁ => (ih (F := fun l => F l.succ) (fun l => grow l.succ) (fun l => hf l.succ) h₁.1).bind fun v m₂ h₂ => ?_
    exact pure ⟨h₂.1, Frame.trans h₁.2.1 h₂.2.1, Fin.cases (grow _ _ _ _ h₁.2.2 h₂.2.1) h₂.2.2⟩
variable (eff : Effects test C j n Qr runs X) (hi : i ∉ C) (ok : Ok j m)
include eff hi ok
theorem checks {k : ℕ} (l : Fin k → Party Γ.ρ) (x : Fin k → Item Γ.ρ) :
    Does test C j n Qr runs X i run (Common.each k fun a => op₇ (.check (l a) (x a))) m fun b m' => m' = m ∧ ∀ a, b a ↔ x a ∈ m.board.signed (l a) := by
  induction k with
  | zero => exact pure ⟨rfl, fun a => a.elim0⟩
  | succ k ih =>
    refine (op eff ok ⟨⟨hi, trivial⟩, fun _ _ _ _ _ e => by cases e⟩).bind fun a m₁ h₁ => ?_
    obtain ⟨-, rfl, h⟩ := h₁
    exact (ih (fun a => l a.succ) fun a => x a.succ).bind fun v m₂ h₂ => pure ⟨h₂.1, Fin.cases h h₂.2⟩
theorem read (z : Ora₇ Γ.ρ) : Does test C j n Qr runs X i run (op₇ (.ora z)) m fun a m' => Ok j m' ∧ Frame m m' ∧ m'.table z = some a :=
  op eff ok ⟨⟨hi, trivial⟩, fun _ _ _ _ _ e => by cases e⟩
theorem sign (x : Item Γ.ρ) : Does test C j n Qr runs X i run (op₇ (.sign x)) m fun _ m' => Ok j m' ∧ m' = signing m i x :=
  op eff ok ⟨⟨hi, trivial⟩, fun _ _ _ _ _ e => by cases e⟩
theorem expand (t : Trail Γ.ρ) : Does test C j n Qr runs X i run (expand t) m fun y m' => Ok j m' ∧ Frame m m' ∧
    m'.table (.salt (t.step 1) fun l => (t.step 2 l).bytes) = some (y.1, y.2.1) ∧ m'.table (.matrix y.2.1) = some y.2.2 :=
  (read eff hi ok _).bind fun _ _ h₁ => (read eff hi h₁.1 _).bind fun _ _ h₂ =>
    pure ⟨h₂.1, Frame.trans h₁.2.1 h₂.2.1, h₂.2.1.1 _ _ h₁.2.2, h₂.2.2⟩
end Does

/-! ## Views -/
variable (t : Trail Γ.ρ) (es : Entries Γ.ρ)
theorem step_append {s : ℕ} (h : s - 1 < t.length) : Trail.step (t ++ [es]) s = t.step s := by
  simp only [Trail.step, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem step_last : Trail.step (t ++ [es]) (t.length + 1) = es := by simp [Trail.step]
theorem step_take {k s : ℕ} (h : s - 1 < k) : Trail.step (t.take k) s = t.step s := by
  simp only [Trail.step, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

end Glaze.Game.RimeKeys.Plant.Order
