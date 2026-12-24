import Glaze.Finer.Game.Proof.Generated.PlantAgreesGood
import Glaze.Finer.Game.Proof.Generated.PlantAgreesEffects
-- A copy of `Glaze.Game.Proof.Generated.PlantAgreesRules` for cells of 11 bits and more signers.
/-! # Calls in order: rules for runs over the machine with the flag -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ} {α β : Type} {m m' : Mach Γ R}

theorem flagged (p : Prog (Inner Γ) Inner.Ans α) (u : Mach Γ R × Prop) (hb : u.2) :
    Leaves (fun r => r.2.2) (p.serve (watch test C n Qr R₀ X) u) :=
  lv_keeps (I := fun u : Mach Γ R × Prop => u.2) (fun _ _ hu => lv_map (lv_all _ fun _ => Or.inl hu)) p hb
namespace Runs
variable {p : Prog (Inner Γ) Inner.Ans α} {P P' : α → Mach Γ R → Prop} {S : β → Mach Γ R → Prop}
theorem pure {a : α} (h : P a m) : Runs test C n Qr R₀ X (pure a) m P := Or.inr h
theorem bind {f : α → Prog (Inner Γ) Inner.Ans β} (h : Runs test C n Qr R₀ X p m P) (hf : ∀ a m', P a m' → Runs test C n Qr R₀ X (f a) m' S) : Runs test C n Qr R₀ X (p >>= f) m S := by
  unfold Runs; rw [serve_seq]
  refine lv_bind h fun r hr => ?_
  by_cases b : r.2.2
  · exact lv_mono (flagged _ _ b) fun _ => Or.inl
  · have e : r.2 = (r.2.1, False) := Prod.ext rfl (propext ⟨b, False.elim⟩)
    rw [e]; exact hf _ _ (hr.resolve_left b)
theorem mono (h : Runs test C n Qr R₀ X p m P) (i : ∀ a m', P a m' → P' a m') : Runs test C n Qr R₀ X p m P' := lv_mono h fun _ => Or.imp_right (i _ _)
theorem map {f : α → β} (h : Runs test C n Qr R₀ X p m fun a => S (f a)) : Runs test C n Qr R₀ X (f <$> p) m S := h.bind (f := fun a => Pure.pure (f a)) fun _ _ => pure
theorem leaves {L : α → Prop} (h : Leaves L p) (m : Mach Γ R) : Runs test C n Qr R₀ X p m fun a _ => L a := lv_mono (lv_serve h _ _) fun _ => Or.inr
theorem call (eff : Effects test C n Qr R₀ X) {y : Inner Γ} (ok : Ok C m) (fits : Fits C n Qr R₀ m y) :
    Runs test C n Qr R₀ X (call y) m fun a m' => Ok C m' ∧ Effect C y m a m' := by
  unfold Runs; rw [serve_call]
  refine lv_map (lv_mono ((eff y m).1 ok.1 fits) fun r hr => ?_)
  by_cases s : Sound C r.2
  exacts [.inr ⟨⟨hr.1, s⟩, hr.2⟩, .inl (.inr fun c => c.elim hr.1 s)]
end Runs

variable (test C n Qr R₀ X) in
/-- The same for the code of party `i` in one run. -/
def Does (i : Party Γ.ρ) (run : ℕ) (p : Code₅ Γ α) (m : Mach Γ R) (Post : α → Mach Γ R → Prop) : Prop :=
  Runs test C n Qr R₀ X (p.via fun o => call (R := Inner.Ans) (.act i run o)) m Post
variable {i : Party Γ.ρ} {run : ℕ}
namespace Does
variable {p : Code₅ Γ α} {P P' : α → Mach Γ R → Prop} {S : β → Mach Γ R → Prop}
theorem pure {a : α} (h : P a m) : Does test C n Qr R₀ X i run (pure a) m P := Runs.pure h
theorem bind {f : α → Code₅ Γ β} (h : Does test C n Qr R₀ X i run p m P) (hf : ∀ a m', P a m' → Does test C n Qr R₀ X i run (f a) m' S) : Does test C n Qr R₀ X i run (p >>= f) m S := by
  unfold Does; rw [via_bind]; exact Runs.bind h hf
theorem mono (h : Does test C n Qr R₀ X i run p m P) (i' : ∀ a m', P a m' → P' a m') : Does test C n Qr R₀ X i run p m P' := Runs.mono h i'
theorem map {f : α → β} (h : Does test C n Qr R₀ X i run p m fun a => S (f a)) : Does test C n Qr R₀ X i run (f <$> p) m S := h.bind (f := fun a => Pure.pure (f a)) fun _ _ => pure
theorem leaves {L : α → Prop} (h : Leaves L p) (m : Mach Γ R) : Does test C n Qr R₀ X i run p m fun a _ => L a := Runs.leaves (lv_via h _) m
theorem ite {c : Prop} [Decidable c] {q : Code₅ Γ α} (ha : c → Does test C n Qr R₀ X i run p m P) (hb : ¬ c → Does test C n Qr R₀ X i run q m P) : Does test C n Qr R₀ X i run (if c then p else q) m P := by
  split; exacts [ha ‹_›, hb ‹_›]
theorem op (eff : Effects test C n Qr R₀ X) {x : Op₅ Γ} (ok : Ok C m) (fits : Fits C n Qr R₀ m (.act i run x)) :
    Does test C n Qr R₀ X i run (op₅ x) m fun a m' => Ok C m' ∧ Effect C (.act i run x) m a m' := by
  unfold Does op₅; rw [via_call]; exact Runs.call eff ok fits
theorem each {k : ℕ} {f : Fin k → Code₅ Γ α} {F : Fin k → α → Mach Γ R → Prop} (grow : ∀ j a m m', F j a m → Frame m m' → F j a m')
    (hf : ∀ j m, Ok C m → Does test C n Qr R₀ X i run (f j) m fun a m' => Ok C m' ∧ Frame m m' ∧ F j a m') (ok : Ok C m) :
    Does test C n Qr R₀ X i run (each k f) m fun a m' => Ok C m' ∧ Frame m m' ∧ ∀ j, F j (a j) m' := by
  induction k generalizing m with
  | zero => exact pure ⟨ok, Frame.refl m, fun j => j.elim0⟩
  | succ k ih =>
    refine (hf 0 m ok).bind fun a m₁ h₁ => (ih (F := fun j => F j.succ) (fun j => grow j.succ) (fun j => hf j.succ) h₁.1).bind fun v m₂ h₂ => ?_
    exact pure ⟨h₂.1, Frame.trans h₁.2.1 h₂.2.1, Fin.cases (grow _ _ _ _ h₁.2.2 h₂.2.1) h₂.2.2⟩
variable (eff : Effects test C n Qr R₀ X) (hi : i ∉ C) (ok : Ok C m)
include eff hi ok
theorem checks {k : ℕ} (l : Fin k → Party Γ.ρ) (x : Fin k → Item Γ.ρ) :
    Does test C n Qr R₀ X i run (Common.each k fun j => op₅ (.check (l j) (x j))) m fun a m' => m' = m ∧ ∀ j, a j ↔ x j ∈ m.board.signed (l j) := by
  induction k with
  | zero => exact pure ⟨rfl, fun j => j.elim0⟩
  | succ k ih =>
    refine (op eff ok ⟨⟨hi, trivial⟩, fun _ _ _ _ _ e => by cases e⟩).bind fun a m₁ h₁ => ?_
    obtain ⟨-, rfl, h⟩ := h₁
    exact (ih (fun j => l j.succ) fun j => x j.succ).bind fun v m₂ h₂ => pure ⟨h₂.1, Fin.cases h h₂.2⟩
theorem read {z : Ora₅ Γ.ρ} (hz : z matches .coin .. | .salt .. | .matrix _ | .commit ..) :
    Does test C n Qr R₀ X i run (op₅ (.ora z)) m fun a m' => Ok C m' ∧ Frame m m' ∧ m'.table z = some a := op eff ok ⟨⟨hi, hz⟩, fun _ _ _ _ _ e => by cases e⟩
theorem post (t : Trail Γ.ρ) (b : Body Γ.ρ) : Does test C n Qr R₀ X i run (post t b) m fun r m' =>
    r = (.signed (.inl (t, b)), some { trail := t, own := b }) ∧ Ok C m' ∧ m' = signing m i (.inl (t, b)) :=
  (op eff ok ⟨⟨hi, trivial⟩, fun _ _ _ _ _ e => by cases e⟩).bind fun _ _ h => pure ⟨rfl, h⟩
theorem expand (t : Trail Γ.ρ) : Does test C n Qr R₀ X i run (expand t) m fun y m' => Ok C m' ∧ Frame m m' ∧
    m'.table (.salt (t.step 1) fun l => (t.step 4 l).bytes) = some (y.1, y.2.1) ∧ m'.table (.matrix y.2.1) = some y.2.2 :=
  (read eff hi ok rfl).bind fun _ _ h₁ => (read eff hi h₁.1 rfl).bind fun _ _ h₂ =>
    pure ⟨h₂.1, Frame.trans h₁.2.1 h₂.2.1, h₂.2.1.1 _ _ h₁.2.2, h₂.2.2⟩
end Does

/-! ## Views -/
section
variable (t : Trail Γ.ρ) (es : Entries Γ.ρ)
theorem step_append {s : ℕ} (h : s - 1 < t.length) : Trail.step (t ++ [es]) s = t.step s := by
  simp only [Trail.step, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem step_last : Trail.step (t ++ [es]) (t.length + 1) = es := by simp [Trail.step]
theorem step_take {k s : ℕ} (h : s - 1 < k) : Trail.step (t.take k) s = t.step s := by
  simp only [Trail.step, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
variable {t es} in
theorem Endorsed.append {signed : Party Γ.ρ → Set (Item Γ.ρ)} (h : Endorsed signed t) (a : ∀ l, .inl (t, es l) ∈ signed l) :
    Endorsed signed (t ++ [es]) := fun s hs l => by
  rcases (show s < t.length ∨ s = t.length by simp at hs; omega) with lt | rfl
  · rw [List.take_append_of_le_length lt.le, step_append _ _ (by simpa using lt)]; exact h s lt l
  · rw [List.take_left', step_last]; exacts [a l, rfl]
end
namespace Good
variable {w : Log (scheme₅ Γ test)} {st : Party Γ.ρ → ℕ → Option (Run Γ.ρ)} {t : Trail Γ.ρ} {l : Party Γ.ρ}
  (h : Good C w st m) (e : Endorsed m.board.signed t) (hl : l ∉ C)
include h e hl
theorem at₁ (len : 1 < t.length) : m.owner (t.step 1, l) ≠ none := by
  obtain ⟨run, o, -⟩ := h.said l hl _ _ (e 1 len l) (by rw [← List.length_pos_iff, List.length_take]; omega)
  rw [step_take _ (by omega)] at o; simp [o]
theorem at₂ (len : 2 < t.length) : ∃ s, m.got (t.step 1, l) = some s ∧
    ∀ U : PieceSet Γ.ρ, l ∉ U.1 → ∃ x, s U = some x ∧ m.table (.digest (t.step 1) U x) = some ((t.step 3 l).digests U) := by
  have := h.said₂ l hl _ _ (e 2 len l) (by rw [List.length_take]; omega)
  rwa [step_take _ (by omega)] at this
theorem at₃ (len : 3 < t.length) : ∃ s, m.opened (t.step 1) l = some ((t.step 4 l).bytes, s) := by
  have := h.said₃ l hl _ _ (e 3 len l) (by rw [List.length_take]; omega)
  rwa [step_take _ (by omega)] at this
theorem at₄ (len : 4 < t.length) : m.made (t.step 1, l) = some (t.take 4, (t.step 5 l).digest) := by
  have := h.said₄ l hl _ _ (e 4 len l) (by rw [List.length_take]; omega)
  rwa [step_take _ (by omega)] at this
theorem at₅ (len : 5 < t.length) : ∀ x ∈ m.echo (t.step 1), x.1 = t.take 5 := fun x hx => by
  obtain ⟨a, b, c⟩ := h.echo _ x hx
  obtain ⟨_, s⟩ := c l hl
  exact h.once l hl _ _ _ _ s (e 5 len l) a (by rw [List.length_take]; omega) (by rw [b, step_take _ (by omega)])
theorem at₆ (len : 6 < t.length) : m.shown (t.step 1, l) = some (t.step 7 l).part := by
  have := h.said₆ l hl _ _ (e 6 len l) (by rw [List.length_take]; omega)
  rwa [step_take _ (by omega)] at this
end Good

end Glaze.Game.Generated.Plant.Order
