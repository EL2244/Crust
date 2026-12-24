import NunatakCores.Plain.Proof.Plan
/-! # Records on which `E_k` can no longer occur -/
noncomputable section
namespace NunatakCores.Plain.Store
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {ω : Widths} {Q k : ℕ} {s : Seen p}

/-- The attempt with number `k` has read all its items under its true challenge, or was spoiled. -/
def Whole (k : ℕ) (s : Seen p) : Prop := ∃ a, (s.tries a).number = some k ∧
  ((∃ c, (s.tries a).chal = some c ∧ s.All a (.read a c)) ∨ s.All a (.spoiled a))

/-- An item that was read, shown or spoiled keeps its state. -/
theorem hold_final {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {y : Item p} (h0 : s.hold y ≠ .unborn) (h1 : s.hold y ≠ .free)
    (h2 : ∀ a, s.hold y ≠ .held a) : (s.note x r).hold y = s.hold y := by
  have takes : ¬ s.Takes y := fun t => t.elim h1 fun ⟨a, e⟩ => h2 a e
  cases x with
  | arc | settle | release => rfl
  | nonce n => exact if_neg fun e : y = _ => h0 (by rw [e]; exact h.1)
  | early n => exact if_neg fun e : y = _ => h0 (by rw [e]; exact h)
  | block b v => exact if_neg fun e : y = _ => h0 (by rw [e]; exact h)
  | enter a π => exact if_neg fun e => takes (h.2.2 y e)
  | showNonce n => exact if_neg fun e : y = _ => takes (by rw [e]; exact h)
  | showBlock b => exact if_neg fun e : y = _ => takes (by rw [e]; exact h)
  | spoil a => exact if_neg fun e => h2 a (h.2 y e)
  | low a b c => exact if_neg fun e : y = _ => h2 a (by rw [e]; exact h.2)
  | resp a c => exact if_neg fun e : y = _ => h2 a (by rw [e]; exact h.2)
/-- An attempt that was entered and no longer holds all its items keeps its record. -/
theorem tries_final {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {a : Name} (h0 : (s.tries a).number ≠ none)
    (h1 : ¬ s.All a (.held a)) : (s.note x r).tries a = s.tries a := by
  cases x with
  | enter a' π => exact update_of_ne (fun e : a = a' => h0 (by rw [e]; exact h.1)) ..
  | settle a' msg ρ => exact update_of_ne (fun e : a = a' => h1 (by rw [e]; exact h.2.1)) ..
  | _ => rfl
/-- All items stay in a final state. -/
theorem all_final {x : Ask p} (h : s.Allows ω Q x) (r : x.Shows) {a : Name} {o : Hold} (h0 : (s.tries a).number ≠ none)
    (all : s.All a o) (o0 : o ≠ .unborn) (o1 : o ≠ .free) (o2 : ∀ a, o ≠ .held a) :
    (s.note x r).tries a = s.tries a ∧ (s.note x r).All a o := by
  have t := tries_final h r h0 fun e => o2 a ((all _ (.inl rfl)).symm.trans (e _ (.inl rfl)))
  refine ⟨t, fun y hy => ?_⟩
  rw [t] at hy
  have e := all y hy
  rw [hold_final h r (e ▸ o0) (e ▸ o1) fun a => e ▸ o2 a, e]

theorem Whole.note {x : Ask p} (w : Whole k s) (h : s.Allows ω Q x) (r : x.Shows) : Whole k (s.note x r) := by
  obtain ⟨a, n, ⟨c, e, all⟩ | all⟩ := w
  · obtain ⟨t, all'⟩ := all_final h r (by rw [n]; nofun) all nofun nofun nofun
    exact ⟨a, t ▸ n, .inl ⟨c, t ▸ e, all'⟩⟩
  · obtain ⟨t, all'⟩ := all_final h r (by rw [n]; nofun) all nofun nofun nofun
    exact ⟨a, t ▸ n, .inr all'⟩
theorem Whole.not_lost (wf : s.Wf ω Q) (w : Whole k s) : ¬ s.Lost k := by
  rintro ⟨a', y, n', hy, -, h1, h2⟩
  obtain ⟨a, n, w⟩ := w
  obtain rfl := wf.unique a a' k n n'
  rcases w with ⟨c, e, all⟩ | all
  · exact h2 c e (all y hy)
  · exact h1 (all y hy)
theorem Whole.onLost_zero {α : Type} (F : α × Seen p → ℝ≥0∞) (a : α) (wf : s.Wf ω Q) (w : Whole k s) : onLost k F (a, s) = 0 := by
  rw [onLost, ind_neg (w.not_lost wf), mul_zero]
theorem Whole.of_spoil {a : Name} (n : (s.tries a).number = some k) (r) : Whole k (s.note (.spoil a) r) :=
  ⟨a, n, .inr fun _ hy => if_pos hy⟩
theorem Whole.of_release {a : Name} (h : s.Allows ω Q (.release a)) (n : (s.tries a).number = some k) : Whole k s :=
  ⟨a, n, .inl h⟩
end NunatakCores.Plain.Store
