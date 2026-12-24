import Refine.GraupelReshare.Proof.GameHost
/-! # What the relay's record keeps -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
open Refine.Graupel.Deployment (next_frame next_file next_other)
variable {D} {w w' : D.Record} {s : Seat D.L} {r : ℕ}
/-- A step of run r at seat s leaves the rest of the record. -/
structure Leaves (w w' : D.Record) (s : Seat D.L) (r : ℕ) : Prop where
  pub : w'.pub = w.pub
  corrupt : ∀ j, w'.corrupt j ↔ w.corrupt j
  seats : ∀ j ≠ s, (w'.sign j.1).run j.2 = (w.sign j.1).run j.2 ∧ (w'.sign j.1).ready j.2 = (w.sign j.1).ready j.2 ∧
    (w'.sign j.1).file = (w.sign j.1).file ∧ w'.offered j = w.offered j ∧ w'.runs j = w.runs j
  others : ∀ q ≠ r, w.Dead s q → w'.Dead s q
theorem Leaves.refl : Leaves w w s r := ⟨rfl, fun _ => .rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => id⟩
theorem Leaves.commands (l) (h : Leaves { w with commands := l } w' s r) : Leaves w w' s r := ⟨h.pub, h.corrupt, h.seats, h.others⟩
theorem Leaves.put (x) : Leaves w (w.put s r x) s r :=
  ⟨rfl, fun _ => .rfl, fun j hj => ⟨rfl, rfl, rfl, rfl, update_of_ne hj ..⟩, fun q hq h =>
    ⟨h.1, by simp only [Record.put, update_self, update_of_ne hq]; exact h.2⟩⟩
theorem Leaves.signing (f : Refine.Graupel.Deployment.Record → Refine.Graupel.Deployment.Record)
    (h1 : (f (w.sign s.1)).corrupt = (w.sign s.1).corrupt) (h2 : (f (w.sign s.1)).file = (w.sign s.1).file)
    (h3 : ∀ j ≠ s.2, (f (w.sign s.1)).run j = (w.sign s.1).run j ∧ (f (w.sign s.1)).ready j = (w.sign s.1).ready j)
    (h4 : ∀ q ≠ r, (f (w.sign s.1)).run s.2 q = (w.sign s.1).run s.2 q) : Leaves w (w.signing s f) s r := by
  refine ⟨rfl, fun j => ?_, fun j hj => ?_, fun q hq h => ⟨?_, h.2⟩⟩
  · by_cases e : j.1 = s.1
    · simp only [Record.corrupt, Record.signing, e, update_self, h1]
    · simp only [Record.corrupt, Record.signing, update_of_ne e]
  · by_cases e : j.1 = s.1
    · have := h3 j.2 fun e' => hj (Prod.ext e e')
      simp only [Record.signing, e, update_self, this, h2, and_self]
    · simp only [Record.signing, update_of_ne e, and_self]
  · simp only [Record.signing, update_self, h4 q hq]; exact h.1
theorem Leaves.next (x y) : Leaves w (w.signing s (·.next s.2 r x y)) s r :=
  .signing _ (next_frame ..).1 (next_file ..) (next_frame ..).2.2 fun q hq => next_other _ _ _ _ _ q hq
theorem Leaves.dead (h : Leaves w w' s r) {j q} (hj : ¬ (j = s ∧ q = r)) (d : w.Dead j q) : w'.Dead j q := by
  by_cases e : j = s
  · exact e ▸ h.others q (fun e' => hj ⟨e, e'⟩) (e ▸ d)
  · obtain ⟨a, -, -, -, b⟩ := h.seats j e
    exact ⟨by rw [a]; exact d.1, by rw [b]; exact d.2⟩
theorem SeatRel.frame {W j m x st} (h : D.SeatRel W j m x w st) (f : Leaves w w' s r) (hj : j ≠ s) : D.SeatRel W j m x w' st := by
  obtain ⟨a, b, c, d, e⟩ := f.seats j hj
  have p := f.pub
  obtain ⟨pub, l, sg, off, rs⟩ := w'
  dsimp only at a b c d e p
  subst p
  exact ⟨h.seat, h.table, h.names, h.ek, h.keys, h.valid, h.matrix, h.loaded, h.offered.trans d.symm, c.trans h.file,
    by dsimp only; rw [a, b]; exact h.unheld, by dsimp only; rw [a, b]; exact h.held, by dsimp only; rw [e]; exact h.fresh,
    by dsimp only; rw [e, a]; exact h.either, by dsimp only; rw [e]; exact h.runs, by dsimp only; rw [e]; exact h.clash⟩
theorem SeatRel.dead {W m x st} (h : D.SeatRel W s m x w st) (hr : ¬ st r) : w.Dead s r := by
  refine ⟨?_, (h.fresh r hr).2.2⟩
  cases e : x.1.held with
  | none => exact ((h.unheld e).2.2.1 r).2
  | some u => exact ((h.held u e).2.2.2.1.fresh r hr).2.2

theorem act_refuse {x} (h : act w s r x = .refuse) :
    (∃ c, x = .inl c ∧ ¬ D.Capped (c :: w.commands)) ∨ x.isRight ∧ w.corrupt s := by
  unfold act at h
  rcases x with c | x <;> dsimp only at h
  · split_ifs at h
    exact .inl ⟨c, rfl, ‹_›⟩
  · by_cases hc : w.corrupt s
    · exact .inr ⟨rfl, hc⟩
    rw [if_neg hc] at h
    split at h <;> try split_ifs at h
    all_goals first | cases h | (rename_i q me round _ _; cases hh : some' (D.Due q me _ round) <;> rw [hh] at h <;> cases h)
theorem act_silent {x} (h : act w s r x = .silent w') : (∃ z, x = .inr z) ∧ ¬ w.corrupt s ∧ Leaves w w' s r ∧
    w'.commands = w.commands ∧ (w.Dead s r → w'.Dead s r) := by
  unfold act at h
  rcases x with c | x <;> dsimp only at h
  · split_ifs at h
  by_cases hc : w.corrupt s
  · rw [if_pos hc] at h; cases h
  rw [if_neg hc] at h
  refine ⟨⟨_, rfl⟩, hc, ?_⟩
  have put (e : w.runs s r ≠ none) : Leaves w (w.put s r none) s r ∧ (w.put s r none).commands = w.commands ∧
      (w.Dead s r → (w.put s r none).Dead s r) := ⟨.put _, rfl, fun d => (e d.2).elim⟩
  rcases x with y | _ | d <;> rcases e : w.runs s r with _ | ⟨q, me, round⟩ <;> rw [e] at h <;> dsimp only at h
  · split_ifs at h; cases h; exact ⟨.refl, rfl, id⟩
  · split_ifs at h
    · cases h; exact ⟨.refl, rfl, id⟩
    · cases hh : some' (D.Due q me y round) <;> rw [hh] at h <;> cases h
      exact put (by simp [e])
  · cases h
    cases hp : (w.sign s.1).run s.2 r
    · refine ⟨.signing _ rfl rfl (fun _ _ => ⟨rfl, rfl⟩) fun _ _ => rfl, rfl, fun d => ⟨?_, d.2⟩⟩
      simp only [Record.signing, update_self]; exact d.1
    all_goals refine ⟨?_, rfl, fun d => by rw [d.1] at hp; cases hp⟩
    all_goals first
      | exact .next _ _
      | exact .signing _ (next_frame ..).1 (next_file ..) (fun j hj => ⟨((next_frame ..).2.2 j hj).1.trans (update_of_ne hj ..),
          ((next_frame ..).2.2 j hj).2⟩) fun q hq => (next_other _ _ _ _ _ q hq).trans (by simp only [update_self, update_of_ne hq])
  · cases h; exact put (by simp [e])
  all_goals
    cases h
    exact ⟨⟨rfl, fun _ => .rfl, fun j hj => ⟨rfl, rfl, rfl, update_of_ne hj .., rfl⟩, fun _ _ => id⟩, rfl, id⟩
theorem act_forward {x y next} (h : act w s r x = .forward y next) :
    (∀ z, Leaves w (next z) s r ∧ (next z).commands = x.getLeft?.toList ++ w.commands) ∧
    ((∃ c, x = .inl c ∧ D.Capped (c :: w.commands) ∧ (y = .inl c ∨ y = .inl dummy ∧ ∀ z, w.Dead s r → (next z).Dead s r)) ∨
      ∃ b y', x = .inr (.bytes b) ∧ y = .inr y' ∧ ¬ w.corrupt s ∧ ¬ w.Dead s r) := by
  unfold act at h
  rcases x with c | x <;> dsimp only at h
  · split_ifs at h with h1 h2
    · cases h
      refine ⟨fun z => ?_, .inl ⟨c, rfl, h1, .inl rfl⟩⟩
      rcases z with z | z
      · dsimp only
        cases D.signed w.pub.1.pk s c
        exacts [⟨.commands _ .refl, rfl⟩, ⟨.commands _ (.next _ _), rfl⟩]
      · cases z
        all_goals first | exact ⟨.commands _ .refl, rfl⟩ | exact ⟨.commands _ (.put _), rfl⟩
    · cases h
      exact ⟨fun _ => ⟨.commands _ .refl, rfl⟩, .inl ⟨c, rfl, h1, .inr ⟨rfl, fun _ => id⟩⟩⟩
  by_cases hc : w.corrupt s
  · rw [if_pos hc] at h; cases h
  rw [if_neg hc] at h
  rcases x with b | _ | d <;> rcases e : w.runs s r with _ | ⟨q, me, round⟩ <;> rw [e] at h <;> dsimp only at h
  · split_ifs at h with h1
    cases h
    refine ⟨fun z => ?_, .inr ⟨b, _, rfl, rfl, hc, fun d => h1 (.inl d.1)⟩⟩
    cases z
    exacts [⟨.next _ _, rfl⟩, ⟨.refl, rfl⟩]
  · split_ifs at h
    cases hh : some' (D.Due q me b round) <;> rw [hh] at h <;> cases h
    refine ⟨fun z => ?_, .inr ⟨b, _, rfl, rfl, hc, fun d => by simp [d.2] at e⟩⟩
    dsimp only
    split <;> exact ⟨.put _, rfl⟩
  all_goals cases h
end Deployment
end Refine.GraupelReshare
