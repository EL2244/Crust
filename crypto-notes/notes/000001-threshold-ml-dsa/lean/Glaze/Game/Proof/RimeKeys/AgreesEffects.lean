import Glaze.Game.Proof.RimeKeys.AgreesDefs
/-! # Calls in order: what each call does -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Order (lv_bind lv_all lv_seq lv_map lv_mono lv_pure lv_ite lv_keeps)
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ} {X : Fin R → Made Γ.ρ}
  {m m' m'' : Mach Γ R} {e : Extra Γ} {i : Party Γ.ρ} {run : ℕ}

attribute [local irreducible] samples piece

theorem Frame.refl (m : Mach Γ R) : Frame m m := ⟨fun _ _ h => h, _, _, _, _, rfl, rfl⟩
theorem Frame.trans (a : Frame m m') (b : Frame m' m'') : Frame m m'' := by
  obtain ⟨t, T, B, c, s, hb, rfl⟩ := a
  obtain ⟨t', T', B', c', s', hb', rfl⟩ := b
  exact ⟨fun z a h => t' z a (t z a h), T', B', c', s', hb'.trans hb, rfl⟩
theorem Frame.stop (a : Frame m m') : m'.stop = m.stop := by obtain ⟨-, T, B, c, s, -, rfl⟩ := a; rfl
theorem Frame.signed (a : Frame m m') : m'.board.signed = m.board.signed := by obtain ⟨-, _, _, _, _, e, rfl⟩ := a; exact e
theorem Still.refl (m : Mach Γ R) : Still m m := ⟨.refl m, rfl⟩
theorem Still.trans (a : Still m m') (b : Still m' m'') : Still m m'' := ⟨a.1.trans b.1, b.2.trans a.2⟩
theorem halt_eq {A : Prop} (h : A) : m.halt (¬ A) = m := by
  have e : (m.stop ∨ ¬ A) = m.stop := propext ⟨fun o => o.resolve_right (not_not.2 h), .inl⟩
  unfold Mach.halt; rw [e]
theorem Still.states (a : Still m m') (s) : Still m { m' with states := s } := a.trans ⟨⟨fun _ _ h => h, _, _, _, _, rfl, rfl⟩, rfl⟩

/-! ## Reads and resources -/
theorem read_spec (m : Mach Γ R) (z : Ora₇ Γ.ρ) : Leaves (fun r => Frame m r.2 ∧ r.2.table z = some r.1) (m.read z) := by
  unfold Mach.read
  rcases e : m.table z with _ | a
  · refine lv_map fun a => ⟨⟨fun y b h => ?_, _, _, _, _, rfl, rfl⟩, update_self z (some a) m.table⟩
    have : y ≠ z := fun c => by subst c; simp [e] at h
    exact (update_of_ne this (some a) m.table).trans h
  · exact ⟨.refl m, e⟩
theorem board_signed {Q : Type} {V : Q → Type} (bad c) (x : Ask₇ Γ) (z : Board Γ) (h : ∀ y, x ≠ .sign y) :
    Leaves (fun r => r.2.signed = z.signed) (board (Q := Q) (R := V) bad c x z) := by
  cases x with
  | sign y => exact (h y rfl).elim
  | check l y => exact rfl
  | key v l => cases c; exacts [rfl, lv_map (lv_all _ fun _ => rfl)]
  | coins y a => exact lv_ite (fun _ => lv_map (lv_all _ fun _ => rfl)) fun _ => lv_map (lv_all _ fun _ => rfl)
theorem ask_still (m : Mach Γ R) (c) (x : Ask₇ Γ) (h : ∀ y, x ≠ .sign y) : Leaves (fun r => Still m r.2) (m.ask C c x) :=
  lv_map (lv_mono (board_signed _ c x _ h) fun _ e => ⟨⟨fun _ _ a => a, _, _, _, _, e, rfl⟩, rfl⟩)
theorem keys_still (m : Mach Γ R) (i salt) : Leaves (fun r => Still m r.2) (keysAt C i salt m) :=
  lv_keeps (I := Still m) (fun _ s a => lv_mono (ask_still s _ (.key salt _) nofun) fun _ b => a.trans b) _ (.refl m)
theorem step_still (m : Mach Γ R) (i run x y z) : Leaves (fun r => Still m r.2) (m.stepOn C i run x y z) := by
  refine lv_keeps (I := Still m) (fun c s a => ?_) _ (.refl m)
  rcases c with c | c
  · exact lv_map (lv_all _ fun _ => a)
  · exact lv_mono (ask_still s (some i) (.coins x c) nofun) fun _ b => a.trans b
theorem read_stop (z) (h : m.stop) : Leaves (fun r => r.2.stop) (m.read z) := lv_mono (read_spec m z) fun _ a => a.1.stop ▸ h
theorem numbering_one (v c) (m : Mach Γ R) : numbering j 1 X v c m = pure (numberAt j v c m) := by
  unfold numbering numberAt
  split
  · simp
  · rfl
theorem numberAt_stop (v c) (m : Mach Γ R) : (numberAt j v c m).stop = m.stop := by unfold numberAt; split <;> rfl
theorem after_stop (y : Inner Γ) (a : y.Ans) (m : Mach Γ R) : (m.after y a).stop = m.stop := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> try rfl
  cases a <;> rfl
theorem before_stop (y : Inner Γ) (m : Mach Γ R) : (m.before j y).stop = m.stop := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> try rfl
  show (if _ then _ else _ : Mach Γ R).stop = _; split <;> rfl

/-! ## The operations at level 1 -/
theorem answer_coin (v) : answer test C j 1 X (.act i run (.coin v)) m =
    pure (m.coin (i, run), if i = j then numberAt j v (m.coin (i, run)) m else m) := by
  by_cases h : i = j <;> simp [answer, numbering_one, h]
theorem answer_open (t) : answer test C j 1 X (.act i run (.open t)) m = pure (m.op (i, run), m) := by simp [answer]
theorem answer_session (x y) : answer test C j 1 X (.act i run (.session x y)) m = (m.states (i, x, process run)).elim (pure (none, m)) fun z =>
    (fun r => (some r.1.1.1, { r.2 with states := update r.2.states (i, x, process run) (some r.1.2) })) <$> m.stepOn C i run x y z := by
  simp [answer]
theorem session_still (x y) : Leaves (fun r => Still m r.2) (answer test C j 1 X (.act i run (.session x y)) m) := by
  rw [answer_session]
  cases m.states (i, x, process run)
  · exact .refl m
  · exact lv_map (lv_mono (step_still m ..) fun _ a => a.states _)
theorem load_still (x) : Leaves (fun r => Still m r.2.1) (reply test C j X (.act i run (.load x)) (m, e)) := by
  rw [reply]
  cases (e.sealed (i, x)).bind (x.load test i)
  · exact .refl m
  · exact lv_map (lv_mono (keys_still m ..) fun _ a => a.states _)
theorem seeded_pos {v salt A} (h : ∃ rho, Found m v (salt, rho, A)) :
    seeded m v salt A = { m with seed := update m.seed v (salt, h.choose, A) } := dif_pos h
theorem seeded_neg {v salt A} (h : ¬ ∃ rho, Found m v (salt, rho, A)) : seeded m v salt A = m.halt True := dif_neg h
attribute [local irreducible] seeded
theorem seeded_stop {v salt A} (h : m.stop) : (seeded m v salt A).stop := by
  by_cases f : ∃ rho, Found m v (salt, rho, A)
  · rw [seeded_pos f]; exact h
  · rw [seeded_neg f]; exact .inl h
theorem hide_stop {t salt A} (h : (seeded m (t.step 1) salt A).stop) :
    Leaves (fun r => r.2.1.stop) (reply test C j X (.act i run (.hide t salt A)) (m, e)) := by
  rw [reply]
  refine lv_seq _ fun d => ?_
  cases piece test d
  · exact h
  · exact lv_seq _ fun _ => lv_map (read_stop _ h)
theorem reply_stop (y : Inner Γ) (h : m.stop) : Leaves (fun r => r.2.1.stop) (reply test C j X y (m, e)) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact lv_map (lv_map (lv_all _ fun _ => h))
  · exact lv_map (read_stop z h)
  · exact lv_map (lv_map (lv_all _ fun _ => h))
  cases x with
  | ora z => exact lv_map (read_stop z h)
  | sign x => exact lv_map (lv_map (lv_all _ fun _ => h))
  | check l x => exact lv_map (lv_map (lv_all _ fun _ => h))
  | toss => exact lv_seq _ fun _ => lv_map (read_stop _ h)
  | coin v =>
    refine lv_map ?_
    rw [answer_coin]; refine lv_pure ?_
    dsimp only; split; exacts [by rwa [numberAt_stop], h]
  | hide t salt A => exact hide_stop (seeded_stop h)
  | «open» t => refine lv_map ?_; rw [answer_open]; exact h
  | keep x => refine lv_pure ?_; split <;> exact h
  | load x => exact lv_mono (load_still x) fun _ a => a.1.stop ▸ h
  | session x y => exact lv_map (lv_mono (session_still x y) fun _ a => a.1.stop ▸ h)

/-! ## All calls -/
theorem effects : Effects test C j n Qr runs X := fun y m e => by
  refine ⟨fun go fits => ?_, fun bad => lv_map ?_⟩
  · have fin {m₁ : Mach Γ R} (f : Frame m m₁) : ¬ m₁.stop := by rwa [f.stop]
    rw [plain, halt_eq fits.1]
    refine lv_map ?_
    simp only [after_stop]
    rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
    · exact lv_map (lv_map (lv_all _ fun _ => ⟨go, .refl m⟩))
    · exact lv_map (lv_mono (read_spec m z) fun r hr => ⟨fin hr.1, hr⟩)
    · by_cases s : ∃ u, x = .sign u
      · obtain ⟨u, rfl⟩ := s
        cases c; exacts [⟨go, .refl m⟩, ⟨go, rfl⟩]
      · refine lv_map (lv_mono (ask_still m c x fun u e => s ⟨u, e⟩) fun r hr => ⟨fin hr.1, ?_⟩)
        cases c <;> cases x <;> first | exact hr | exact (s ⟨_, rfl⟩).elim
    cases x with
    | ora z => exact lv_map (lv_mono (read_spec m z) fun r hr => ⟨fin hr.1, hr⟩)
    | sign u => exact ⟨go, rfl⟩
    | check l u => exact ⟨go, rfl, Iff.rfl⟩
    | toss =>
      refine lv_seq _ fun c => lv_map (lv_mono (read_spec _ _) fun r hr => ⟨by rw [hr.1.stop]; exact go, r.2, .trans ?_ hr.1, rfl⟩)
      exact ⟨fun _ _ h => h, _, _, _, _, rfl, rfl⟩
    | coin v =>
      refine lv_map ?_
      rw [show m.before j _ = m from rfl, answer_coin]
      refine ⟨?_, rfl⟩
      dsimp only; split; exacts [by rwa [numberAt_stop], go]
    | hide t salt A =>
      have h := fits.2 i run t salt A rfl
      rw [show m.before j _ = m from rfl, reply, seeded_pos h]
      refine lv_seq _ fun d => ?_
      cases piece test d
      · exact ⟨go, _, h.choose_spec, .inl ⟨rfl, rfl⟩⟩
      · exact lv_seq _ fun op => lv_map (lv_mono (read_spec _ _) fun r hr =>
          ⟨by rw [hr.1.stop]; exact go, _, h.choose_spec, .inr ⟨_, op, r.1, r.2, rfl, hr.1, hr.2, rfl⟩⟩)
    | «open» t =>
      refine lv_map ?_
      rw [answer_open]
      refine ⟨by rwa [before_stop], ?_, rfl⟩
      show (Mach.before j m (.act i run (.open t))).op _ = _
      simp only [Mach.before]; split <;> rfl
    | keep x =>
      refine lv_pure ?_
      split
      exacts [⟨go, .inl ⟨id, rfl⟩⟩, ⟨go, .inr rfl⟩]
    | load x => exact lv_mono (load_still x) fun r hr => ⟨fin hr.1, _, hr, rfl⟩
    | session x y => exact lv_map (lv_mono (session_still x y) fun r hr => ⟨fin hr.1, _, hr, rfl⟩)
  · simp only [after_stop]
    by_cases s : m.stop ∨ ¬ m.Allows C j n Qr runs y
    · refine reply_stop y ?_; rwa [before_stop]
    · have a := not_not.1 (not_or.1 s).2
      obtain ⟨i, run, t, salt, A, rfl, h⟩ : ∃ i run t salt A, y = .act i run (.hide t salt A) ∧ ¬ ∃ rho, Found m (t.step 1) (salt, rho, A) := by
        by_contra c
        refine bad.elim (not_or.1 s).1 fun f => f ⟨a, fun i run t salt A e => ?_⟩
        by_contra d; exact c ⟨i, run, t, salt, A, e, d⟩
      rw [halt_eq a, show m.before j _ = m from rfl]
      exact hide_stop (by rw [seeded_neg h]; exact .inr trivial)

end Glaze.Game.RimeKeys.Plant.Order
