import RimeCapped.Proof.Any.End.Games
import RimeCapped.Proof.End.Swap
/-! # Any T of N: a uniform image that is drawn late is the target less the rest -/
noncomputable section
namespace RimeCapped.Any
open Classical Finset Function Common Row
open scoped ENNReal
variable {G : Sharing} (A : Mat) (shown : Key G) (img img' : Vec 6 Fq → Vec 6 Fq)

theorem Core.Record.aims_length {β γ : Type} {s : Core.Record G β γ} {n u aim x} (h : s.aims n u aim = some x) :
    x.2.2.1.mu.length = 64 := by
  simp only [Core.Record.aims, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, -, t, -, y, -, k, -, e, -, h⟩ := h
  split_ifs at h with c
  cases h
  exact c.1
/-- The key stays, and only inputs of 832 bytes are written. -/
def Sim.Stays (s s' : Sim.State G) : Prop := s'.key = s.key ∧ ∀ y, s'.written y = s.written y ∨ y.length = 832
theorem Sim.answer_stays {c : Core.Call G} (hc : ∀ rest, c ≠ .deal rest) (s : Sim.State G) :
    Leaves (fun r => Sim.Stays s r.2) (Sim.answer A shown img c s) := by
  have same : Sim.Stays s s := ⟨rfl, fun _ => .inl rfl⟩
  cases c with
  | hash y => exact leaves_map _ fun _ => same
  | deal rest => exact (hc rest rfl).elim
  | books => exact leaves_map _ fun _ => same
  | slot => exact leaves_map _ fun _ => same
  | close ℓ => exact leaves_map _ fun _ => same
  | draw i ℓ join =>
    simp only [Sim.answer]
    refine leaves_elim _ same fun key => leaves_any _ fun b => ?_
    split_ifs
    · exact same
    · refine leaves_any _ fun keys => leaves_any _ fun coins => ?_
      split_ifs
      · refine leaves_any _ fun o => leaves_any _ fun v => leaves_any _ fun x => leaves_any _ fun k => ?_
        show Sim.Stays s (Option.elim _ _ _ : _ × _).2
        cases k.join <;> exact same
      · refine leaves_any _ fun x => leaves_any _ fun k => ?_
        show Sim.Stays s (Option.elim _ _ _ : _ × _).2
        cases k.join <;> exact same
  | refine n how =>
    simp only [Sim.answer]
    exact leaves_elim _ same fun u => leaves_elim _ same fun x => leaves_any _ fun r => same
  | reveal n aim =>
    simp only [Sim.answer]
    refine leaves_elim _ same fun u => leaves_elim _ same fun v => leaves_seq (X := Sim.Stays s) ?_ fun _ h => h
    rcases h : s.log.aims n u aim with _ | ⟨m, t, x, e⟩
    · exact same
    · have hx : x.mu.length = 64 := Core.Record.aims_length h
      have last (y : Bytes) (hy : y.length = 832) (z : Bytes) :
          (t.val.o.elim s.written fun o => update s.written y (some o)) z = s.written z ∨ z.length = 832 := by
        cases t.val.o with
        | none => exact .inl rfl
        | some o =>
          by_cases e : z = y
          · exact .inr (e ▸ hy)
          · exact .inl (update_of_ne e _ _)
      simp only [Option.elim_some]
      split_ifs
      · exact ⟨rfl, last _ (by rw [List.length_append, hx, length_w1Encode])⟩
      · exact leaves_any _ fun _ => leaves_any _ fun _ => ⟨rfl, last _ (by rw [List.length_append, hx, length_w1Encode])⟩
  | flag n =>
    show Sim.Stays s (Option.elim _ _ _ : _ × _).2
    cases s.log.member n .shown <;> exact same
  | respond n =>
    simp only [Sim.answer]
    refine leaves_elim _ same fun x => leaves_any _ fun z => ?_
    show Sim.Stays s (ite _ _ _)
    split_ifs <;> exact same
/-- What one answer of the simulator does to the key and to the written values. -/
def Sim.Moves (s s' : Sim.State G) : Prop :=
  (s'.key = s.key ∨ s.key = none ∧ ∃ rest, s'.key = some (img rest, img rest + rest)) ∧
  ∀ y, s'.written y = s.written y ∨ y.length = 832
theorem Sim.answer_moves (c : Core.Call G) (s : Sim.State G) :
    Leaves (fun r => Sim.Moves img s r.2) (Sim.answer A shown img c s) := by
  by_cases hc : ∀ rest, c ≠ .deal rest
  · exact leaves_imp (Sim.answer_stays A shown img hc s) fun r h => ⟨.inl h.1, h.2⟩
  · obtain ⟨rest, rfl⟩ : ∃ rest, c = .deal rest := by simpa using hc
    show Sim.Moves img s (ite _ _ _ : _ × _).2
    split_ifs with h
    · exact ⟨.inl rfl, fun _ => .inl rfl⟩
    · exact ⟨.inr ⟨by simpa using h, rest, rfl⟩, fun y => .inl rfl⟩

theorem Sim.answer_img {c : Core.Call G} {s : Sim.State G} (h : s.key.isSome ∨ ∀ rest, c ≠ .deal rest) :
    Sim.answer A shown img c s = Sim.answer A shown img' c s := by
  cases c with
  | deal rest =>
    have : s.key.isSome := h.resolve_right fun n => n rest rfl
    simp only [Sim.answer, this, if_true]
  | _ => rfl
/-- After the deal the map to the image is not read. -/
theorem Sim.serve_img {α : Type} (p : Prog (Core.Call G) Core.Call.Reply α) {s : Sim.State G} (hs : s.key.isSome) :
    p.serve (Sim.answer A shown img) s = p.serve (Sim.answer A shown img') s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b hs)
  | ask c k ih =>
    show Sim.answer A shown img c s >>= _ = Sim.answer A shown img' c s >>= _
    rw [← Sim.answer_img A shown img img' (.inl hs)]
    refine seq_congr_leaves (Sim.answer_moves A shown img c s) fun r hr => ih r.1 ?_
    rcases hr.1 with e | ⟨-, rest, e⟩ <;> rw [e]
    · exact hs
    · rfl
theorem Sim.serve_swap {α : Type} (p : Prog (Core.Call G) Core.Call.Reply α) {s : Sim.State G} (hs : s.key = none) :
    (sample (unif (Vec 6 Fq)) >>= fun t => p.serve (Sim.answer A shown fun _ => t) s).Same
      (sample (unif (Vec 6 Fq)) >>= fun t => p.serve (Sim.answer A shown (t - ·)) s) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw l k ih =>
    exact (Prog.Same.sample_swap _ l fun t b => (k b).serve (Sim.answer A shown fun _ => t) s).trans
      ((Prog.Same.right _ fun b => ih b hs).trans
        (Prog.Same.sample_swap _ l fun t b => (k b).serve (Sim.answer A shown (t - ·)) s).symm)
  | ask c k ih =>
    by_cases hc : ∀ rest, c ≠ .deal rest
    · have e (g : Vec 6 Fq → Vec 6 Fq → Vec 6 Fq) : (fun t => (Prog.ask c k).serve (Sim.answer A shown (g t)) s) =
          fun t => Sim.answer A shown id c s >>= fun r => (k r.1).serve (Sim.answer A shown (g t)) r.2 :=
        funext fun t => by rw [← Sim.answer_img A shown (g t) id (.inr hc)]; rfl
      rw [e fun t _ => t, e fun t => (t - ·)]
      have c1 (g : Vec 6 Fq → Vec 6 Fq → Vec 6 Fq) := Prog.Same.sample_comm (unif (Vec 6 Fq)) (Sim.answer A shown id c s)
        fun t r => (k r.1).serve (Sim.answer A shown (g t)) r.2
      exact (c1 fun t _ => t).trans ((same_leaves (Sim.answer_stays A shown id hc s) fun r hr => ih r.1 (hr.1.trans hs)).trans
        (c1 fun t => (t - ·)).symm)
    · obtain ⟨rest, rfl⟩ : ∃ rest, c = .deal rest := by simpa using hc
      let F (v : Vec 6 Fq) := (k (some v)).serve (Sim.answer A shown id) { s with key := some (v, v + rest) }
      have e (g : Vec 6 Fq → Vec 6 Fq → Vec 6 Fq) : (fun t => (Prog.ask (.deal rest) k).serve (Sim.answer A shown (g t)) s) =
          fun t => F (g t rest) := funext fun t => by
        show Sim.answer A shown (g t) (.deal rest) s >>= _ = _
        simp only [Sim.answer, hs, Option.isSome_none, Bool.false_eq_true, if_false, pure_bind]
        exact Sim.serve_img A shown _ _ _ rfl
      rw [e fun t _ => t, e fun t => (t - ·)]
      exact (Prog.Same.sample_unif_equiv (Equiv.subRight rest) F).symm
/-- A uniform image, or a uniform target less the sum of the other images. -/
theorem Sim.ends_swap (a : Rho × Mat) (E : Sim.State G → Bytes → Bytes → Prop) (B : Core.Player G) :
    (sample (unif (Vec 6 Fq)) >>= fun t => Sim.ends a shown (fun _ => t) E B).Same
      (sample (unif (Vec 6 Fq)) >>= fun t => Sim.ends a shown (t - ·) E B) := by
  have := (Sim.serve_swap a.2 shown B (s := ⟨none, .empty, fun _ => none, [], false⟩) rfl).left fun r =>
    r.2.key.elim (pure False) fun key => (¬ r.2.lost ∧ ·) <$> forged (Sim.read r.2) (.of a key.2) r.1 (E r.2)
  simp only [bind_assoc] at this
  exact this
/-- At the end the key is the target, and only inputs of 832 bytes were written. -/
theorem Sim.serve_leaves (t : Vec 6 Fq) (B : Core.Player G) : Leaves (fun r => (∀ key ∈ r.2.key, key.2 = t) ∧
    ∀ y, y.length ≠ 832 → r.2.written y = none) (Sim.serve A shown (t - ·) B) := by
  refine leaves_serve (I := fun s : Sim.State G => (∀ key ∈ s.key, key.2 = t) ∧ ∀ y, y.length ≠ 832 → s.written y = none)
    (fun c s hs => leaves_imp (Sim.answer_moves A shown _ c s) fun r hr => ⟨fun key hk => ?_, fun y hy => ?_⟩) B
    (s := ⟨none, .empty, fun _ => none, [], false⟩) ⟨by simp, fun _ _ => rfl⟩
  · rcases hr.1 with e | ⟨-, rest, e⟩ <;> rw [e] at hk
    · exact hs.1 key hk
    · obtain rfl := Option.some.inj hk
      exact sub_add_cancel _ _
  · rw [(hr.2 y).resolve_right hy]; exact hs.2 y hy
end RimeCapped.Any
