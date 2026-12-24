import RimeCapped.Proof.End.Games
import Common.Tools.Encoding
/-! # A uniform image that is drawn late is the target less the rest -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Row
open scoped ENNReal

section Leaves
variable {Q α β : Type} {R : Q → Type} {X : α → Prop} {Y : β → Prop}
theorem leaves_seq {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves X p) (hf : ∀ a, X a → Leaves Y (f a)) :
    Leaves Y (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_any (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves Y (f a)) : Leaves Y (p >>= f) :=
  leaves_seq (leaves_true p) fun a _ => hf a
theorem leaves_map (p : Prog Q R α) {f : α → β} (hf : ∀ a, Y (f a)) : Leaves Y (f <$> p) := leaves_any p hf
theorem leaves_elim (o : Option α) {x : Prog Q R β} {f : α → Prog Q R β} (hx : Leaves Y x) (hf : ∀ a, Leaves Y (f a)) :
    Leaves Y (o.elim x f) := by
  cases o
  · exact hx
  · exact hf _
theorem leaves_imp {X' : α → Prop} {p : Prog Q R α} (hp : Leaves X p) (h : ∀ a, X a → X' a) : Leaves X' p := by
  simpa using leaves_seq (f := pure) (Y := X') hp h
theorem seq_congr_leaves {p : Prog Q R α} {f f' : α → Prog Q R β} (hp : Leaves X p) (e : ∀ a, X a → f a = f' a) :
    p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (hp r))
theorem same_leaves {p : Prog Q R α} {f f' : α → Prog Q R β} (hp : Leaves X p) (e : ∀ a, X a → (f a).Same (f' a)) :
    (p >>= f).Same (p >>= f') := fun σ h s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves hp s r hr) σ h r.2
theorem leaves_serve {Q' σ : Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (hh : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_seq (hh x s hs) fun r hr => ih r.1 hr
end Leaves

variable {ρ : Row} (A : Mat) (img img' : Vec 6 Fq → Vec 6 Fq)
/-- What one answer of the simulator does to the key and to the written values. -/
def Sim.Moves (s s' : Sim.State ρ) : Prop :=
  (s'.key = s.key ∨ s.key = none ∧ ∃ rest, s'.key = some (img rest, img rest + rest)) ∧
  ∀ y, s'.written y = s.written y ∨ y.length = 832
theorem Sim.answer_moves (c : Core.Call ρ) (s : Sim.State ρ) :
    Leaves (fun r => Sim.Moves img s r.2 ∧ ((∀ rest, c ≠ .deal rest) → r.2.key = s.key)) (Sim.answer A img c s) := by
  cases c with
  | hash y => exact leaves_map _ fun _ => ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
  | deal rest =>
    show Sim.Moves img s (ite _ _ _ : _ × _).2 ∧ _
    split_ifs with h
    · exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
    · exact ⟨⟨.inr ⟨by simpa using h, rest, rfl⟩, fun y => .inl rfl⟩, fun n => (n rest rfl).elim⟩
  | books => exact leaves_map _ fun _ => ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
  | slot => exact leaves_map _ fun _ => ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
  | close ℓ => exact leaves_map _ fun _ => ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
  | draw ℓ base =>
    simp only [Sim.answer]
    refine leaves_elim _ ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩ fun key => ?_
    · refine leaves_any _ fun b => ?_
      split_ifs
      · refine leaves_any _ fun keys => leaves_any _ fun β => ?_
        split_ifs
        · refine leaves_any _ fun o => leaves_any _ fun v => leaves_any _ fun x => leaves_any _ fun k => ?_
          show Sim.Moves img s (Option.elim _ _ _ : _ × _).2 ∧ _
          cases k.join <;> exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
        · refine leaves_any _ fun x => leaves_any _ fun k => ?_
          show Sim.Moves img s (Option.elim _ _ _ : _ × _).2 ∧ _
          cases k.join <;> exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
      · exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
  | refine j e =>
    simp only [Sim.answer]
    split
    · cases places A _ _ e with
      | none => exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
      | some I => exact leaves_map _ fun _ => ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
    · exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
  | reveal j aim =>
    simp only [Sim.answer]
    split
    · exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
    · exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
    · rename_i k coin e I r _
      cases h : aim.filter (·.mu.length = 64) with
      | none => exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
      | some x =>
        have hx : x.mu.length = 64 := by simpa using (Option.filter_eq_some_iff.1 h).2
        refine ⟨⟨.inl rfl, fun y => ?_⟩, fun _ => rfl⟩
        cases coin with
        | none => exact .inl rfl
        | some v =>
          by_cases e : y = x.mu ++ w1Encode (highs A e I (k + x.up) (steps I r + x.fine))
          · exact .inr (by rw [e, List.length_append, hx, length_w1Encode])
          · exact .inl (update_of_ne e _ _)
    · exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
  | flag j =>
    simp only [Sim.answer]
    split
    · split_ifs <;> exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
    · exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
  | release j =>
    simp only [Sim.answer]
    split
    · refine leaves_map _ fun z => ?_
      dsimp only
      split_ifs <;> exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩
    · exact ⟨⟨.inl rfl, fun _ => .inl rfl⟩, fun _ => rfl⟩

theorem Sim.answer_img {c : Core.Call ρ} {s : Sim.State ρ} (h : s.key.isSome ∨ ∀ rest, c ≠ .deal rest) :
    Sim.answer A img c s = Sim.answer A img' c s := by
  cases c with
  | deal rest =>
    have : s.key.isSome := h.resolve_right fun n => n rest rfl
    simp only [Sim.answer, this, if_true]
  | _ => rfl
/-- After the deal the map to the image is not read. -/
theorem Sim.serve_img {α : Type} (p : Prog (Core.Call ρ) Core.Call.Reply α) {s : Sim.State ρ} (hs : s.key.isSome) :
    p.serve (Sim.answer A img) s = p.serve (Sim.answer A img') s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b hs)
  | ask c k ih =>
    show Sim.answer A img c s >>= _ = Sim.answer A img' c s >>= _
    rw [← Sim.answer_img A img img' (.inl hs)]
    refine seq_congr_leaves (Sim.answer_moves A img c s) fun r hr => ih r.1 ?_
    rcases hr.1.1 with e | ⟨-, rest, e⟩ <;> rw [e]
    · exact hs
    · rfl
theorem Sim.serve_swap {α : Type} (p : Prog (Core.Call ρ) Core.Call.Reply α) {s : Sim.State ρ} (hs : s.key = none) :
    (sample (unif (Vec 6 Fq)) >>= fun t => p.serve (Sim.answer A fun _ => t) s).Same
      (sample (unif (Vec 6 Fq)) >>= fun t => p.serve (Sim.answer A (t - ·)) s) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw l k ih =>
    exact (Prog.Same.sample_swap _ l fun t b => (k b).serve (Sim.answer A fun _ => t) s).trans
      ((Prog.Same.right _ fun b => ih b hs).trans
        (Prog.Same.sample_swap _ l fun t b => (k b).serve (Sim.answer A (t - ·)) s).symm)
  | ask c k ih =>
    by_cases hc : ∀ rest, c ≠ .deal rest
    · have e (g : Vec 6 Fq → Vec 6 Fq → Vec 6 Fq) : (fun t => (Prog.ask c k).serve (Sim.answer A (g t)) s) =
          fun t => Sim.answer A id c s >>= fun r => (k r.1).serve (Sim.answer A (g t)) r.2 :=
        funext fun t => by rw [← Sim.answer_img A (g t) id (.inr hc)]; rfl
      rw [e fun t _ => t, e fun t => (t - ·)]
      have c1 (g : Vec 6 Fq → Vec 6 Fq → Vec 6 Fq) := Prog.Same.sample_comm (unif (Vec 6 Fq)) (Sim.answer A id c s)
        fun t r => (k r.1).serve (Sim.answer A (g t)) r.2
      exact (c1 fun t _ => t).trans ((same_leaves (Sim.answer_moves A id c s) fun r hr => ih r.1 ((hr.2 hc).trans hs)).trans
        (c1 fun t => (t - ·)).symm)
    · obtain ⟨rest, rfl⟩ : ∃ rest, c = .deal rest := by simpa using hc
      let F (v : Vec 6 Fq) := (k (some v)).serve (Sim.answer A id) { s with key := some (v, v + rest) }
      have e (g : Vec 6 Fq → Vec 6 Fq → Vec 6 Fq) : (fun t => (Prog.ask (.deal rest) k).serve (Sim.answer A (g t)) s) =
          fun t => F (g t rest) := funext fun t => by
        show Sim.answer A (g t) (.deal rest) s >>= _ = _
        simp only [Sim.answer, hs, Option.isSome_none, Bool.false_eq_true, if_false, pure_bind]
        exact Sim.serve_img A _ _ _ rfl
      rw [e fun t _ => t, e fun t => (t - ·)]
      exact (Prog.Same.sample_unif_equiv (Equiv.subRight rest) F).symm
/-- A uniform image, or a uniform target less the sum of the other images. -/
theorem Sim.ends_swap (a : Rho × Mat) (E : Sim.State ρ → Bytes → Bytes → Prop) (B : Core.Player ρ) :
    (sample (unif (Vec 6 Fq)) >>= fun t => Sim.ends a (fun _ => t) E B).Same
      (sample (unif (Vec 6 Fq)) >>= fun t => Sim.ends a (t - ·) E B) := by
  have := (Sim.serve_swap a.2 B (s := ⟨none, fun _ => none, fun _ => none, [], false, [], []⟩) rfl).left fun r =>
    r.2.key.elim (pure False) fun key => (¬ r.2.lost ∧ ·) <$> forged (Sim.read r.2) (.of a key.2) r.1 (E r.2)
  simp only [bind_assoc] at this
  exact this
/-- At the end the key is the target, and only inputs of 832 bytes were written. -/
theorem Sim.serve_leaves (t : Vec 6 Fq) (B : Core.Player ρ) : Leaves (fun r => (∀ key ∈ r.2.key, key.2 = t) ∧
    ∀ y, y.length ≠ 832 → r.2.written y = none) (Sim.serve A (t - ·) B) := by
  refine leaves_serve (I := fun s : Sim.State ρ => (∀ key ∈ s.key, key.2 = t) ∧ ∀ y, y.length ≠ 832 → s.written y = none)
    (fun c s hs => leaves_imp (Sim.answer_moves A _ c s) fun r hr => ⟨fun key hk => ?_, fun y hy => ?_⟩) B
    (s := ⟨none, fun _ => none, fun _ => none, [], false, [], []⟩) ⟨by simp, fun _ _ => rfl⟩
  · rcases hr.1.1 with e | ⟨-, rest, e⟩ <;> rw [e] at hk
    · exact hs.1 key hk
    · obtain rfl := Option.some.inj hk
      exact sub_add_cancel _ _
  · rw [(hr.1.2 y).resolve_right hy]; exact hs.2 y hy
end RimeCapped
