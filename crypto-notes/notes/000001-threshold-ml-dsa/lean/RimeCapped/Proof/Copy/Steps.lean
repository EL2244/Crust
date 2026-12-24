import RimeCapped.Proof.Copy.Worth
/-! # The steps of the late box, sorted by what they do to the source -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {b b' : Books ρ} {e e' : Entries ρ} {ℓ : ℕ}

/-- What holds of the books and the attempts along each run of a box. -/
structure Tidy (b : Books ρ) (e : Entries ρ) : Prop where
  sound : b.Sound
  holds : b.Holds 0
  entry : ∀ j u, e j = some u → j < b.att ∧ u.slot < b.next ∧ ∀ x ∈ u.arm, Peak ρ.P x.1
/-- The attempt j is not drawn yet, or its slot is open. -/
def Live (b : Books ρ) (e : Entries ρ) (j : ℕ) : Prop := ∀ u, e j = some u → u.slot ∈ b.slots
/-- A step that leaves slots and charges alone. -/
structure Calm (b : Books ρ) (e : Entries ρ) (b' : Books ρ) (e' : Entries ρ) : Prop where
  tidy : Tidy b' e'
  slots : b'.slots = b.slots
  next : b'.next = b.next
  charged : b'.charged = b.charged
  live : ∀ j, Live b' e' j → Live b e j
theorem Tidy.empty (F : Fit ρ κ) : Tidy (.empty : Books ρ) fun _ => none := ⟨.empty, Books.holds_empty F, by simp⟩
theorem Tidy.calm (h : Tidy b e) : Calm b e b e := ⟨h, rfl, rfl, rfl, fun _ => id⟩
theorem Tidy.opened (h : Tidy b e) (ho : b.MayOpen) : Tidy (b.opened 1) e :=
  ⟨h.sound.opened ho.1, ho.2.opened h.sound.below, fun j u hu =>
    ⟨(h.entry j u hu).1, (h.entry j u hu).2.1.trans_le le_self_add, (h.entry j u hu).2.2⟩⟩
theorem Tidy.closed (F : Fit ρ κ) (h : Tidy b e) (hℓ : ℓ ∈ b.slots) : Tidy (b.closed {ℓ}) e :=
  ⟨h.sound.closed _, h.holds.closed F hℓ, h.entry⟩
theorem Tidy.answered (F : Fit ρ κ) (h : Tidy b e) (hℓ : b.MayAnswer ℓ) (I : Places ρ.m) {c : Challenge} (hc : Peak ρ.P c) :
    Tidy (b.answered ℓ I c) e := ⟨h.sound.answered hℓ.1 ℓ I c, h.holds.answered F hℓ.2 I hc, h.entry⟩
theorem Tidy.drawn (h : Tidy b e) (hd : b.MayDraw ℓ) {o : Option (Box.Entry ρ)} (ho : ∀ u ∈ o, u.slot = ℓ ∧ ∀ x ∈ u.arm, Peak ρ.P x.1) :
    Calm b e (b.drawn 1) (update e b.att o) := by
  refine ⟨⟨h.sound.drawn hd.1, h.holds, fun j u hu => ?_⟩, rfl, rfl, rfl, fun j hj u hu => ?_⟩
  · by_cases c : j = b.att
    · subst c; rw [update_self] at hu
      exact ⟨Nat.lt_succ_self _, (ho u hu).1 ▸ h.sound.below ℓ hd.2, (ho u hu).2⟩
    · rw [update_of_ne c] at hu
      exact ⟨(h.entry j u hu).1.trans (Nat.lt_succ_self _), (h.entry j u hu).2⟩
  · exact hj u (by rwa [update_of_ne (h.entry j u hu).1.ne])
theorem Tidy.refined (h : Tidy b e) {j : ℕ} {u : Box.Entry ρ} (hu : e j = some u) (r) :
    Calm b e b (update e j (some { u with refined := r })) := by
  refine ⟨⟨h.sound, h.holds, fun i v hv => ?_⟩, rfl, rfl, rfl, fun i hi v hv => ?_⟩ <;> by_cases c : i = j
  · subst c; rw [update_self, Option.some.injEq] at hv; subst hv; exact h.entry i u hu
  · rw [update_of_ne c] at hv; exact h.entry i v hv
  · subst c; rw [hu, Option.some.injEq] at hv; subst hv; exact hi { u with refined := r } (update_self ..)
  · exact hi v (by rwa [update_of_ne c])

theorem filter_never {α : Type} (o : Option α) : o.filter (fun _ => false) = none := by cases o <;> rfl
/-- The chance on the late box with the source S, from any state. -/
abbrev late (A : Mat) (S : Source ρ) (p : Box.Player ρ Prop) (T : Bytes → Option Out) (b : Books ρ) (e : Entries ρ) (s : S.τ) : ℝ≥0∞ :=
  worth (Box.answer false S A) p T ⟨b, e, s⟩

/-- Induction along a run of the late box. A step is a draw that reads no vector, or it opens a slot, closes one or releases a response. -/
theorem late_induction (F : Fit ρ κ) (A : Mat) {M : Box.Player ρ Prop → (Bytes → Option Out) → Books ρ → Entries ρ → Prop}
    (ret : ∀ a T b e, M (.ret a) T b e)
    (mix : ∀ p T b e (β : Type) (l : PMF β) (p' : β → Box.Player ρ Prop) (T' : β → Bytes → Option Out) (b' : β → Books ρ)
      (e' : β → Entries ρ), Tidy b e →
      (∀ S s, late A S p T b e s = mean l fun a => late A S (p' a) (T' a) (b' a) (e' a) s) →
      (∀ a ∈ l.support, Calm b e (b' a) (e' a) ∧ M (p' a) (T' a) (b' a) (e' a)) → M p T b e)
    (slot : ∀ p p' T b e, Tidy b e → b.MayOpen →
      (∀ S s, late A S p T b e s = late A S p' T (b.opened 1) e (S.opened b s)) → M p' T (b.opened 1) e → M p T b e)
    (close : ∀ p p' T b e ℓ, Tidy b e → ℓ ∈ b.slots →
      (∀ S s, late A S p T b e s = late A S p' T (b.closed {ℓ}) e (S.closed ℓ s)) → M p' T (b.closed {ℓ}) e → M p T b e)
    (release : ∀ p (p' : Pair → Box.Player ρ Prop) T b e j (u : Box.Entry ρ) c I w, Tidy b e → e j = some u → b.MayAnswer u.slot →
      Peak ρ.P c → (∀ S s, late A S p T b e s = mean (onCoset S.e A (S.centre s u.slot j c) I w) fun z =>
        late A S (p' z) T (b.answered u.slot I c) e (S.answered u.slot I c z s)) →
      (∀ z, M (p' z) T (b.answered u.slot I c) e) → M p T b e)
    (p : Box.Player ρ Prop) : ∀ T b e, Tidy b e → M p T b e := by
  induction p with
  | ret a => exact fun T b e _ => ret a T b e
  | draw l k ih =>
    exact fun T b e h => mix _ T b e _ l k (fun _ => T) (fun _ => b) (fun _ => e) h (fun S s => worth_draw ..)
      fun a _ => ⟨h.calm, ih a T b e h⟩
  | ask x k ih =>
    intro T b e h
    rcases x with y | c
    · exact mix _ T b e _ _ k (fun o => update T y (some o)) (fun _ => b) (fun _ => e) h (fun S s => worth_hash ..)
        fun a _ => ⟨h.calm, ih a _ b e h⟩
    have still (r : c.Reply) (hr : ∀ (S : Source ρ) s, Box.answer false S A c ⟨b, e, s⟩ = pure (r, ⟨b, e, s⟩)) :
        M (.ask (.inr c) k) T b e :=
      mix _ T b e Unit (pure ()) (fun _ => k r) (fun _ => T) (fun _ => b) (fun _ => e) h
        (fun S s => by rw [late, worth_call, hr, mean_pure', mean_pure']) fun a _ => ⟨h.calm, ih r T b e h⟩
    cases c with
    | books => exact still b fun _ _ => rfl
    | slot =>
      by_cases o : b.MayOpen
      · exact slot _ (k ()) T b e h o (fun S s => by simp only [late, worth_call, Box.answer, if_pos o, mean_pure'])
          (ih () T _ e (h.opened o))
      · exact still () fun S s => by simp only [Box.answer, if_neg o]
    | close ℓ =>
      by_cases o : ℓ ∈ b.slots
      · exact close _ (k ()) T b e ℓ h o (fun S s => by simp only [late, worth_call, Box.answer, if_pos o, mean_pure'])
          (ih () T _ e (h.closed F o))
      · exact still () fun S s => by simp only [Box.answer, if_neg o]
    | draw ℓ arm =>
      by_cases o : b.MayDraw ℓ ∧ ∀ x ∈ arm, Peak ρ.P x.1
      · have c (i : ρ.Index) := h.drawn o.1 (o := some ⟨ℓ, arm, i, 0, none⟩) (by rintro _ ⟨⟩; exact ⟨rfl, o.2⟩)
        refine mix _ T b e _ (unif ρ.Index) (fun i => k (some (some i))) (fun _ => T) _ _ h (fun S s => ?_)
          fun i _ => ⟨c i, ih _ T _ _ (c i).tidy⟩
        simp only [late, worth_call, Box.answer, if_pos o, filter_never, Option.elim_none, mean_map', Option.map_some]
      · exact still none fun S s => by simp only [Box.answer, if_neg o]
    | refine j I =>
      rcases hu : e j with _ | ⟨ℓ, arm, i, z, _ | r⟩
      · exact still none fun S s => by simp only [Box.answer, hu]
      · refine mix _ T b e _ (idealFiner i I) k (fun _ => T) (fun _ => b) _ h (fun S s => ?_)
          fun r _ => ⟨h.refined hu (some (r.map (I, ·))), ih _ T _ _ (h.refined hu _).tidy⟩
        simp only [late, worth_call, Box.answer, hu, filter_never, Option.elim_none, mean_map']
      · exact still none fun S s => by simp only [Box.answer, hu]
    | release j =>
      rcases hu : e j with _ | ⟨ℓ, _ | ⟨c, t⟩, i, z, _ | _ | ⟨I, r⟩⟩
      iterate 6 exact still none fun S s => by simp only [Box.answer, hu]
      by_cases o : b.MayAnswer ℓ
      · have hc : Peak ρ.P c := (h.entry j _ hu).2.2 (c, t) rfl
        refine release _ (fun z => k (some z)) T b e j _ c I (point i + modq r + t) h hu o hc (fun S s => ?_)
          fun z => ih _ T _ e (h.answered F o I hc)
        simp only [late, worth_call, Box.answer, hu, if_pos o, Bool.false_eq_true, if_false, mean_map']
      · exact still none fun S s => by simp only [Box.answer, hu, if_neg o]

/-- The chance on the late box that knows x, from any state. -/
def known (A : Mat) (x φ : Centre) (p : Box.Player ρ Prop) (T : Bytes → Option Out) (b : Books ρ) (e : Entries ρ) : ℝ≥0∞ :=
  late A (own ρ x φ) p T b e ()
/-- The same induction, with each step written out for the box with a copy and for the box that knows x. -/
theorem copy_induction (F : Fit ρ κ) (A : Mat) (x φ : Centre)
    {M : Box.Player ρ Prop → (Bytes → Option Out) → Books ρ → Entries ρ → Prop} (ret : ∀ a T b e, M (.ret a) T b e)
    (mix : ∀ p T b e (β : Type) (l : PMF β) (p' : β → Box.Player ρ Prop) (T' : β → Bytes → Option Out) (b' : β → Books ρ)
      (e' : β → Entries ρ), Tidy b e →
      (∀ V ω s, onTape false A φ V ω p T b e s = mean l fun a => onTape false A φ V ω (p' a) (T' a) (b' a) (e' a) s) →
      (known A x φ p T b e = mean l fun a => known A x φ (p' a) (T' a) (b' a) (e' a)) →
      (∀ a ∈ l.support, Calm b e (b' a) (e' a) ∧ M (p' a) (T' a) (b' a) (e' a)) → M p T b e)
    (slot : ∀ p p' T b e, Tidy b e → b.MayOpen →
      (∀ V ω s, onTape false A φ V ω p T b e s = onTape false A φ V ω p' T (b.opened 1) e
        (s.1 - splitOf b s.1 (ω.at false b.next), update s.2 b.next (splitOf b s.1 (ω.at false b.next)))) →
      known A x φ p T b e = known A x φ p' T (b.opened 1) e → M p' T (b.opened 1) e → M p T b e)
    (close : ∀ p p' T b e ℓ, Tidy b e → ℓ ∈ b.slots →
      (∀ V ω s, onTape false A φ V ω p T b e s = onTape false A φ V ω p' T (b.closed {ℓ}) e (s.1 + s.2 ℓ, s.2)) →
      known A x φ p T b e = known A x φ p' T (b.closed {ℓ}) e → M p' T (b.closed {ℓ}) e → M p T b e)
    (release : ∀ p (p' : Pair → Box.Player ρ Prop) T b e j (u : Box.Entry ρ) c I w, Tidy b e → e j = some u → b.MayAnswer u.slot →
      Peak ρ.P c →
      (∀ V ω s, onTape false A φ V ω p T b e s = mean (onCoset ρ.η A (centreOf ρ c φ (s.2 u.slot) (ω.at true j)) I w) fun z =>
        onTape false A φ V ω (p' z) T (b.answered u.slot I c) e (s.1 + s.2 u.slot - usedOf I c φ z, s.2)) →
      (known A x φ p T b e = mean (onCoset 0 A (turn ρ.υ1 ρ.υ2 c x - turn 1 1 c φ) I w) fun z =>
        known A x φ (p' z) T (b.answered u.slot I c) e) →
      (∀ z, M (p' z) T (b.answered u.slot I c) e) → M p T b e)
    (p : Box.Player ρ Prop) : ∀ T b e, Tidy b e → M p T b e :=
  late_induction F A ret
    (fun p T b e β l p' T' b' e' t eq => mix p T b e β l p' T' b' e' t (fun V ω => eq (copy ρ V φ ω)) (eq (own ρ x φ) ()))
    (fun p p' T b e t o eq => slot p p' T b e t o (fun V ω => eq (copy ρ V φ ω)) (eq (own ρ x φ) ()))
    (fun p p' T b e ℓ t o eq => close p p' T b e ℓ t o (fun V ω => eq (copy ρ V φ ω)) (eq (own ρ x φ) ()))
    (fun p p' T b e j u c I w t hu o hc eq => release p p' T b e j u c I w t hu o hc (fun V ω => eq (copy ρ V φ ω)) (eq (own ρ x φ) ())) p
end RimeCapped
