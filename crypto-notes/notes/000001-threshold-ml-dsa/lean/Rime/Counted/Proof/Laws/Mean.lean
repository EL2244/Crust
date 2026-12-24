import Rime.Counted.Proof.Laws.Maps
open Cost Cost.Tight
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Laws
open Classical Function Common Rime.Counted.Library.Programs
open Shared.Games Shared.GamesRime
open scoped ENNReal
variable {Q α β γ σ τ Q' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ν ν' : (z : Z) → PMF (V z)}

theorem mean_le_one {h : (x : Q') → σ → PMF (R' x × σ)} {φ : γ × σ → ℝ≥0∞} (u : ∀ a, φ a ≤ 1) (p : Prog (Q' ⊕ Z) (Two R' V) γ) (T s) :
    mean ν h φ p T s ≤ 1 := avg_le_one _ fun _ => u _
theorem mean_near {h : (x : Q') → σ → PMF (R' x × σ)} {φ : γ × σ → ℝ≥0∞} (u : ∀ a, φ a ≤ 1) {δ : ℝ≥0∞}
    (near : ∀ z (G : V z → ℝ≥0∞), (∀ a, G a ≤ 1) → avg (ν z) G ≤ avg (ν' z) G + δ) (p : Prog (Q' ⊕ Z) (Two R' V) γ) :
    ∀ (F : Finset Z) T s, (∀ z ∉ F, T z = none → ν z = ν' z) → mean ν h φ p T s ≤ mean ν' h φ p T s + F.card * δ := by
  induction p with
  | ret a => intro F T s _; rw [mean_ret, mean_ret]; exact le_self_add
  | draw l k ih => intro F T s e; rw [mean_draw, mean_draw, ← avg_add]; exact avg_mono _ fun b _ => ih b F T s e
  | ask x k ih =>
    intro F T s e
    rcases x with x | z
    · rw [mean_below, mean_below, ← avg_add]; exact avg_mono _ fun r _ => ih r.1 F T r.2 e
    cases c : T z with
    | some a => rw [mean_old c, mean_old c]; exact ih a F T s e
    | none =>
      have e' (a : V z) (y) (m : y ∉ F.erase z) (n : update T z (some a) y = none) : ν y = ν' y := by
        by_cases d : y = z
        · subst d; rw [update_self] at n; cases n
        · rw [update_of_ne d] at n; exact e y (fun m' => m (Finset.mem_erase.2 ⟨d, m'⟩)) n
      rw [mean_new c, mean_new c]
      refine (avg_mono _ fun a _ => ih a (F.erase z) _ s (e' a)).trans ?_
      rw [avg_add]
      by_cases m : z ∈ F
      · rw [← Finset.card_erase_add_one m, Nat.cast_add_one, add_mul, one_mul, add_comm _ δ, ← add_assoc]
        exact add_le_add_left (near z _ fun a => mean_le_one u _ _ _) _
      · rw [e z m c, Finset.erase_eq_of_notMem m]

structure Grows (ν : (z : Z) → PMF (V z)) (J : Tab V → Prop) : Prop where
  (sound : ∀ T, J T → Sound ν T) (put : ∀ T z a, J T → T z = none → a ∈ (ν z).support → J (update T z (some a)))
theorem grows_sound : Grows ν (Sound ν) := ⟨fun _ => id, fun _ _ _ H _ a => H.put a⟩
def Past (ν : (z : Z) → PMF (V z)) (T₀ T : Tab V) : Prop := Sound ν T ∧ ∀ F, Over F T → Over F T₀
theorem over_put {T : Tab V} {z a F} (e : T z = none) (o : Over F (update T z (some a))) : Over F T := fun v w hw => o v w (by
  rwa [update_of_ne fun c => by subst c; rw [e] at hw; cases hw])
theorem grows_past (T₀ : Tab V) : Grows ν (Past ν T₀) := ⟨fun _ H => H.1, fun _ _ _ H e a => ⟨H.1.put a, fun F o => H.2 F (over_put e o)⟩⟩
def Even (ν : (z : Z) → PMF (V z)) (J : Tab V → Prop) (p p' : Prog (Q' ⊕ Z) (Two R' V) β) : Prop :=
  ∀ (γ σ : Type) (h : (x : Q') → σ → PMF (R' x × σ)) (φ : γ × σ → ℝ≥0∞) k T s, J T → mean ν h φ (p.bind k) T s = mean ν h φ (p'.bind k) T s
variable {J : Tab V → Prop}
theorem mean_after (g : Grows ν J) {h : (x : Q') → σ → PMF (R' x × σ)} {φ : γ × σ → ℝ≥0∞} {P : β → Prop} {k k' : β → Prog (Q' ⊕ Z) (Two R' V) γ}
    (e : ∀ a T s, P a → J T → mean ν h φ (k a) T s = mean ν h φ (k' a) T s) (p : Prog (Q' ⊕ Z) (Two R' V) β) :
    Leaves P p → ∀ T s, J T → mean ν h φ (p.bind k) T s = mean ν h φ (p.bind k') T s := by
  induction p with
  | ret a => exact fun l T s => e a T s l
  | draw l f ih => exact fun w T s H => (mean_draw ..).trans ((avg_same _ fun b hb => ih b (w b) T s H).trans (mean_draw ..).symm)
  | ask x f ih =>
    intro w T s H
    rcases x with x | u
    · rw [Prog.bind, Prog.bind, mean_below, mean_below]; exact congrArg _ (funext fun r => ih r.1 (w _) T r.2 H)
    rw [Prog.bind, Prog.bind]
    cases e' : T u with
    | some b => rw [mean_old e', mean_old e']; exact ih b (w _) T s H
    | none => rw [mean_new e', mean_new e']; exact avg_same _ fun b hb => ih b (w _) _ s (g.put _ _ _ H e' hb)
namespace Even
variable {p p' p'' : Prog (Q' ⊕ Z) (Two R' V) β}
theorem refl (p : Prog (Q' ⊕ Z) (Two R' V) β) : Even ν J p p := fun _ _ _ _ _ _ _ _ => rfl
theorem of_eq (e : p = p') : Even ν J p p' := e ▸ refl p
theorem trans (e : Even ν J p p') (e' : Even ν J p' p'') : Even ν J p p'' := fun _ _ h φ k T s H => (e _ _ h φ k T s H).trans (e' _ _ h φ k T s H)
theorem mono {J' : Tab V → Prop} (m : ∀ T, J' T → J T) (e : Even ν J p p') : Even ν J' p p' := fun _ _ h φ k T s H => e _ _ h φ k T s (m T H)
theorem bind (g : Grows ν J) {P : β → Prop} {f f' : β → Prog (Q' ⊕ Z) (Two R' V) α} (e : Even ν J p p') (l : Leaves P p')
    (u : ∀ a, P a → Even ν J (f a) (f' a)) : Even ν J (p.bind f) (p'.bind f') := fun _ _ h φ k T s H => by
  rw [bind_bind, bind_bind, e _ _ h φ _ T s H]
  exact mean_after g (fun a T s c H => u a c _ _ h φ k T s H) _ l T s H
theorem left (f : β → Prog (Q' ⊕ Z) (Two R' V) α) (e : Even ν J p p') : Even ν J (p.bind f) (p'.bind f) := fun _ _ h φ k T s H => by
  rw [bind_bind, bind_bind, e _ _ h φ _ T s H]
theorem right (g : Grows ν J) {f f' : β → Prog (Q' ⊕ Z) (Two R' V) α} (u : ∀ a, Even ν J (f a) (f' a)) : Even ν J (p.bind f) (p.bind f') :=
  (refl p).bind g (Hop.leaves_true p) fun a _ => u a
theorem mean (e : Even ν J p p') {h : (x : Q') → σ → PMF (R' x × σ)} {φ T s} (H : J T) : mean ν h φ p T s = mean ν h φ p' T s := by
  have := e _ _ h φ .ret T s H
  rwa [Sim.bind_ret, Sim.bind_ret] at this
theorem value {T₀ : Tab V} (e : ∀ F : (z : Z) → V z, (∀ u, F u ∈ (ν u).support) → Over F T₀ → ∃ a, valueBy F p = some a ∧ valueBy F p' = some a) :
    Even ν (Past ν T₀) p p' := fun _ _ h φ k T s H => by
  refine mean_run (G := fun T => Tight.mean ν h φ (p'.bind k) T s) (fun T z => mean_ahead _ T s) p T H.1
    (fun F a o c => by obtain ⟨_, b, -⟩ := e F a (H.2 F o); rw [c] at b; cases b) fun a T' H' g => Eq.symm ?_
  refine mean_run (G := fun T => Tight.mean ν h φ (k a) T s) (fun T z => mean_ahead _ T s) p' T' H'
    (fun F a o c => by obtain ⟨_, -, b⟩ := e F a (H.2 F (g F o).1); rw [c] at b; cases b) fun a' T'' H'' g' => ?_
  obtain ⟨F, m, o⟩ := H''.over
  obtain ⟨b, e1, e2⟩ := e F m (H.2 F (g F (g' F o).1).1)
  rw [Option.some.inj ((g' F o).2.symm.trans e2), Option.some.inj ((g F (g' F o).1).2.symm.trans e1)]
theorem first {q : Prog (Q' ⊕ Z) (Two R' V) α} (t : ∀ F, valueBy F q ≠ none) {f : α → Prog (Q' ⊕ Z) (Two R' V) β}
    (e : ∀ a T₀, (∀ F, Over F T₀ → valueBy F q = some a) → Even ν (Past ν T₀) (f a) p) : Even ν (Sound ν) (q.bind f) p :=
  fun _ _ h φ k T s H => by
    rw [bind_bind]
    exact mean_run (G := fun T => Tight.mean ν h φ (p.bind k) T s) (fun T z => mean_ahead _ T s) q T H (fun F _ _ => t F)
      fun a T' H' g => e a T' (fun F o => (g F o).2) _ _ h φ k T' s ⟨H', fun _ => id⟩
theorem swap {q : Prog (Q' ⊕ Z) (Two R' V) α} (t : ∀ F, valueBy F q ≠ none) (f : β → α → Prog (Q' ⊕ Z) (Two R' V) γ) :
    Even ν (Sound ν) (q.bind fun b => p.bind fun a => f a b) (p.bind fun a => q.bind (f a)) :=
  first t fun b T₀ e => right (grows_past T₀) fun a =>
    Even.left (f a) (value (p := .ret b) fun F _ o => ⟨b, rfl, e F o⟩)
theorem serve (g : Grows ν J) {h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {h' : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
    {m : σ → τ} {Inv : σ → Prop} (l : ∀ x s, Inv s → Leaves (Inv ·.2) (h x s))
    (e : ∀ x s, Inv s → Even ν J (h' x (m s)) ((fun r => (r.1, m r.2)) <$> h x s)) (p : Prog Q R α) :
    ∀ s, Inv s → Even ν J (p.serve h' (m s)) ((fun r => (r.1, m r.2)) <$> p.serve h s) := by
  induction p with
  | ret => exact fun _ _ => refl _
  | draw l k ih => exact fun s c => right (p := sample l) g fun b => ih b s c
  | ask x k ih =>
    intro s c
    rw [Prog.serve, Prog.serve]
    refine ((e x s c).left _).trans ?_
    simp only [map_eq, bind_bind, Prog.bind]
    exact (refl _).bind g (l x s c) fun r c => ih r.1 r.2 c
end Even
end Rime.Counted.Laws
