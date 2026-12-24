import Gyre.Party.Bridge.Proof.Moves
/-! # A nonce is read once, so it may be drawn afresh -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
open Gyre.Keyed (Key Digest Primitives Seeds Service Book Path)
open Gyre.Keyed.Typed
variable {p : Setup} {π : Primitives} {α : Type} {h : (x : Service p.N π) → Book p.N π → PMF (x.Reply × Book p.N π)}

abbrev Held (p : Setup) (π : Primitives) := Book p.N π × Tab (In.Out (p := p) (π := π))
/-- The tables agree off the nonces, and the second holds no nonce from number `n` on. -/
def Off (n : ℕ) (a b : Held p π) : Prop := a.1 = b.1 ∧ (∀ z, NoNonce (.inr z : Service p.N π ⊕ In p π) → a.2 z = b.2 z) ∧
  ∀ m i t e, n ≤ m → b.2 (.nonce m i t e) = none
theorem cbind {β γ δ : Type} {Rel : α → β → Prop} {Rel₂ : γ → δ → Prop} {a : PMF α} {b : PMF β} {f : α → PMF γ} {g : β → PMF δ}
    (c : Coupled Rel 1 0 a b) (c₂ : ∀ x y, Rel x y → Coupled Rel₂ 1 0 (f x) (g y)) : Coupled Rel₂ 1 0 (a.bind f) (b.bind g) := by
  simpa using c.bind c₂
theorem off_step {n} (x : Service p.N π ⊕ In p π) (a b : Held p π) (hx : NoNonce x) (o : Off n a b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ True ∧ Off n r.2 r'.2) 1 0 (freshly h x a) (lazily In.law h x b) := by
  have e : freshly h x a = lazily In.law h x a := by rcases x with x | x; rfl; cases x <;> first | rfl | exact hx.elim
  rw [e]
  rcases x with x | x
  · simp only [lazily, o.1]
    exact Coupled.map ((Coupled.refl _).mono (by rintro r _ rfl; exact ⟨rfl, trivial, rfl, o.2⟩) le_rfl le_rfl)
  · simp only [lazily]
    refine Coupled.map ?_
    cases e : a.2 x with
    | some v => rw [ro_some _ e, ro_some _ ((o.2.1 x hx).symm.trans e)]; exact Coupled.pure ⟨rfl, trivial, o⟩
    | none =>
      rw [ro_none _ e, ro_none _ ((o.2.1 x hx).symm.trans e)]
      refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro v _ rfl
      refine ⟨rfl, trivial, o.1, fun z hz => ?_, fun m i t k l => ?_⟩
      · by_cases c : z = x
        · subst c; simp
        · simp only [update_of_ne c]; exact o.2.1 z hz
      · dsimp only; rw [update_of_ne (by rintro rfl; exact hx)]; exact o.2.2 m i t k l
theorem off_once {n P₀ P₁} {c : Code p π α} (hc : Once (fun _ _ => True) n P₀ P₁ c) {a b : Held p π} (o : Off n a b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (P₀ r.1 ∧ Off n r.2 r'.2 ∨ (∃ i t e v, P₁ i t e v r.1) ∧ Off (n + 1) r.2 r'.2)) 1 0
      (lawWith (freshly h) c a) (lawWith (lazily In.law h) c b) := by
  induction c generalizing a b with
  | ret x => exact Coupled.pure ⟨rfl, .inl ⟨hc, o⟩⟩
  | draw l k ih => exact cbind (Coupled.refl l) fun v _ e => e ▸ ih v (hc v) o
  | ask x k ih =>
    by_cases c : NoNonce x
    · have hc : ∀ r, Once (fun _ _ => True) n P₀ P₁ (k r) := by rcases x with x | x; exact hc; cases x <;> first | exact hc | exact c.elim
      exact cbind (off_step x a b c o) fun r r' e => by have := ih r.1 (hc _) e.2.2; rwa [e.1] at this ⊢
    obtain ⟨m, i, t, e, rfl⟩ : ∃ m i t e, x = .inr (.nonce m i t e) := by
      rcases x with x | x; exact (c trivial).elim; cases x <;> first | exact ⟨_, _, _, _, rfl⟩ | exact (c trivial).elim
    obtain ⟨rfl, hc⟩ := hc
    simp only [lawWith, freshly, lazily]
    rw [ro_none _ (o.2.2 _ _ _ _ le_rfl), PMF.map_comp, PMF.bind_map, PMF.bind_map]
    refine cbind (Coupled.refl (unif Digest)) fun v _ ev => ?_
    subst ev
    refine (Path.couples (Rel := Off (m + 1)) (off_step (h := h)) (hc v) (s := a) (t := (b.1, update b.2 (.nonce m i t e) (some v))) ⟨o.1, fun z hz => ?_, fun m' i' t' e' l => ?_⟩).mono
      (fun _ _ k => ⟨k.1, .inr ⟨⟨_, _, _, _, k.2.1⟩, k.2.2⟩⟩) le_rfl le_rfl
    · dsimp only; rw [update_of_ne (by rintro rfl; exact hz)]; exact o.2.1 z hz
    · dsimp only; rw [update_of_ne (by rintro ⟨⟩; omega)]; exact o.2.2 _ _ _ _ (by omega)
theorem path_any {Q : Type} {R : Q → Type} {ans} (c : Prog Q R α) : Path (fun _ => True) ans (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
theorem fresh_le {enc mat Γ H E} (c : Prog (In p π ⊕ Keyed.Typed.Move p π) (Two In.Out fun _ => Sent p π) α) (keys b) {φ : _ → ℝ≥0∞}
    (h1 : ∀ y, φ y ≤ 1) :
    mean (lawWith (freshly h) (c.serve (Keyed.Typed.answer enc mat Γ H E keys) ⟨∅, none, [], [], [], [], false⟩) (b, fun _ => none)) (fun r => φ r.1) ≤
      mean (lawWith (lazily In.law h) (c.serve (Keyed.Typed.answer enc mat Γ H E keys) ⟨∅, none, [], [], [], [], false⟩) (b, fun _ => none))
        fun r => φ r.1 := by
  rw [mean_lawWith_serve, mean_lawWith_serve]
  have := Path.couples (h := under (freshly h) (Keyed.Typed.answer enc mat Γ H E keys)) (h' := under (lazily In.law h) (Keyed.Typed.answer enc mat Γ H E keys))
    (Rel := fun a b => a.1 = b.1 ∧ Off a.1.procs.length a.2 b.2) (ans := fun _ _ => True) (fun x a b _ o => ?_) (path_any c)
    (s := (⟨∅, none, [], [], [], [], false⟩, b, fun _ => none)) (t := (⟨∅, none, [], [], [], [], false⟩, b, fun _ => none))
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · simpa using this _ _ (fun _ => h1 _) fun r r' e => by rw [e.1, e.2.2.1]
  obtain ⟨s, a⟩ := a; obtain ⟨_, b⟩ := b; obtain ⟨rfl, o⟩ := o
  unfold under
  refine Coupled.map ?_
  have calm {c : Code p π (Two In.Out (fun _ => Sent p π) x × Keyed.Typed.State p π)}
      (hc : Path NoNonce (fun _ _ => True) (fun r => r.2.procs.length = s.procs.length) c) : Coupled (fun r r' => r.1.1 = r'.1.1 ∧ True ∧
        r.1.2 = r'.1.2 ∧ Off r.1.2.procs.length r.2 r'.2) 1 0 (lawWith (freshly h) c a) (lawWith (lazily In.law h) c b) :=
    (Path.couples off_step hc o).mono (fun _ _ e => ⟨by rw [e.1], trivial, by rw [e.1], e.2.1 ▸ e.2.2⟩) le_rfl le_rfl
  rcases x with x | mv
  · refine calm ?_
    cases x <;> first | rfl | exact ⟨trivial, fun _ _ => rfl⟩
  by_cases c : ∃ i job, mv = .start i job
  · obtain ⟨i, job, rfl⟩ := c
    refine (off_once (once_start keys i job s) o).mono ?_ le_rfl le_rfl
    rintro r r' ⟨e, ⟨k, o⟩ | ⟨⟨_, _, _, _, y, k, -⟩, o⟩⟩
    · exact ⟨by rw [e], trivial, by rw [e], by rw [k]; exact o⟩
    · exact ⟨by rw [e], trivial, by rw [e], by rw [k, List.length_append]; exact o⟩
  · exact calm ((path_drive keys mv s fun i job e => c ⟨i, job, e⟩).imp fun _ k =>
      k.elim (fun k => by rw [k]) fun ⟨_, _, _, _, k, _⟩ => by rw [k, List.length_set])
end Gyre.Party.Bridge
