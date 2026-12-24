import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Graupel.Adaptive.Keys.Proof.SignCount
/-! # The way back: the calls, the outputs and the named vectors of the callers of judge -/
noncomputable section
namespace Graupel.Adaptive.After.Exact
open Classical Function Common Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Proof.Whole (Pays costs_map sided)
open Graupel.Falls.Signer (costs_run costs_all pays_core)
open Graupel.Tamper (passing leaves_passing)
open Graupel.Adaptive.Keygen.Back (exactly toRows Slight)

/-! ## Programs that avoid marked calls -/
section
variable {I Q α β σ I' Q' α' Z D : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {c : Q → Bool} {c' : Q' → Bool}
/-- The program makes no call that c marks, and its results meet P. -/
def Avoids (c : Q → Bool) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Avoids c P (k b)
  | .ask x k => c x = false ∧ ∀ r, Avoids c P (k r)
theorem avoids_iff {p : Prog Q R α} : Avoids c (fun _ => True) p ↔ Law.Calls c p 0 := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr (by cases c x <;> simp) (forall_congr' fun r => by rw [Nat.zero_sub]; exact ih r)
theorem Avoids.bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Avoids c P p)
    (h' : ∀ a, P a → Avoids c P' (f a)) : Avoids c P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Avoids.map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Avoids c P p) (h' : ∀ a, P a → P' (f a)) :
    Avoids c P' (f <$> p) := h.bind h'
theorem Avoids.serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {J : σ → Prop}
    (hg : ∀ x s, c x = false → J s → Avoids c' (fun r => J r.2) (g x s)) {p : Prog Q R α} (h : Avoids c (fun _ => True) p) {s} (j : J s) :
    Avoids c' (fun r => J r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact j
  | draw q k ih => exact fun b hb => ih b (h b hb) j
  | ask x k ih => exact (hg x s h.1 j).bind fun r jr => ih r.1 (h.2 r.1) jr
theorem avoids_none (p : Prog Q R α) : Avoids (fun _ => false) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨rfl, ih⟩
theorem avoids_widen {m : D → Bool} (p : Prog (Q' ⊕ Z) (Two R' V) α) :
    Avoids (onBelow (Sum.elim (fun _ => false) m)) (fun _ => True) (p.via (Tamper.widen (D' := D))) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask y k ih => rcases y with x | z <;> exact ⟨rfl, ih⟩
theorem avoids_run (L : Layer I R α I' R' α') (J : L.σ → Prop) (first : ∀ i, Avoids (onBelow c') (fun y => J y.2) (L.first i))
    (host : ∀ x s, c x = false → J s → Avoids (onBelow c') (fun r => J r.2) (L.host x s))
    (last : ∀ a s, Avoids (onBelow c') (fun _ => True) (L.last a s)) {A : I → Prog Q R α} (h : ∀ i, Avoids c (fun _ => True) (A i)) (i) :
    Avoids c' (fun _ => True) (L.run A i) := by
  refine (Avoids.serve (J := fun _ => True) (c := onBelow c') (fun x T e _ => ?_)
    ((first i).bind fun y j => (Avoids.serve host (h y.1) j).bind fun r _ => last r.1 r.2) trivial).map fun _ _ => trivial
  rcases x with x | z
  · exact ⟨e, fun _ => trivial⟩
  · simp only [keeps]
    split
    exacts [trivial, fun _ _ => trivial]
/-- A layer that passes the change on names no other value. -/
theorem avoids_passing {m : D → Bool} (L : Layer I R α I' R' α') {o no lost} {A}
    (h : ∀ i, Avoids (Sum.elim (fun _ => false) m) (fun _ => True) (A i)) (i) :
    Avoids (Sum.elim (fun _ => false) m) (fun _ => True) ((passing L o no lost (id : D → D) fun _ s => pure s).run A i) := by
  refine avoids_run _ (fun _ => True) (fun i => (avoids_widen _).map fun _ _ => trivial) (fun x s e _ => ?_) (fun a s => ?_) h i
  · rcases x with x | d <;> simp only [passing, Tamper.late] <;> split_ifs
    exacts [(avoids_widen _).map fun _ _ => trivial, trivial, trivial, ⟨e, fun _ => trivial⟩]
  · obtain ⟨_ | b, s⟩ := s
    exacts [trivial, (avoids_widen _).map fun _ _ => trivial]
end

/-! ## The vector r is short -/
/-- Marks a vector that is not short. -/
abbrev long {Q : Type} : Q ⊕ (Fin 128 → ℝ) → Bool := Sum.elim (fun _ => false) fun r => decide (¬ Slight r)
theorem short_fresh {X} (h : ∀ i, Avoids long (fun _ => True) (X i)) (i) : Law.Calls long (Keygen.Back.fresh X i) 0 :=
  avoids_iff.1 (avoids_passing _ (avoids_passing _ h) i)
variable (s : Pair) (a : Keygen.Whole.Halves) (rows : IdealKeygen.Choice → Gamma → PMF Keygen.Whole.Halves) (B : Caller ideal)
theorem short_rows (i) : Avoids long (fun _ => True) ((toRows s a rows).run B i) := by
  refine avoids_run (c := fun _ => false) _ (Sum.elim (fun u => ∀ v ∈ u.2.1.2, ∀ k, |v k| ≤ 64) fun _ => True)
    (fun i _ _ => nofun) (fun x u _ j => ?_) (fun o u => ?_) (fun _ => avoids_none _) i
  · have early (b x) (t) (j : ∀ v ∈ t.1.2, ∀ k, |v k| ≤ 64) : Avoids (onBelow long)
        (fun r => Sum.elim (fun u => ∀ v ∈ u.2.1.2, ∀ k, |v k| ≤ 64) (fun _ => True) r.2)
        ((toRows s a rows).host (.inl (.inl x)) (.inl (b, t))) := by
      refine Avoids.map (P := fun r => r.2.1 = t.1) ?_ fun r e => show ∀ v ∈ r.2.1.2, _ from e ▸ j
      unfold oracles; split_ifs
      exacts [(avoids_widen _).map fun _ _ => rfl, rfl]
    rcases x with (x | d) | c <;> rcases u with ⟨_ | _, t⟩ | t
    · exact early _ _ _ j
    · exact early _ _ _ j
    · exact (avoids_widen _).map fun _ _ => trivial
    · exact j
    · obtain ⟨⟨b, _ | r⟩, t⟩ := t
      · trivial
      · exact ⟨decide_eq_false (not_not.2 ⟨r, d.2, j r rfl, rfl⟩), fun _ => trivial⟩
    · trivial
    · intro Γ _ b _ v hv k
      split_ifs at hv with box
      swap; · cases hv
      obtain rfl := Option.some.inj hv
      have := abs_le.1 (box k); have := abs_le.1 (c.centre.2 k)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact j
    · trivial
  · rcases u with _ | ⟨_ | _, t⟩ <;> trivial
theorem short_core (i) : Avoids long (fun _ => True) ((toCore exactly).run B i) := by
  refine avoids_run (c := fun _ => false) _ (fun _ => True) (fun i => (Avoids.map (P' := fun _ => True) (avoids_widen _) fun _ _ => trivial).map fun _ _ => trivial)
    (fun x u _ _ => ?_) (fun o u => ?_) (fun _ => avoids_none _) i
  · have early (b x) (t) : Avoids (onBelow long) (fun _ => True) ((toCore exactly).host (.inl (.inl x)) (.inl (b, t))) := by
      refine Avoids.map (P := fun _ => True) ?_ fun _ _ => trivial
      unfold oracles; split_ifs
      exacts [(avoids_widen _).map fun _ _ => trivial, trivial]
    rcases x with (x | d) | c <;> rcases u with ⟨_ | _, ⟨b, _ | c'⟩, t⟩ | t
    exacts [early .., early .., early .., early .., (avoids_widen _).map fun _ _ => trivial, trivial, trivial, trivial,
      ⟨decide_eq_false (not_not.2 ⟨c'.centre.1, d.2, fun k => (c'.centre.2 k).trans (by norm_num), rfl⟩), fun _ => trivial⟩,
      trivial, trivial, trivial, trivial, trivial, trivial]
  · rcases u with _ | ⟨_ | _, t⟩ <;> trivial

/-! ## Calls and hints -/
theorem pays_rows (d k g e : ℕ) (l : e ≤ d) :
    Pays (toRows s a rows) (Sum.elim (Signer.Call.rate d k g) fun _ => g) e (rate (Signer.Call.rate d k g) g) 0 0 := by
  have p := pays_core caps engine d k g e l
  refine ⟨fun i _ _ => trivial, ?_, ?_⟩
  · have early (b x) (t) : Whole.Costs (sided (Sum.elim (Signer.Call.rate d k g) fun _ => g) e)
        ((toRows s a rows).host (.inl (.inl x)) (.inl (b, t))) (x.rate d k g) := by
      refine costs_map ?_
      unfold oracles; split_ifs
      exacts [costs_map (Tamper.costs_widen (p.host x t.2)), trivial]
    rintro ((x | y) | c) (⟨_ | _, ⟨h, _ | c'⟩, t⟩ | t)
    exacts [early .., early .., early .., early .., costs_map (Tamper.costs_widen (p.host x t.2)), trivial, trivial, trivial,
      ⟨le_rfl, fun _ => trivial⟩, trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, trivial, trivial, trivial]
  · rintro y (_ | ⟨_ | _, t⟩) <;> trivial
variable {B} {n : ℕ}
theorem calls_rows (b : ∀ i, Asks (B i) n) (i) : Asks ((toRows s a rows).run B i) n := by
  simpa only [zero_add, add_zero] using
    (costs_run (pays_rows s a rows 1 1 1 0 zero_le_one) (fun i => costs_all (b i) staged_le) i).calls le_named
theorem calls_fresh {X} (b : ∀ i, Asks (X i) n) (i) : Law.Calls (onBelow Sign.Call.isOra) (Keygen.Back.fresh X i) n :=
  calls_toStatic (calls_toInner b) i
attribute [local irreducible] Leaves in
theorem hinted_fresh {X} (few : ∀ i, Leaves Key.Hinted (X i)) (i) : Leaves Key.Hinted (Keygen.Back.fresh X i) := by
  have none : Key.Hinted none := nofun
  have b (i) : Leaves Key.Hinted ((toInner exactly).run X i) := by
    refine leaves_passing (fun _ _ h => ?_) none few i; unfold Leaves; exact h
  refine leaves_passing (fun _ _ h => ?_) none b i; unfold Leaves; exact h
attribute [local irreducible] Leaves in
theorem hinted_rows (few : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted ((toRows s a rows).run B i) := by
  refine Key.leaves_run _ few (fun o t h => ?_) i
  rcases t with _ | ⟨_ | _, t⟩ <;> unfold Leaves
  exacts [nofun, nofun, h]
attribute [local irreducible] Leaves in
theorem hinted_core (few : ∀ i, Leaves Key.Hinted (B i)) (i) : Leaves Key.Hinted ((toCore exactly).run B i) := by
  refine Key.leaves_run _ few (fun o t h => ?_) i
  rcases t with _ | ⟨_ | _, t⟩ <;> unfold Leaves
  exacts [nofun, nofun, h]
end Graupel.Adaptive.After.Exact
