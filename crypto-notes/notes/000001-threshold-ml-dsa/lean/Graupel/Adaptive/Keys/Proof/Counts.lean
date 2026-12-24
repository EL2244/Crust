import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Whole.Proof.MirrorCount
/-! # After influenced keys: the calls below the layer front, and the hints -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Proof.Whole (sided costs_call costs_map costs_ite costs_elim costs_drawn costs_via)
variable {E : Evaluator} {S : Source} {F : Primitives E} {T N d g : ℕ}

theorem priced_fronting (x : Move (scheme F T N)) (s : Holding F T N) (m : ℕ) (hx : ¬ x.isOracle) (hs : s.Named) :
    ∃ n ≤ potential d g s.log.Corrupt s.notes (m + 1), Falls.Priced d g (fronting F T N x s) n ∧ Leaves (fun y => y.2.Named ∧
      n + potential d g y.2.log.Corrupt y.2.notes m ≤ potential d g s.log.Corrupt s.notes (m + 1)) (fronting F T N x s) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  case step =>
    have stay : 7226 * g + potential d g s.log.Corrupt s.notes m ≤ potential d g s.log.Corrupt s.notes (m + 1) :=
      potential_step (by omega) (by omega)
    refine ⟨7226 * g, by omega, costs_ite (fun _ => costs_map (costs_elim trivial fun _ => costs_drawn fun _ => Falls.priced_thin ..)) trivial, ?_⟩
    have c (o n) : (s.log.add (.step i run x o n)).Corrupt = s.log.Corrupt := funext fun j => by simp [Log.Corrupt, Log.add]
    have named (t : State E) (e : t.secrets = (s.state i).secrets) (j) : (update s.state i t j).secrets.id = j := by
      by_cases q : j = i
      · subst q; rw [update_self, e, hs]
      · rw [update_of_ne q, hs]
    unfold fronting; dsimp only; split_ifs
    · cases input (s.state i).secrets x with
      | none => exact ⟨named _ rfl, (congrArg (7226 * g + potential d g · s.notes m) (c ..)).trans_le stay⟩
      | some y => exact fun string => leaves_bind (grows_thin ..) fun r h =>
          ⟨named _ h.1, (congrArg (7226 * g + potential d g · r.2.2 m) (c ..)).trans_le (potential_grows h.2)⟩
    · exact ⟨hs, stay⟩
  all_goals exact Falls.priced_fronting _ s m hx hs
/-- The potential with no corruption and no notes, which bounds the one at the change. -/
def most (d g m : ℕ) : ℕ := 16384 * m * d + (7226 * m + 128 * (7505 * m)) * g
theorem most_step (m) : g + most d g m ≤ most d g (m + 1) := by unfold most; nlinarith [Nat.zero_le d, Nat.zero_le g]
theorem empty_le (bad : Party → Prop) (m) : potential (E := E) d g bad ⟨fun _ _ => none, fun _ => [], [], []⟩ m ≤ most d g m := by
  have w : spare bad ≤ 128 := (card_le_univ _).trans (by simp)
  have := Nat.mul_le_mul_right g (Nat.add_le_add_left (Nat.mul_le_mul_right (7505 * m) w) (7226 * m))
  simp only [most, potential, Notes.due, Notes.load, List.length_nil, ite_self, sum_const_zero, add_zero, mul_zero, zero_add]
  omega
theorem leaves_via' {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (r : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R α}
    (l : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun v _ => ih v (l v)
theorem calls_front {A : Adversary S F T N} {q M : ℕ} (b : Bounded F T N A q M) (c : (Wide.Call E ⊕ Change) ⊕ S.Choice → Bool) (d g : ℕ)
    (mark : ∀ x, (c x).toNat = if isOra S x then d else g) (i) :
    Law.Calls c ((front S F T N).run A i) (3 * d + (d * q + most d g M)) := by
  have wide' {α : Type} {p : Lower E α} {n} (h : Falls.Priced d g p n) : Law.Calls (onBelow c) (p.via (widen (D' := Change) (C := S.Choice))) n :=
    (costs_widen (g := g) h).calls fun | .inl (.inl (.inl _)) | .inl (.inl (.inr _)) | .inl (.inr _) => (mark _).le | .inr e => e.elim
  have one (z : Query) : Falls.Priced d g (wide (E := E) (.ora z)) d := costs_call _ le_rfl
  let Φ : (front S F T N).σ → ℕ → ℕ | .inl _, m => most d g m | .inr s, m => potential d g s.2.log.Corrupt s.2.notes m
  let Inv : (front S F T N).σ → Prop | .inl _ => True | .inr s => s.2.Named
  refine calls_aside _ (Law.calls_bind.2 (Out.Mu.spends_more (k := 3 * d) (P := fun y : Given E × (front S F T N).σ => ∃ t, y.2 = .inl t)
    (Law.calls_map.2 (wide' (costs_map (Whole.costs_le (one _) (fun _ => Whole.costs_add (one _) fun _ =>
      Whole.costs_add (m := 0) (one _) fun _ => trivial) (by omega))))) (leaves_map _ fun _ => ⟨_, rfl⟩) (Nat.le_add_right ..)
    fun y j ⟨t, h⟩ u => ?_))
  refine calls_le (m := 0) (calls_paid (h := (front S F T N).host) Inv Φ d ?_ ?_ (b y.1).1 (b y.1).2 y.2 (h ▸ trivial)) (fun r => ?_) ?_
  · rintro (((z | _ | _ | _) | _) | _) (s | s) hx <;> try cases hx
    all_goals exact ⟨Law.calls_map.2 (wide' (costs_map (one z))), fun _ => rfl⟩
  · have stay (s : (front S F T N).σ) (m) : 0 + Φ s m ≤ Φ s (m + 1) := by
      rw [Nat.zero_add]
      rcases s with _ | s
      exacts [(Nat.le_add_left ..).trans (most_step m), (Nat.le_add_left ..).trans (potential_step (Nat.le_succ _) (Nat.le_add_right ..))]
    have pay (m) : g ≤ most d g (m + 1) := (Nat.le_add_right ..).trans (most_step m)
    have wait (x : Move (scheme F T N)) (hx : ¬ x.isOracle) (w) : Falls.Priced d g (waiting F T N x w) g := by
      rcases x with z | _ | i | ⟨_, x⟩
      exacts [(hx rfl).elim, trivial, costs_ite (fun _ => costs_map (Falls.priced_wide _)) trivial, x.elim]
    rintro ((x | y) | y) (⟨_ | _, w⟩ | s) m hx hs
    · exact ⟨g, pay m, Law.calls_map.2 (wide' (wait x hx w)), leaves_map _ fun _ => ⟨trivial, most_step m⟩⟩
    · exact ⟨g, pay m, Law.calls_map.2 (wide' (wait x hx w)), leaves_map _ fun _ => ⟨trivial, most_step m⟩⟩
    · obtain ⟨n, a, b, c⟩ := priced_fronting (d := d) (g := g) x s.2 m hx hs
      exact ⟨n, a, Law.calls_map.2 (wide' b), leaves_bind (leaves_via' _ c) fun _ => id⟩
    · exact ⟨0, Nat.zero_le _, trivial, hs, stay (.inl (false, w)) m⟩
    · exact ⟨g, pay m, ⟨(mark _).le, fun _ => trivial⟩, fun _ => ⟨fun _ => rfl, (Nat.add_le_add_left (empty_le ..) g).trans (most_step m)⟩⟩
    · exact ⟨0, Nat.zero_le _, trivial, hs, stay (.inr s) m⟩
    · exact ⟨g, pay m, ⟨(mark _).le, fun _ => trivial⟩, fun _ => ⟨trivial, most_step m⟩⟩
    · exact ⟨0, Nat.zero_le _, trivial, hs, stay (.inl (true, w)) m⟩
    · exact ⟨0, Nat.zero_le _, trivial, hs, stay (.inr s) m⟩
  · rcases r.2 with _ | ⟨_ | _, _⟩ <;> trivial
  · rw [h]; simp only [Φ]; omega
theorem fronted : Fronted := fun _ _ _ _ _ _ q M _ _ _ b =>
  ⟨fun i => Law.calls_mono (calls_front b _ 1 0 (fun x => by cases isOra _ x <;> rfl) i) (by unfold most; omega),
    fun i => Law.calls_mono (calls_front b _ 0 1 (fun x => by cases isOra _ x <;> rfl) i) (by unfold most; omega)⟩
theorem leaves_through {I I' Q Q' α α' C D D' Z σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
    {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {out : α → α'} {lost} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early store}
    {down : D → D'} {move} {P : α → Prop} {P' : α' → Prop} (h : ∀ a, P a → P' (out a)) (u : P' lost) {A} (v : ∀ i, Leaves P (A i)) (i) :
    Leaves P' ((through (C := C) ν host out lost first early store down move).run A i) := by
  refine Key.leaves_run _ v ?_ i
  rintro f (_ | ⟨_ | _, _⟩) w; exacts [u, u, h f w]
attribute [local irreducible] Leaves in
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted : Hinted := fun S E F T N A i => by
  have none : Key.Hinted none := nofun
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((front S F T N).run A i) :=
    leaves_through (P := fun _ => True) (fun f _ => few f) none (fun _ => leaves_true _) i
  have b (i) : Leaves Key.Hinted ((imitate S F T N).run ((front S F T N).run A) i) := leaves_through (fun _ => id) none a i
  exact leaves_through (fun _ => id) none b i
end Graupel.Adaptive.After
