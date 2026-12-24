import Graupel.Adaptive.Whole.Proof.MirrorCount
import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Adaptive.Whole.Proof.SignCount
import Graupel.Resets.Proof.Plan
/-! # Graupel under copies: the calls below the layer front, the calls to the PRF, and the hints -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each costs_via
  costs_serve)
variable {E : Evaluator} {α β : Type} {d g : ℕ}

/-! ## The layer front -/
/-- An oracle call below weighs d, and another request weighs g. -/
def rate (d g : ℕ) (x : Wide.Call E) : ℕ := if x.isOra then d else g
abbrev Priced (d g : ℕ) (p : Lower E α) (n : ℕ) : Prop := Whole.Costs (sided (rate d g) 0) p n
theorem priced_ora (z : Oracle) : Priced (E := E) d g (wide (.ora z)) d := costs_call _ le_rfl
theorem priced_wide (x : Wide.Call E) (h : x.isOra = false := by rfl) : Priced d g (wide x) g :=
  costs_call _ (by simp only [rate, sided, Sum.elim_inl, h]; rfl)
theorem priced_along {γ : Type} {L : ByAttempt β} {f : Attempt → β → Lower E (Option γ)} (h : ∀ a v, Priced d g (f a v) g) :
    Priced d g (along L f) (56 * g) := costs_each fun _ => costs_elim trivial (h _)
theorem priced_tidy (W : Wide.Content E) : Priced d g (tidy W) (7224 * g) := by
  have a : W.I.sort.length ≤ 56 := by simpa using card_le_univ W.I
  have b : W.t.signers.sort.length ≤ 128 := by simpa using card_le_univ W.t.signers
  refine costs_le (costs_forM (fun _ => priced_wide _) _) (fun _ => costs_forM (n := 128 * g) (fun _ =>
    (costs_forM (fun _ => priced_wide _) _).mono (Nat.mul_le_mul_right _ b)) _) ?_
  have := Nat.mul_le_mul_right g a; have := Nat.mul_le_mul_right (128 * g) a
  omega
/-- A step makes at most 7,226 requests, and no oracle call. -/
theorem priced_thin (P : Falls.Wide.Setting E) (q : Thin E) (r x) : Priced d g (thin P q r x) (7226 * g) := by
  unfold thin; dsimp only
  repeat' first
    | exact trivial
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | with_reducible refine costs_elim ?_ fun _ => ?_
    | (with_reducible first | apply Falls.costs_next | apply costs_then
       · first
         | exact priced_wide _ | exact costs_map (priced_wide _) | exact priced_tidy _
         | exact priced_along fun _ _ => priced_wide _
       · omega
       try intro _)
    | split
variable (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem priced_fronting (table : Table) (x : Move) (l : List (Thin E)) :
    Priced d g (fronting F T N C table x l) (if x.isOracle then d else 7226 * g) := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact costs_map (priced_ora z)
  · exact costs_ite (fun _ => costs_then (m := 7226 * g) (priced_wide _) (by omega)) trivial
  · trivial
  · simp only [fronting]
    cases l[p]? with
    | none => trivial
    | some q => exact costs_ite (fun _ => costs_map (priced_thin ..)) trivial
theorem pays_front : Pays (front F T N C) (rate d g) 0 (fun x => if x.isOracle then d else 7226 * g) (3 * d) 0 :=
  ⟨fun _ => costs_le (priced_ora _) (fun _ => costs_add (priced_ora _) fun _ => costs_add (m := 0) (priced_ora _) fun _ => trivial)
    (by omega), fun x s => costs_map (priced_fronting F T N C s.1 x s.2), fun _ _ => trivial⟩
theorem fronted : Fronted := fun _ F T N C _ q M b =>
  have all (d g i) := Signer.costs_run (pays_front (d := d) (g := g) F T N C) (fun i => costs_of_two (b i).1 (b i).2) i
  ⟨fun i => Law.calls_mono ((all 1 0 i).calls fun x => by unfold rate; cases x.isOra <;> simp) (by omega),
    fun i => Law.calls_mono ((all 0 1 i).calls fun x => by unfold rate; cases x.isOra <;> simp) (by omega)⟩
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted : Hinted := fun E F T N C A i => by
  have few (f : Bytes × Sig) : Key.Hinted (if weight f.2.h ≤ 55 then some f else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((front F T N C).run A i) := by
    refine Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) (fun f _ _ => ?_) i; exact few f
  have b (i) : Leaves Key.Hinted ((Wide.imitate F T N C).run ((front F T N C).run A) i) := by
    refine Key.leaves_run _ a (fun _ _ h => ?_) i; exact h
  refine Key.leaves_run (Sums.toSign E T) b (fun _ _ h => ?_) i; exact h

/-! ## The reduction to the PRF -/
section
variable {Z σ : Type} {V : Z → Type} {w : Z → ℕ} {ora : (z : Oracle) → Prog Z V z.Ans} (h : ∀ z, Whole.Costs w (ora z) 0)
theorem rated_begin (s : State E) (x : Start) : Rated 0 g (begin s x) g :=
  costs_ite (fun _ => costs_le (rated_hash _) (fun _ => costs_add (rated_coins ..) fun _ =>
    costs_add (m := 0) (rated_oracle _) fun _ => trivial) (by omega)) trivial
include h
theorem costs_opening : Whole.Costs w (opening F T N C ora) 0 :=
  costs_map (costs_via (w := fun _ => 0) h (Whole.costs_of_calls (d := 0) (n := 3) (c := fun _ => true)
    (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => le_rfl))
theorem costs_verdict (k f s) : Whole.Costs w (verdict F C ora k f s) 0 :=
  have more {α β : Type} {p : Prog Z V α} {f : α → Prog Z V β} (a : Whole.Costs w p 0) (b : ∀ y, Whole.Costs w (f y) 0) :
    Whole.Costs w (p >>= f) 0 := costs_add a b
  costs_map (more (more (more (more (h _) fun _ => more (h _) fun _ => trivial) fun _ => more (h _) fun _ => trivial)
    fun _ => more (h _) fun _ => trivial) fun _ => trivial)
theorem costs_hosting {answer : Secrets → (x : Call E) → σ → Prog Z V (x.Ans × σ)}
    (h' : ∀ p x u, Whole.Costs w (answer p x u) (callRate 0 g x)) (x s) :
    Whole.Costs w (hosting C ora answer x s) (if x.isOracle then 0 else 14504 * g) := by
  obtain ⟨s, u⟩ := s
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact costs_map (h z)
  · exact costs_ite (fun _ => trivial) (costs_then (m := 14504 * g) (costs_serve (h' _) (rated_begin ..) _) (by omega))
  · trivial
  · simp only [hosting]
    cases s.procs[p]? with
    | none => trivial
    | some q => exact costs_ite (fun _ => costs_then (m := 14504 * g) (costs_serve (h' _) (rated_step ..) _) (by omega)) trivial
end
theorem pays_toPrf (k) : Pays (toPrf F T N C k) (fun _ => 1) 0 (fun x => if x.isOracle then 0 else 14504 * 1) 0 0 := by
  have side (z : Oracle) : Whole.Costs (sided (fun _ : PrfCall => 1) 0)
      (call (Sum.inr z) : Prog _ (Two PrfCall.Ans Oracle.Ans) _) 0 := costs_call _ le_rfl
  refine ⟨fun _ => costs_map (costs_opening F T N C side), fun x s => ?_, fun _ _ => costs_verdict F C side ..⟩
  dsimp only [toPrf]
  refine costs_hosting C side ?_ x s
  rintro p (z | x | ⟨j, x⟩) u
  exacts [costs_map (side z), trivial, costs_map (costs_keyed F C (fun c => costs_call (Sum.inl c) le_rfl) ..)]
theorem keyed : Keyed := fun _ F T N C _ q M k b => Law.calls_mono
  ((Signer.costs_run (pays_toPrf F T N C k) (fun i => costs_of_two (b i).1 (b i).2) ()).calls fun _ => le_rfl) (by omega)
end Graupel.Resets
