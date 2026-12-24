import Graupel.Adaptive.Keys.Proof.Counts
import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Proof.Counts
/-! # Under copies, after influenced keys: the calls below the layer front, the calls to the PRF, the hints and the rules -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_add costs_ite costs_via costs_sample)
open Graupel.Adaptive.After (pays_through leaves_through)
variable {E : Evaluator} {d g : ℕ} (S : Source) (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The layer front -/
section
variable {Z σ : Type} {V : Z → Type} {w : Z → ℕ} {ora : (z : Oracle) → Prog Z V z.Ans}
theorem costs_early (h : ∀ z, Whole.Costs w (ora z) d) (x : Move) : Whole.Costs w (early ora x) (if x.isOracle then d else g) := by
  cases x; exacts [h _, trivial, trivial, trivial]
end
theorem rate_moves : rate (fun x : Move => if x.isOracle then d else g) g = fun x : Call S => if isOracle x then d else g :=
  funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
theorem pays_front : Pays (front S F T N C) (rate (Resets.rate d g) g) 0 (fun x => if isOracle x then d else 7226 * g) (3 * d) 0 := by
  rw [← rate_moves]
  exact pays_through (by omega) (fun i => costs_map ((Resets.pays_front F T N C).1 i))
    (fun x s => costs_map (priced_fronting _ T N C _ x s.2)) fun x _ => costs_map (costs_early priced_ora x)
theorem fronted : Fronted := fun S _ F T N C _ q M b =>
  have all (d g i) := Signer.costs_run (pays_front (d := d) (g := g) S F T N C) (fun i => costs_of_two (b i).1 (b i).2) i
  ⟨fun i => Law.calls_mono ((all 1 0 i).calls fun
      | .inl (.inl x) => by simp only [Adaptive.After.rate, Resets.rate, isOra, onBelow, Sum.elim_inl]; cases x.isOra <;> simp
      | .inl (.inr _) | .inr _ => le_rfl) (by omega),
    fun i => Law.calls_mono ((all 0 1 i).calls fun
      | .inl (.inl x) => by simp only [Adaptive.After.rate, Resets.rate, isOra, onBelow, Sum.elim_inl]; cases x.isOra <;> simp
      | .inl (.inr _) | .inr _ => le_rfl) (by omega)⟩
attribute [local irreducible] Leaves in
/-- No layer lets a signature with more than 55 hints through. -/
theorem hinted : Hinted := fun S E F T N C A i => by
  have none : Key.Hinted none := nofun
  have few (f : Bytes × Sig) : Key.Hinted (if weight f.2.h ≤ 55 then some f else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((front S F T N C).run A i) :=
    leaves_through (P := fun _ => True) (fun f _ => few f) none (fun _ => leaves_true _) i
  have b (i) : Leaves Key.Hinted ((imitate S F T N C).run ((front S F T N C).run A) i) := leaves_through (fun _ => id) none a i
  exact leaves_through (fun _ => id) none b i

/-! ## The reduction to the PRF -/
section
variable {Z σ : Type} {V : Z → Type} {w : Z → ℕ} {ora : (z : Oracle) → Prog Z V z.Ans} (h : ∀ z, Whole.Costs w (ora z) 0)
include h
theorem costs_routed {α : Type} (p : Prog Oracle Oracle.Ans α) : Whole.Costs w (p.via ora) 0 := by
  refine costs_via (w := fun _ => 0) h ?_
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem costs_verdict (r : Rule E) (f s) : Whole.Costs w (verdict C ora r f s) 0 :=
  have more {α β : Type} {p : Prog Z V α} {f : α → Prog Z V β} (a : Whole.Costs w p 0) (b : ∀ y, Whole.Costs w (f y) 0) :
    Whole.Costs w (p >>= f) 0 := costs_add a b
  costs_map (more (more (more (more (h _) fun _ => more (h _) fun _ => trivial) fun _ => more (h _) fun _ => trivial)
    fun _ => more (h _) fun _ => trivial) fun _ => trivial)
theorem costs_answering {answer : Secrets → (x : Graupel.Call E) → σ → Prog Z V (x.Ans × σ)}
    (h' : ∀ p x u, Whole.Costs w (answer p x u) (callRate 0 g x)) (x s) :
    Whole.Costs w (answering S F T N C ora answer x s) (if isOracle x then 0 else 14504 * g) := by
  obtain ⟨s, u⟩ := s
  rcases x with (x | c) | c
  · exact costs_ite (fun _ => costs_map (costs_hosting C h h' x _)) (costs_map (costs_early h x))
  · trivial
  · exact costs_ite (fun _ => trivial) (costs_map (costs_sample _))
end
theorem pays_toPrf (r) : Pays (toPrf S F T N C r) (fun _ => 1) 0 (fun x => if isOracle x then 0 else 14504 * 1) 0 0 := by
  have side (z : Oracle) : Whole.Costs (sided (fun _ : PrfCall => 1) 0)
      (call (Sum.inr z) : Prog _ (Two PrfCall.Ans Oracle.Ans) _) 0 := costs_call _ le_rfl
  refine ⟨fun _ => costs_map (costs_map (costs_routed side _)), fun x s => ?_, fun _ _ => costs_verdict C side ..⟩
  dsimp only [toPrf]
  refine costs_answering S F T N C side ?_ x s
  rintro p (z | x | ⟨j, x⟩) u
  exacts [costs_map (side z), trivial, costs_map (costs_keyed F C (fun c => costs_call (Sum.inl c) le_rfl) ..)]
theorem keyed : Keyed := fun S _ F T N C _ q M r b => Law.calls_mono
  ((Signer.costs_run (pays_toPrf S F T N C r) (fun i => costs_of_two (b i).1 (b i).2) ()).calls fun _ => le_rfl) (by omega)

/-! ## The rules -/
theorem later : Later := fun S E F T N C A r r' h => by
  refine on_le Oracle.dist (fun _ s t => s = t) (fun _ _ _ l => avg_le_avg fun y _ => l _ _ _ rfl) ?_ ?_ A
  · rintro g x s _ F F' rfl l; exact avg_le_avg fun y _ => l _ _ _ rfl
  · rintro g f s _ rfl
    simp only [verdict, fixed_map]
    refine (avg_true _).symm.trans_le (le_of_le_of_eq ?_ (avg_true _))
    rw [avg_map, avg_map]
    refine avg_le_avg fun ok _ => indB_le fun c => ?_
    rw [decide_eq_true_eq] at c ⊢
    exact ⟨c.1, c.2.1, c.2.2.1, mt (h _ _ _) c.2.2.2.1, c.2.2.2.2⟩
end Graupel.Resets.After
