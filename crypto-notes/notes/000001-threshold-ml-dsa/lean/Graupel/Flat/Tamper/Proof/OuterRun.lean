import Graupel.Flat.Proof.Outer.All
import Graupel.Flat.Tamper.Proof.Plan
open Common.Hop
/-! # Flat Graupel after a choice and a change: the game as code on its oracles -/
noncomputable section
namespace Graupel.Flat.Tamper.Outward
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Flat.Outside (Scene conf host opening_via host_via)
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc fixed_sample)
open Graupel.Out (serve_onto)
open Graupel.Tamper (Change Short)
open Keygen (hide fill Reply)
open scoped ENNReal
attribute [local irreducible] Short
variable {Z Z' σ τ β : Type} {V : Z → Type} {V' : Z' → Type} (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ)
  (C : Finset Party)

/-- Whether the choice is still open, the verdict of the test at the change, and the scene. -/
abbrev Stage (σ : Type) := Option Unit × Option Bool × Scene F T N σ
abbrev Host (Z : Type) (V : Z → Type) (σ : Type) := (x : Move (scheme F T N)) → Scene F T N σ → Prog Z V (x.Reply × Scene F T N σ)
def shift (d : Change) (W : WMatrix) (s : Scene F T N σ) : Scene F T N σ :=
  (board F T N C d (ringElement s.2.1.ok) W s.1, d.moved s.2.1, s.2.2)
def renew (y : Values) (s : Scene F T N σ) : Scene F T N σ := (({ s.1.1 with pub := fill y.1 s.1.1.pub }, s.1.2), put s.2.1 y, s.2.2)
section
variable (ora : (z : Oracle) → Prog Z V z.Ans) (h : Host F T N Z V σ)
def readW (d : Change) (t : Table) : Prog Z V WMatrix := ora (.inl (.inr (place d F.name t)))
def both : (x : Keygen.Call G F T N) → Stage F T N σ → Prog Z V (Reply G F T N x × Stage F T N σ)
  | .inl (.inl x), s => if (s.1.isNone ∧ s.2.1.isSome) ∨ x.isOracle then (fun r => (r.1, s.1, s.2.1, r.2)) <$> h x s.2.2
      else pure (refusal F T N x, s)
  | .inl (.inr d), s => if s.1.isNone ∧ s.2.1.isNone then
      (fun W => ((), s.1, some (decide (Short (d.moved s.2.2.2.1))), shift F T N C d W s.2.2)) <$> readW F ora d s.2.2.1.1.pub
      else pure ((), s)
  | .inr c, s => if s.1.isSome then (fun y => (some y.1, none, s.2.1, renew F T N y s.2.2)) <$> sample (G.draw c s.2.2.2.1)
      else pure (none, s)
def ended (last : Forgery types → Scene F T N σ → Prog Z V β) (lost : β) (a : Forgery types) (s : Stage F T N σ) : Prog Z V β :=
  s.2.1.elim (pure lost) fun passed => (if passed then · else lost) <$> last a s.2.2
def begun (u : σ) : Prog Z V (Given E × Stage F T N σ) := (fun y => (hide y.1, some (), none, y.2)) <$> Outside.opening F T N C ora u
/-- The run up to the last step. -/
def stage (u : σ) (A : Keygen.Adversary G F T N) : Prog Z V (Forgery types × Stage F T N σ) :=
  begun F T N C ora u >>= fun y => (A y.1).serve (both G F T N C ora h) y.2
theorem play_stage (u : σ) (l : Forgery types → Stage F T N σ → Prog Z V β) (A) :
    play (begun F T N C ora u) (both G F T N C ora h) l A = stage G F T N C ora h u A >>= fun r => l r.1 r.2 := by
  simp only [play, stage, then_assoc]
variable (r : (z : Z) → Prog Z' V' (V z))
theorem both_via (x s) : (both G F T N C ora h x s).via r =
    both G F T N C (fun z => (ora z).via r) (fun x s => (h x s).via r) x s := by
  rcases x with (x | d) | c <;> simp only [both, via_ite, Hop.via_map, Hop.via_pure, via_sample]
  rfl
theorem ended_via (last : Forgery types → Scene F T N σ → Prog Z V β) (lost a s) :
    (ended F T N last lost a s).via r = ended F T N (fun a s => (last a s).via r) lost a s := by
  obtain ⟨_, _ | _, s⟩ := s
  exacts [rfl, Hop.via_map ..]
theorem begun_via (u : σ) : (begun F T N C ora u).via r = begun F T N C (fun z => (ora z).via r) u := by
  simp only [begun, Hop.via_map, opening_via]
theorem stage_via (u : σ) (A) : (stage G F T N C ora h u A).via r =
    stage G F T N C (fun z => (ora z).via r) (fun x s => (h x s).via r) u A := by
  simp only [stage, Hop.via_bind, Hop.via_serve, begun_via, both_via]
theorem stage_onto {h' : Host F T N Z V τ} (π : σ → τ)
    (e : ∀ x s, (fun r => (r.1, r.2.1, r.2.2.1, π r.2.2.2)) <$> h x s = h' x (s.1, s.2.1, π s.2.2)) (u A) :
    (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, π r.2.2.2.2.2)) <$> stage G F T N C ora h u A =
      stage G F T N C ora h' (π u) A := by
  simp only [stage, begun, Outside.opening, map_then, then_map]
  refine congrArg _ (funext fun y => serve_onto (H := both G F T N C ora h)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, π s.2.2.2.2)) (fun x s => ?_) _ _)
  rcases x with (x | d) | c <;> simp only [both] <;> split_ifs <;> try rfl
  · rw [← e, map_twice, map_twice]
  all_goals exact map_twice ..
end
theorem replaying_eq {Q' α : Type} {R' : Q' → Type} (ν : (z : Z) → PMF (V z))
    (ora : (z : Oracle) → Prog (Q' ⊕ Z) (Two R' V) z.Ans) (lost : α) (answer) (start : σ) (last) :
    replaying G F T N C ν ora lost answer start last = ⟨Stage F T N σ, Z, V, ν, fun _ => begun F T N C ora start,
      both G F T N C ora (host F T N ora answer), ended F T N (fun f g => last f (conf F T N g) g.2.2) lost⟩ := by
  unfold replaying IdealKeygen.drawn
  dsimp only
  congr 1
  · exact funext fun _ => map_twice ..
  funext x ⟨a, b, s⟩
  rcases x with (x | d) | c
  · by_cases o : x.isOracle
    · exact ((if_pos (Or.inr o)).trans ((congrArg _ (if_pos (Or.inr o))).trans (map_twice ..))).trans (if_pos (Or.inr o)).symm
    · rcases a with _ | _
      swap; · exact (if_neg (by simpa using o)).trans (if_neg (by simpa using o)).symm
      rcases b with _ | _
      · exact ((if_pos (Or.inl rfl)).trans (congrArg _ (if_neg (by simpa using o)))).trans (if_neg (by simpa using o)).symm
      · exact (map_twice ..).trans rfl
  · rcases a with _ | _ <;> rcases b with _ | _ <;> try rfl
    exact ((map_twice ..).trans (map_twice ..)).trans rfl
  · rcases a with _ | _ <;> rfl
/-- A relation on scenes that the steps, the draw and the change keep. -/
theorem both_step (g : (z : Z) → V z) {ora : (z : Oracle) → Prog Z V z.Ans} {h : Host F T N Z V σ} {h' : Host F T N Z V τ}
    (Rel : Scene F T N σ → Scene F T N τ → Prop) (same : ∀ s t, Rel s t → s.1.1 = t.1.1 ∧ s.2.1 = t.2.1)
    (step : ∀ x s t (X X' : _ → ℝ≥0∞), Rel s t → (∀ r s' t', Rel s' t' → X (r, s') ≤ X' (r, t')) →
      avg (fixed g (h x s)) X ≤ avg (fixed g (h' x t)) X')
    (drawn : ∀ y s t, Rel s t → Rel (renew F T N y s) (renew F T N y t))
    (moved : ∀ d W s t, Rel s t → Rel (shift F T N C d W s) (shift F T N C d W t)) (x s t) (X X' : _ → ℝ≥0∞)
    (u : s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Rel s.2.2 t.2.2)
    (le : ∀ r s' t', s'.1 = t'.1 ∧ s'.2.1 = t'.2.1 ∧ Rel s'.2.2 t'.2.2 → X (r, s') ≤ X' (r, t')) :
    avg (fixed g (both G F T N C ora h x s)) X ≤ avg (fixed g (both G F T N C ora h' x t)) X' := by
  obtain ⟨a, b, s⟩ := s; obtain ⟨_, _, t⟩ := t; obtain ⟨rfl, rfl, u⟩ := u
  obtain ⟨e, e'⟩ := same s t u
  rcases x with (x | d) | c <;> simp only [both, ← e, ← e'] <;> split_ifs
  any_goals exact (avg_pure ..).trans_le ((le _ _ _ ⟨rfl, rfl, u⟩).trans_eq (avg_pure ..).symm)
  all_goals rw [fixed_map, fixed_map, avg_map, avg_map]
  · exact step x s t _ _ u fun r s' t' v => le _ _ _ ⟨rfl, rfl, v⟩
  · exact avg_le_avg fun W _ => le _ _ _ ⟨rfl, rfl, moved d W s t u⟩
  · exact avg_le_avg fun y _ => le _ _ _ ⟨rfl, rfl, drawn y s t u⟩
theorem ended_le (g : (z : Z) → V z) {l : Forgery types → Scene F T N σ → Prog Z V Bool} {l' : Forgery types → Scene F T N τ → Prog Z V Bool}
    {a s t} (e : s.2.1 = t.2.1) (le : fixed g (l a s.2.2) true ≤ fixed g (l' a t.2.2) true) :
    fixed g (ended F T N l false a s) true ≤ fixed g (ended F T N l' false a t) true := by
  obtain ⟨_, b, s⟩ := s; obtain ⟨_, _, t⟩ := t; obtain rfl : b = _ := e
  rcases b with _ | _ | _
  · exact le_rfl
  · simp [ended]
  · exact (congrArg (fixed g · true) (id_map _)).trans_le (le.trans_eq (congrArg (fixed g · true) (id_map _)).symm)
end Graupel.Flat.Tamper.Outward
