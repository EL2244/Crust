import Graupel.Turns.Crew.Proof.Costs
import Graupel.Turns.Whole.Proof.Hosting
import Graupel.Turns.Whole.Statement.Costs
/-! # Graupel with tokens: the calls in a party's step, and the layers that play the whole game -/
noncomputable section
namespace Graupel.Turns.Whole.Priced
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_elim costs_each costs_via
  costs_serve costs_drawn)
open Crew (Approval costs_run)
variable {Q P α β : Type} {R : Q → Type} {V : P → Type} {E : Evaluator} {a d e n : ℕ}

/-- An oracle call weighs d, a value of the PRF weighs e, an approval value weighs a, and the hash is free. -/
def rate (d e a : ℕ) : Call E ⊕ Extra → ℕ
  | .inl x => Graupel.callRate d e x | .inr (.mask _) => d | .inr (.hash _) => 0 | .inr (.prf ..) => e | .inr (.approval ..) => a
abbrev Rate (d e a : ℕ) (p : Code E β) (n : ℕ) : Prop := Proof.Whole.Costs (rate d e a) p n
theorem rate_old {p : Graupel.Code E β} (h : Rated d e p n) : Rate d e a (old p) n := costs_via (fun _ => costs_call _ le_rfl) h
theorem rate_among {D : Finset Party} {g : Party → Code E Key} (h : ∀ j, Rate d e a (g j) n) : Rate d e a (among D g) (128 * n) :=
  costs_each fun _ => costs_ite (fun _ => costs_map (h _)) trivial
variable (Z : Sizes) (p : Secrets) (S : Finset Party)
theorem rate_pad (g x) : Rate d e a (padResponse (E := E) p S g x) (128 * e) :=
  costs_map (costs_each fun _ => costs_ite (fun _ => costs_call _ le_rfl) trivial)
theorem rated_commit (string rid b c) : Rated d e (commitW (E := E) p S string rid b c) (d + 131 * e) := by
  unfold commitW; dsimp only
  repeat' first
    | exact costs_pure
    | (apply rated_next; · first | exact rated_oracle _ | exact rated_coins .. | exact rated_pad ..
       · omega
       intro _)
theorem rate_lock (rid view b k) : Rate d e a (shareLock (E := E) p S rid view b k) (5 * d + 130 * e) := by
  unfold shareLock; dsimp only
  repeat' first
    | exact costs_pure
    | (apply costs_next
       · first
         | exact rate_old (rated_hash _) | exact rate_old (rated_coins ..) | exact rate_old (rated_pad ..)
         | exact rate_old (costs_each fun _ => rated_oracle _) | exact rate_old (costs_each fun _ => rated_hash _)
         | exact costs_call (n := e) _ le_rfl
       · omega
       intro _)
theorem rate_response (s1 view b k) : Rate d e a (shareResponse (E := E) Z p S s1 view b k) (129 * e) :=
  costs_ite (fun _ => costs_le (n := 0) (costs_call _ le_rfl) (fun _ => costs_map (rate_pad ..)) (by omega))
    (costs_le (rate_old (rated_hash _)) (fun _ => costs_add (rate_old (rated_coins ..)) fun _ => costs_map (rate_pad ..)) (by omega))
theorem rate_keys (x) : Rate d e a (maskKeys (E := E) p x) (128 * e + 128 * a) :=
  costs_add (rate_among fun _ => costs_call _ le_rfl) fun _ => costs_map (rate_among fun _ => costs_call _ le_rfl)
/-- A step makes at most 8,960 oracle calls, and reads at most 7,336 values of the PRF and 128 approval values. -/
theorem rate_step (s : State E) (r x) : Rate d e a (step Z s r x) (8960 * d + 7336 * e + 128 * a) := by
  have low {β : Type} {q : Graupel.Code E β} {k} (h : Rated d e q k) : Rate d e a (old q) k := rate_old h
  unfold step; dsimp only
  repeat' first
    | exact costs_pure
    | with_reducible refine costs_ite (fun _ => ?_) ?_
    | with_reducible apply low
    | (with_reducible apply costs_drawn; intro _)
    | (with_reducible first | apply costs_next | apply costs_then
       · first
         | exact rated_oracle _ | exact rated_hash _ | exact rated_coins ..
         | exact rate_old (rated_hash _) | exact rate_old (rated_digest ..)
         | exact rate_old (rated_openAll _ (fun _ _ => rated_oracle _) _ _)
         | exact costs_mapM fun _ => rated_hash _
         | exact rated_forEach fun _ _ => rated_commit ..
         | exact rated_forEach fun _ _ => rated_shareValue ..
         | exact rated_streams ..
         | exact rated_forEach fun _ _ => costs_add (rated_openAll _ (fun _ _ => rated_oracle _) ..) fun y =>
             Option.rec costs_pure (fun _ => costs_map (rated_pick ..)) y
         | exact costs_call (n := 0) _ le_rfl
         | exact rate_keys ..
         | exact rate_among (n := e) fun _ => costs_call _ le_rfl
         | exact rate_among (n := a) fun _ => costs_call _ le_rfl
         | exact costs_each (n := d) fun _ => costs_elim costs_pure fun _ => costs_map (costs_call _ le_rfl)
         | exact costs_each fun _ => costs_elim costs_pure fun _ => costs_map (rate_lock ..)
         | exact rate_response ..
       · omega
       try intro _)
    | split
variable {Z} {F : Primitives E} {C : Finset Party} {w : Q → ℕ} {ora : (z : Oracle) → Prog Q R z.Ans}
  {hidden : (c : PairCall) → Prog Q R c.Ans} {approval : Secrets → Party → Approval → Prog Q R Key}
theorem costs_routed (h₀ : ∀ z, Proof.Whole.Costs w (ora z) d) (h₁ : ∀ i j x, Proof.Whole.Costs w (hidden ((min i j, max i j), x)) e)
    (h₂ : ∀ p j x, Proof.Whole.Costs w (approval p j x) a) (x) : Proof.Whole.Costs w (routed F C ora hidden approval p x) (rate d e a x) := by
  rcases x with (z | y | ⟨j, y⟩) | (q | y | ⟨j, y⟩ | ⟨j, y⟩)
  exacts [h₀ _, trivial, costs_ite (fun _ => trivial) (h₁ ..), h₀ _, trivial, costs_ite (fun _ => trivial) (h₁ ..),
    costs_ite (fun _ => trivial) (h₂ ..)]
theorem costs_hosting {σ : Type} {ora' act} (h : ∀ z s u, Proof.Whole.Costs w (ora' z s u) d) (h' : ∀ r x s t u, Proof.Whole.Costs w (act r x s t u) n)
    (x) (g : Conf F Z × σ) : Proof.Whole.Costs w (hosting (R := R) F Z ora' act x g) (if x.isOracle then d else n) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  exacts [costs_map (h ..), costs_ite (fun _ => costs_map (costs_elim trivial fun _ => h' ..)) trivial, trivial, x.elim]
theorem costs_opening {ora : (z : Graupel.Oracle) → Prog Q R z.Ans} (h : ∀ z, Proof.Whole.Costs w (ora z) d) :
    Proof.Whole.Costs w (opening F Z C ora) (d * 3) :=
  costs_map (costs_via (w := fun _ => d) h (Proof.Whole.costs_of_calls (c := fun _ => true)
    (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one d).ge))
/-- The run of a layer that plays the game, where w weighs the calls of its problem. -/
theorem costs_playing {win : Goal (scheme F Z) α} {ν : (z : P) → PMF (V z)} {ora : (z : Oracle) → Prog (Q ⊕ P) (Two R V) z.Ans}
    {hidden : (c : PairCall) → Prog (Q ⊕ P) (Two R V) c.Ans} {approval : Secrets → Party → Approval → Prog (Q ⊕ P) (Two R V) Key}
    (w : Q → ℕ) (h₀ : ∀ z, Proof.Whole.Costs (sided w 0) (ora z) 0) (h₁ : ∀ i j x, Proof.Whole.Costs (sided w 0) (hidden ((min i j, max i j), x)) e)
    (h₂ : ∀ p j x, Proof.Whole.Costs (sided w 0) (approval p j x) a) {A : Adversary F Z α} {M} (b : Sends Move.isOracle A M) :
    Proof.Whole.Costs w ((playing F Z C win ν ora hidden approval).run A ()) ((7336 * e + 128 * a) * M) := by
  refine (costs_run (a := 0) (b := 0) (w := fun x => if Move.isOracle x then 0 else 7336 * e + 128 * a)
    ⟨fun _ => costs_map (costs_opening fun z => h₀ (.inl z)), fun x s => ?_, fun _ _ => costs_map (Crew.Priced.free_via h₀ _)⟩
    (fun i => Proof.Whole.costs_of_calls (d := 7336 * e + 128 * a) (b i) fun x => by cases Move.isOracle x <;> simp) ()).mono (by omega)
  dsimp only [playing]
  refine costs_hosting (fun z _ _ => costs_map (h₀ z)) (fun _ _ _ _ _ => costs_map ?_) x s
  exact (costs_via (costs_routed _ h₀ h₁ h₂) (rate_step ..)).mono (by omega)
variable (win : Goal (scheme F Z) α) {A : Adversary F Z α} {M : ℕ} (b : Sends Move.isOracle A M)
include b
theorem asks_pairs : Asks ((toPairPrf F Z C win).run A ()) (2 ^ 13 * M) := by
  unfold toPairPrf
  refine Proof.Whole.Costs.calls (w := fun _ => 1) (Proof.Whole.Costs.mono (costs_playing (e := 1) (a := 1) _ ?_ ?_ ?_ b) (by omega))
    fun _ => le_rfl
  exacts [fun _ => costs_call _ le_rfl, fun _ _ _ => costs_call _ le_rfl, fun _ _ _ => costs_map (costs_call _ le_rfl)]
theorem asks_approvals : Asks ((toApprovalPrf F Z C win).run A ()) (2 ^ 7 * M) := by
  unfold toApprovalPrf
  refine Proof.Whole.Costs.calls (w := fun _ => 1) (Proof.Whole.Costs.mono (costs_playing (e := 0) (a := 1) _ ?_ ?_ ?_ b) (by omega))
    fun _ => le_rfl
  exacts [fun _ => costs_call _ le_rfl, fun _ _ _ => costs_call _ le_rfl, fun _ _ _ => costs_call _ le_rfl]
end Graupel.Turns.Whole.Priced
