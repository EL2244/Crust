import Adaptive.GuessMain
import Adaptive.GuessBud
import Adaptive.GuessCover
import Adaptive.GuessTame
import Moulin.TQTop
import Moulin.QTop
import Moulin.TTop
import Moulin.JTop
/-! The four theorems, from the static ones. -/
namespace Threshold.Moulin.Guess
open Skel Skel.Q Classical
open E2E (Y)
variable {code : Entry → Lang.Proc} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Lang.Store → Prop} {W : Num → Com}

theorem fit_fixed (h : ∀ d, (W d).Fit) {β : Sets} (hb : ∀ d, (β d).length ≤ (W d).f) (d : Num) : (fixed W β d).Fit :=
  let ⟨a, b, c, e, _, f⟩ := h d; ⟨a, b, c, e, hb d, f⟩
theorem cost_timed (K : Clock) (f : Cmd XQ → Nat) : (timed (σ := Lang.Store) K).cost f = (·.cost f) := funext fun c => by cases c <;> rfl
theorem few_held {Q σ C τ F : Type} {G : Face Q σ C τ} {m t β c q} {X : Reg XQ Y} {A : QP X (Adaptive C) (Ans ⊕ Loot σ) F} (h : A.Budget c 1 q) :
    Few (heldQ G m t W β A) q := (QP.Budget.via _ (fun _ _ => (Two.free _).mono (Nat.zero_le _)) h _).map _
theorem few_plain {G : Reg XQ Y} {A : Moulin.QAdv G} {q : Nat} (h : Few A q) (n k r g t t' E M u) : let B := Moulin.reduceQ code room G W A n k r g
    Few (B.dist t t' E M u) q ∧ Few (B.solve t t' E M u) q :=
  few_solvers (few_forger _ _ _ _ (few_sim _ _ _ _ t t' false (A := advQ code room W (setupOf W) A) fun _ _ _ =>
    Two.redQ_budget (a := 1) (b := 0) (Nat.le_refl 1) (fun _ _ => Two.free _) h _) _) E M u
theorem few_clock {G : Reg XQ Y} {K} {A : QP G (Timed XQ) Ans Forgery} {q : Nat} (h : Few A q) (n k r g t t' E M u) :
    let B := Moulin.reduceTQ code room G W K A n k r g; Few (B.dist t t' E M u) q ∧ Few (B.solve t t' E M u) q :=
  few_solvers (few_forger _ _ _ _ (few_sim _ _ _ _ t t' false (few_timed K.model (A := advTQ code room W (setupOf W) K A) fun _ _ _ =>
    (QP2.Budget.viaI (I := fun _ => True) _ (fun _ _ _ => QP2.bi_true (Two.free _))
      (Two.threefold_budget (a := 1) (b := 0) (Nat.le_refl 1) h) _ trivial).map _)) _) E M u
theorem BoundedQ.few {x B γ s s' q n k r g} (h : BoundedQ x B γ s q n k r g)
    (f : ∀ t t' E M u, Few (B.dist t t' E M u) s' ∧ Few (B.solve t t' E M u) s') : BoundedQ x B γ s' q n k r g :=
  ⟨h.1, fun t t' E M u => ⟨(h.2.1 t t' E M u).1, f t t' E M u⟩, h.2.2⟩
variable (hR : Refines code room Rep)
include hR
theorem exec_bud (e s x) : ((codeMachine code).exec e s x).Budget (fun _ => 1) (2 ^ 31) :=
  let ⟨_, a, b⟩ := hR.cost e; (Lang.events_budget _ _ b).mono (Nat.le_of_lt a)
theorem many0 (hW : ∀ d, (W d).Fit) {P : Pick} (hP : P.Ok W) {A} (hA : A.Budget (outside P.D) 0) : play some (step0 (codeMachine code)) () (won0 code) W P.read A ≤
    lsum P.L fun β => succ (codeMachine code) (fixed W β) Fips.verify (held plain (codeMachine code) () W β A) := by
  simp only [← static_plain]
  exact many (G := plain) (tame hR hW) (laws_plain _) (fun _ => trivial) (covered_won _ _) hW hP hA
theorem manyT (hW : ∀ d, (W d).Fit) (K) {P : Pick} (hP : P.Ok W) {A} (hA : A.Budget (outside P.D) 0) :
    play Timed.cmd (stepT (codeMachine code) · K) {} (wonT (codeMachine code) · K Fips.verify) W P.read A ≤ lsum P.L fun β =>
      static (timed K) (codeMachine code) (fixed W β) {} (wonT (codeMachine code) · K Fips.verify) (held (timed K) (codeMachine code) {} W β A) := by
  rw [← timed_st]
  exact many (G := timed K) (tame hR hW) (laws_timed K _) (fun _ => ⟨rfl, rfl, rfl, List.Subset.refl _⟩) (covered_wonT _ K _) hW hP hA

theorem secure_of : Secure code (reduce code room) := by
  intro W L A γ q n k r g ⟨hW, hL, hγ, hq, hn, hD, b0, b1, b2, b3, b4⟩
  refine ⟨_, many0 hR hW hL hD, fun β m => ?_⟩
  have b := fun {f x y a} (hf : Flat f x y) h => held_bud (t := ()) (a := a) (laws_plain _ (fixed W β)) (exec_bud hR) hf h b1
  exact Moulin.secure_of hR _ _ _ _ k r g γ (fit_fixed hW (hL.1 β m)) hγ hq (by omega) ((b flat_xof b0).mono (by omega))
    ((b flat_call b1).mono (by omega)) ((b flat_make b2).mono (by omega)) ((b flat_run b3).mono (by omega)) ((b flat_gen b4).mono (by omega))
theorem secureT_of : SecureT code (reduceT code room) := by
  intro W K L A γ q n k r g hK ⟨hW, hL, hγ, hq, hn, hD, b0, b1, b2, b3, b4⟩
  refine ⟨_, manyT hR hW K hL hD, fun β m => ?_⟩
  have b := fun {f x y a} (hf : Flat f x y) h =>
    cost_timed K f ▸ held_bud (t := {}) (a := a) (laws_timed K _ (fixed W β)) (exec_bud hR) hf h b1
  rw [static_timed]
  exact Moulin.secureT_of hR _ K _ _ _ k r g γ (fit_fixed hW (hL.1 β m)) hK hγ hq (by omega) ((b flat_xof b0).mono (by omega))
    ((b flat_call b1).mono (by omega)) ((b flat_make b2).mono (by omega)) ((b flat_run b3).mono (by omega)) ((b flat_gen b4).mono (by omega))
theorem secureQ_of : SecureQ code (reduceQ code room) := by
  intro G W L A γ q n k r g hA ⟨hW, hL, hγ, hq, hn, hD, b0, b1, b2, b3, b4⟩
  refine ⟨_, many0 hR hW hL (outside_den _ A hD), fun β m => ?_⟩
  have b := fun {f x y a c} (hf : Flat f x y) h => heldQ_bud (t := ()) (a := a) (cq := c) (laws_plain _ (fixed W β)) (exec_bud hR) hf h b1
  have e : held plain (codeMachine code) () W β (A.den (asLate id)) = (heldQ plain (codeMachine code) () W β A).den asXof :=
    (held_den (laws_plain _ _)).trans (congrArg (QP.den · _) (funext lift_id))
  rw [e]
  refine BoundedQ.few (s := q + 2 ^ 31 * n) ?_ (few_plain (few_held b0) _ _ _ _)
  exact Moulin.secureQ_of hR G _ _ _ _ k r g γ (fit_fixed hW (hL.1 β m)) hγ hq (by omega) (plain_held hA) ((b flat_xof b0).mono (by omega))
    ((b flat_call b1).mono (by omega)) ((b flat_make b2).mono (by omega)) ((b flat_run b3).mono (by omega)) ((b flat_gen b4).mono (by omega))
theorem secureTQ_of : SecureTQ code (reduceTQ code room) := by
  intro G W K L A γ q n k r g hK hA ⟨hW, hL, hγ, hq, hn, hD, b0, b1, b2, b3, b4⟩
  refine ⟨_, manyT hR hW K hL (outside_den _ A hD), fun β m => ?_⟩
  have b := fun {f x y a c} (hf : Flat f x y) h =>
    cost_timed K f ▸ heldQ_bud (t := {}) (a := a) (cq := c) (laws_timed K _ (fixed W β)) (exec_bud hR) hf h b1
  have e : held (timed K) (codeMachine code) {} W β (A.den (asLate .base)) =
      (heldQ (timed K) (codeMachine code) {} W β A).den fun U => (asXof U).mapQ .base :=
    (held_den (laws_timed K _ _)).trans (congrArg (QP.den · _) (funext lift_base))
  rw [static_timed, e]
  refine BoundedQ.few (s := q + 2 ^ 31 * n) ?_ (few_clock (few_held b0) _ _ _ _)
  exact Moulin.secureTQ_of hR G _ K _ _ _ k r g γ (fit_fixed hW (hL.1 β m)) hK hγ hq (by omega) (plain_held hA) ((b flat_xof b0).mono (by omega))
    ((b flat_call b1).mono (by omega)) ((b flat_make b2).mono (by omega)) ((b flat_run b3).mono (by omega)) ((b flat_gen b4).mono (by omega))
end Threshold.Moulin.Guess
