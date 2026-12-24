import Graupel.Proof.HeadMain
import Graupel.Proof.Top.Plan
import Graupel.Proof.TwoRealMain
open Graupel.Proof Graupel.Rejection
/-! # Graupel: the hypothesis on the evaluator gives the ranges of the game below -/
noncomputable section
namespace Graupel
open Classical Finset Function Common

section
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem lazy_sample (p : PMF β) (f : β → Prog Z V α) (T) :
    lazy ν (sample p >>= f) T = p.bind fun b => lazy ν (f b) T := rfl
/-- Three calls at different points, on an empty table, are three independent draws. -/
theorem lazy_three {x y z : Z} (f : V x → V y → V z → Prog Z V α) (yx : y ≠ x) (zx : z ≠ x) (zy : z ≠ y) :
    lazy ν (call x >>= fun a => call y >>= fun b => call z >>= f a b) (fun _ => none) =
      (ν x).bind fun a => (ν y).bind fun b => (ν z).bind fun c =>
        lazy ν (f a b c) (update (update (update (fun _ => none) x (some a)) y (some b)) z (some c)) := by
  refine (lazy_ask_none _ rfl).trans (congrArg _ (funext fun a => ?_))
  refine (lazy_ask_none _ (update_of_ne yx ..)).trans (congrArg _ (funext fun b => ?_))
  exact lazy_ask_none _ ((update_of_ne zy ..).trans (update_of_ne zx ..))
end

/-- The dealer's output as the keys of the game below. -/
def Keys.below (κ : Keys) : Up.Keys engine :=
  ⟨κ.table.below, ⟨κ.table.pk, κ.table.t, κ.s, κ.Γ, κ.g⟩, κ.sk, κ.ok⟩
/-- The dealer draws the keys of the game below. -/
theorem keyGenLaw_below : keyGenDist.map Keys.below = Two.Actual.keys engine := by
  unfold keyGenDist keyGen Two.Actual.keys Two.Up.start
  rw [lazy_sample, lazy_sample, PMF.map_bind]
  refine congrArg _ (funext fun ρ => ?_)
  rw [lazy_sample, lazy_sample, PMF.map_bind]
  refine congrArg _ (funext fun seed => ?_)
  refine (congrArg _ (lazy_three Oracle.dist (x := .expandA ρ) (y := .halvesSk seed) (z := .halvesOk seed) _
    nofun nofun nofun)).trans (Eq.trans ?_ (lazy_three (Sign.Top.dist engine.toEngine) (x := .inr (.a ρ))
      (y := .inr (.main seed)) (z := .inr (.sub seed)) _ nofun nofun nofun).symm)
  simp only [lazy_sample, lazy_pure, PMF.map_bind, PMF.pure_map, Two.Sign.holder, PMF.bind_bind, PMF.bind_map]
  rfl
theorem q6 : ((Q : ℕ) : ℝ) = realQ := by norm_num [realQ, Graupel.Q, primes, Fin.prod_univ_succ]
set_option maxRecDepth 100000 in
/-- An evaluator that is right for the keys keeps the promises that the game below reads. -/
theorem Evaluator.Right.promises {E : Evaluator} {κ : Keys} (h : E.Right κ) (j) :
    Two.Actual.Promises (E.host.at j) κ.below := by
  refine ⟨h.nonce, fun α k c hp hc => ?_⟩
  have := h.test α k c j hp hc
  rw [q6] at this
  exact this
section
variable (E : Evaluator) (κ : Keys)
theorem phase_below (ct : Ciphertext) : (setup E 0 0 ∅).phase κ.below ct = phase κ.ok ct := rfl
theorem switch_below (m) (ct : Ciphertext) :
    (setup E 0 0 ∅).switch κ.below.table m ct = κ.table.timesLockSecret m ct := rfl
theorem coef_below (x y : (setup E 0 0 ∅).R) : (setup E 0 0 ∅).coef (x - y) = coefficients (@HSub.hSub RQ RQ RQ _ x y) := rfl
theorem input_below (j m b k c l) : (if m = 4 then E.host.ownB j κ.below.table b k (rangeOf l)
    else (setup E 0 0 ∅).ctD (E.host.ownL j κ.below.table b k c) l) = E.lockInput j κ.table b k c l m := rfl
/-- The gap between a party's product and the specification's product, read in the game below. -/
theorem gap_below (j m) {ct ct' : Ciphertext} (e : ct = ct') : let S := setup E 0 0 ∅
    S.coef (S.phase κ.below (E.host.mul j κ.below.table m ct) - S.phase κ.below (S.switch κ.below.table m ct)) =
      coefficients (phase κ.ok (E.switch j κ.table m ct') - phase κ.ok (κ.table.timesLockSecret m ct')) := by
  subst e
  refine (coef_below E _ _).trans (congrArg coefficients (congrArg₂ (· - ·) (phase_below E κ _) ?_))
  exact (phase_below E κ _).trans (congrArg (phase κ.ok) (switch_below E κ m ct))
end
theorem Within.of_eq {n : ℕ} {x y : Fin n → ZQ} {r : Fin n → ℝ} {cap : ℝ} (e : x = y) (h : Within y r cap) : Within x r cap :=
  e ▸ h
set_option maxRecDepth 100000 in
theorem Evaluator.Right.products {E : Evaluator} {κ : Keys} (h : E.Right κ) : Two.Actual.Products E.host κ.below :=
  fun α k c l' j m hp hc =>
    Within.of_eq (gap_below E κ j m (input_below E κ j m _ k c l')) (h.product α k c l' j m hp hc)
/-- The clause on products reads only the table and the opening key. -/
theorem Evaluator.Right.products_of {E : Evaluator} {κ : Keys} (h : E.Right κ) {κ' : Up.Keys engine}
    (table : κ'.table = κ.below.table) (ok : κ'.x' = κ.below.x') : Two.Actual.Products E.host κ' := by
  have same : (Two.Actual.setup E.host 0 0 ∅).phase κ' = (Two.Actual.setup E.host 0 0 ∅).phase κ.below :=
    funext fun ct => by rw [Up.Setup.phase, Up.Setup.phase, ok]
  have := h.products
  unfold Two.Actual.Products at this ⊢
  dsimp only at this ⊢
  rwa [table, same]
/-- Builds that form the specification's product meet the clause on products. -/
theorem Evaluator.Alike.product {E : Evaluator} (h : E.Alike) (ok T i j ct) :
    Within (coefficients (phase ok (E.switch i T j ct) - phase ok (T.timesLockSecret j ct))) 0 (2 ^ (-107 : ℝ)) := by
  rw [h.switch i, sub_self, map_zero]
  exact ⟨0, by simpa using sq_nonneg _, fun i => by simp [EqModOne]⟩
theorem Evaluator.Alike.products {E : Evaluator} (h : E.Alike) (κ : Keys) : ∀ α k c v' i j, E.passes (E.eval κ.table α) →
    GoodChallenge c → let ct := E.lockInput i κ.table (E.eval κ.table α) k c v' j
    Within (coefficients (phase κ.ok (E.switch i κ.table j ct) - phase κ.ok (κ.table.timesLockSecret j ct))) 0 (2 ^ (-107 : ℝ)) :=
  fun _ _ _ _ _ _ _ _ => h.product ..
theorem Evaluator.Correct.kept {E : Evaluator} {ε : ℝ} (h : E.Correct ε) (pos : 0 ≤ ε) (T N C) :
    Two.Actual.KeptAll (rosters E T N C) ε := by
  refine ⟨pos, le_trans ?_ h⟩
  rw [← keyGenLaw_below, chance, PMF.toOuterMeasure_map_apply]
  refine MeasureTheory.measure_mono fun κ bad right => bad fun d zero _ => ?_
  obtain rfl : d = 0 := zero.elim id id
  have same : Up.Held.added κ.below.table 0 = κ.below.table := by simp [Up.Held.added]
  exact same.symm ▸ ⟨right.promises, right.products⟩
/-- The caps and the constants of the rejection test are those of the proved certificate. -/
theorem ready : Actual.Ready caps lowBand bandDamping Actual.proved :=
  ⟨le_rfl, by decide, ⟨_, Head.certified⟩, .inl rfl⟩
theorem ranged : Ranged := fun E T N C ε room most few pos h =>
  Two.Actual.handed caps _ _ _ _ E.host T N C (rosters E T N C) ε 4096 ready (fun _ => ⟨room, le_rfl, few⟩) most
    (by norm_num) le_rfl (fun _ zero => zero ▸ rfl) (h.kept pos T N C)
end Graupel
