import Graupel.Proof.SignCoreEarly
import Graupel.Proof.SignCoreGate
import Graupel.Proof.StockKey
open Common.Hop Common.Stock Graupel.Proof.Hops Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add avg_le_of_le)
open scoped ENNReal
variable (C : Caps) (E : Engine)

abbrev Flag : Challenge → Type := fun _ => Option (Fin P4 × Bool)
def flagging : (x : Rejection.Call) → Below E → Prog Challenge Flag (x.Reply × Below E)
  | .inl nb, s => if s.1.length + nb < C.blocks then
      (fun b => ((), s.1 ++ List.ofFn b, s.2)) <$> sample (each (nb + 1) fun _ => E.dist) else pure ((), s)
  | .inr x, s => match s.1[x.no]? with
    | some b => if (x.no, x.k) ∉ s.2 ∧ s.2.length < C.tries ∧ GoodChallenge x.c ∧ WideEnough x.dev then .ask x.c fun v =>
        (fun o => (some o, s.1, (x.no, x.k) :: s.2)) <$>
          sample (outcome (v.getD (0, false)).1 (v.getD (0, false)).2 x.dev (scaledNonce (E.nonce b x.k) - x.u))
      else pure (none, s)
    | none => pure (none, s)
def flagLaw (c : Challenge) (s : (Fin 128 → ℝ) × ℕ) : PMF (Flag c × (Fin 128 → ℝ) × ℕ) :=
  if s.2 < C.tries ∧ GoodChallenge c then (E.flag s.1 c).map fun v => (some v, s.1, s.2 + 1) else pure (none, s)
theorem flags_eq (law B) : (flags E law C.tries).chance B =
    (avg law fun r => val (flagLaw C E) (fun b _ => indB b) (B ()) (r, 0)).toReal := by
  refine (chance_bare ..).trans (congrArg _ ((Core.avg_map ..).trans (congrArg _ (funext fun r => ?_))))
  refine congrArg (val · _ _ _) (funext fun c => funext fun s => ?_)
  unfold flagLaw; split_ifs <;> rfl
theorem flagged (r) (P : Prog Rejection.Call Rejection.Call.Reply Bool) (s : Below E) : val (answers C E (E.mock r)) (fun b _ => indB b) P s =
    val (flagLaw C E) (fun y _ => indB y.1) (P.serve (flagging C E) s) (r, s.2.length) := by
  induction P generalizing s with
  | ret a => exact (val_ret ..).trans (val_ret (flagLaw C E) (fun (y : Bool × Below E) _ => indB y.1) (a, s) _).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x k ih =>
    rw [val_ask]
    rcases x with nb | x
    · rw [answers_new, Prog.serve]
      simp only [flagging]
      split_ifs
      · rw [Core.avg_map]
        refine Eq.trans ?_ (val_draw ..).symm
        exact congrArg _ (funext fun b => ih _ (s.1 ++ List.ofFn b, s.2))
      · exact (avg_pure ..).trans (ih _ s)
    · have none' (h : answers C E (E.mock r) (.inr x) s = pure (none, s)) (h' : flagging C E (.inr x) s = pure (none, s)) :
          avg (answers C E (E.mock r) (.inr x) s) (fun y => val (answers C E (E.mock r)) (fun b _ => indB b) (k y.1) y.2) =
          val (flagLaw C E) (fun y _ => indB y.1) ((Prog.ask (.inr x) k).serve (flagging C E) s) (r, s.2.length) := by
        rw [h, Prog.serve, h']; exact (avg_pure ..).trans (ih _ s)
      cases e : s.1[x.no]? with
      | none => exact none' ((congrArg _ (raise_lower _)).trans (by simp only [e]; rfl)) (by simp only [flagging, e])
      | some b =>
        by_cases ok : (x.no, x.k) ∉ s.2 ∧ s.2.length < C.tries ∧ GoodChallenge x.c ∧ WideEnough x.dev
        · rw [answers_aim C E _ e ok, Prog.serve]
          simp only [flagging, e, if_pos ok]
          refine Eq.trans ?_ (val_ask ..).symm
          rw [flagLaw, if_pos ⟨ok.2.1, ok.2.2.1⟩, Core.avg_map, Core.avg_map, Engine.mock, avg_bind']
          exact congrArg _ (funext fun v => (congrArg _ (funext fun o => ih _ (s.1, (x.no, x.k) :: s.2))).trans (val_draw ..).symm)
        · exact none' ((congrArg _ (raise_lower _)).trans (by simp only [e, if_neg ok]; rfl)) (by simp only [flagging, e, if_neg ok])
theorem flags_fired (law) (k : Holder) (p) : (flags E law C.tries).chance
    (fun _ => Prod.fst <$> (environment C k p).serve (flagging C E) ([], [])) =
    (avg law fun r => fired C E (E.mock r) k p).toReal := by
  rw [flags_eq]
  exact congrArg _ (congrArg _ (funext fun r => (val_map ..).trans ((flagged ..).symm.trans (fired_eq ..).symm)))

theorem tested_zero : KeyTest 0 := by
  have z : correlation 1 36 0 0 = 0 := funext fun k => by simp [correlation, polyMul, part]
  simp [KeyTest, z, sideSum]
theorem some_pass : ∃ s, KeyTest s ∧ key s ≠ 0 :=
  ⟨0, tested_zero, zero_mem⟩
theorem keyed_le (s) : testedKey s ≤ .ofReal keyTestRate⁻¹ * key s := by
  have e : chance key KeyTest = ∑' y, if KeyTest y then key y else 0 := by
    rw [chance, PMF.toOuterMeasure_apply]; exact tsum_congr fun y => by simp [Set.indicator_apply]
  have top : chance key KeyTest ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (e ▸ (ENNReal.tsum_le_tsum fun y => by split_ifs <;> simp).trans (key.tsum_coe).le)
  have pos : chance key KeyTest ≠ 0 := by
    obtain ⟨s, a, b⟩ := some_pass
    exact e ▸ fun z => b ((if_pos a).symm.trans (ENNReal.tsum_eq_zero.1 z s))
  rw [testedKey, Figures.given_apply some_pass, keyTestRate, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos pos top),
    ENNReal.ofReal_toReal top, e]
  exact mul_le_mul_right (by split_ifs <;> simp) _

def bare (rho : Key) (A : Mat) (T : Vec 6 Fq) : Holder := ⟨⟨rho, A, high T⟩, T, 0, 0, 0⟩
theorem plain_eq (t B) : (plain C E t).chance B = (avg (unif Mat) fun A => avg (t A) fun T => avg (unif Key) fun rho =>
    avg (gridGaussian C.bits) fun r => fired C E (E.mock r) (bare rho A T) (B (rho, A, T))).toReal := by
  rw [plain, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun A => (bind_true ..).trans (congrArg _ (funext fun T => ?_)))))
  refine (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => (Core.avg_map ..).trans ?_)))
  refine congrArg _ (funext fun r => congrArg (lazy Inner.dist · _ true) ?_)
  exact (congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..)
theorem avg_comm {α β : Type} (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' (F a)) = avg p' fun b => avg p (F · b) := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm.trans (tsum_congr fun b => tsum_congr fun a => mul_left_comm ..)
theorem fired_le (shot k p) : fired C E shot k p ≤ 1 := PMF.coe_le_one _ _
theorem top_of {α : Type} {p : PMF α} {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one h)
end Graupel.Proof.Sign
