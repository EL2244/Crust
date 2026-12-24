import MoulinUnaided.Statement.Encrypted
import Common.Channels.Proof.Par
/-! # The proofs for tags and for Encrypt -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Classical Function
open scoped ENNReal

theorem wins_eq_r {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (A : Prog Q R Prop) :
    wins h s A = win h A s := by rw [wins, ← mean_ind_true, mean_map]; rfl
section
variable {X Y : Type} (μ : PMF Y) {T : X → Option Y} {x : X}
theorem value_some_r {y : Y} (h : T x = some y) : value μ T x = .pure (y, T) := by
  rw [value, h, Option.elim, PMF.pure_map, ← h, update_eq_self]
theorem value_none_r (h : T x = none) : value μ T x = μ.map fun y => (y, update T x (some y)) := by rw [value, h]; rfl
/-- A read at a new point commutes with any read. -/
theorem value_early (h : T x = none) (z : X) (F : Y × (X → Option Y) → ℝ≥0∞)
    (hF : ∀ y T, T x = none → F (y, T) = mean μ fun v => F (y, update T x (some v))) :
    mean (value μ T z) F = mean μ fun v => mean (value μ (update T x (some v)) z) F := by
  by_cases e : z = x
  · subst e
    rw [value_none_r μ h, mean_map]
    exact mean_congr _ fun v _ => by rw [value_some_r μ (update_self ..), mean_pure]
  · cases hz : T z with
    | some y =>
      rw [value_some_r μ hz, mean_pure, hF y T h]
      exact mean_congr _ fun v _ => by rw [value_some_r μ ((update_of_ne e ..).trans hz), mean_pure]
    | none =>
      rw [value_none_r μ hz, mean_map]
      simp only [fun v => value_none_r μ ((update_of_ne e (some v) T).trans hz), mean_map]
      rw [mean_comm]
      exact mean_congr _ fun y _ => by
        rw [hF y _ ((update_of_ne (Ne.symm e) ..).trans h)]
        exact mean_congr _ fun v _ => by rw [update_comm e]
end

namespace Tags
variable {X Tag : Type} [Fintype Tag] [Inhabited Tag]
theorem early (A : Prog (Call X Tag) Call.Ans Prop) {T : X → Option Tag} {x : X} (h : T x = none) :
    win (host true) A T = mean (unif Tag) fun v => win (host true) A (update T x (some v)) := by
  induction A generalizing T with
  | ret a => simp only [win_ret, mean_const]
  | draw p k ih => simp only [win_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b h
  | ask c k ih =>
    simp only [win_ask]
    cases c with
    | make z => exact value_early _ h z _ fun y T h => ih y h
    | test z t =>
      simp only [host, if_true, mean_map]
      exact value_early _ h z (fun r => win (host true) (k (r.1 = t)) r.2) fun y T h => ih _ h
theorem win_le (A : Prog (Call X Tag) Call.Ans Prop) {n : ℕ} (hA : A.Calls (· matches .test ..) n) (T : X → Option Tag) :
    win (host true) A T ≤ win (host false) A T + n * (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
  induction A generalizing T n with
  | ret a => simp only [win_ret]; exact le_self_add
  | draw p k ih =>
    simp only [win_draw]; rw [← mean_add_const]; exact mean_mono _ fun b _ => ih b (hA b) T
  | ask c k ih =>
    simp only [win_ask]
    cases c with
    | make z => rw [← mean_add_const]; exact mean_mono _ fun r _ => ih r.1 (hA.2 r.1) r.2
    | test z t =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hA.1)
      have ih' (p : Prop) := ih p (n := n) (hA.2 p) T
      simp only [host, if_true, mean_map, Bool.false_eq_true, if_false, mean_pure]
      cases hz : T z with
      | some y =>
        rw [value_some_r _ hz, mean_pure, show (some y = some t) = (y = t) by simp]
        exact (ih' _).trans (by gcongr; exact Nat.le_succ n)
      | none =>
        rw [value_none_r _ hz, mean_map, show (none = some t) = False by simp]
        refine (mean_le_add_bad _ (g' := fun v => win (host true) (k False) (update T z (some v))) (B := (· = t))
          (fun _ => win_le_one ..) fun v _ e => by rw [eq_false e]).trans ?_
        rw [← early _ hz]
        refine (add_le_add (ih' False) ((mean_ind_eq _ _).trans (unif_apply _)).le).trans_eq ?_
        push_cast; ring
theorem claim : Claim := fun X Tag _ _ A n hA => by
  rw [wins_eq_r, wins_eq_r, div_eq_mul_inv]; exact win_le A hA _
end Tags

namespace Seals
variable {X M : Type} [AddCommGroup M] [Fintype M]
/-- The streams under the ciphertexts. -/
def streams (T : X → Option (M × M)) (x : X) : Option M := (T x).map fun y => y.1 - y.2
theorem streams_update (T : X → Option (M × M)) (x y) : streams (update T x (some y)) = update (streams T) x (some (y.1 - y.2)) := by
  funext z; by_cases e : z = x
  · subst e; simp [streams]
  · simp [streams, update_of_ne e]
theorem value_streams (T : X → Option (M × M)) (x : X) (m : M) :
    value (unif M) (streams T) x = (value ((unif M).map (·, m)) T x).map fun r => (r.1.1 - r.1.2, streams r.2) := by
  cases h : T x with
  | some y => rw [value_some_r _ h, value_some_r _ (show streams T x = some (y.1 - y.2) by simp [streams, h]), PMF.pure_map]
  | none =>
    rw [value_none_r _ h, value_none_r _ (show streams T x = none by simp [streams, h]), PMF.map_comp, PMF.map_comp]
    refine ext_mean fun g => ?_
    rw [mean_map, mean_map, ← mean_unif_equiv (Equiv.subRight m)]
    exact mean_congr _ fun c _ => by simp [streams_update]
theorem less_streams (l : List X) (sum : M) (T : X → Option (M × M)) : less (unif M) id l sum (streams T) =
    (less ((unif M).map (·, 0)) (fun y => y.1 - y.2) l sum T).map fun r => (r.1, streams r.2) := by
  induction l generalizing sum T with
  | nil => rw [less, less, PMF.pure_map]
  | cons x l ih =>
    rw [less, less, value_streams T x 0, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih ..)
theorem real_eq (c : Call X M) (T : X → Option (M × M)) : real c (streams T) = (ideal c T).map fun r => (r.1, streams r.2) := by
  cases c with
  | encrypt x m =>
    rw [real, ideal, value_streams T x m, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => Prod.ext (by simp only [Function.comp]; abel) rfl)
  | receive l sum => exact less_streams ..
theorem law_eq {α : Type} (A : Prog (Call X M) (fun _ => M) α) (T : X → Option (M × M)) :
    lawWith real A (streams T) = (lawWith ideal A T).map fun r => (r.1, streams r.2) := by
  induction A generalizing T with
  | ret a => rw [lawWith, lawWith, PMF.pure_map]
  | draw p k ih => rw [lawWith, lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b T)
  | ask c k ih => rw [lawWith, lawWith, real_eq, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih ..)
theorem claim : Claim := fun X M α _ _ A => by
  rw [show (fun _ => none : X → Option M) = streams fun _ => none from rfl, law_eq, PMF.map_comp]; rfl
end Seals
end MoulinUnaided.EngineWire
