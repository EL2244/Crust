import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.TablesBase
import MoulinMajority.Sealed.OnBytes.Proof.SealsBase
import Common.Hops.Proof.HiddenLate
/-! # Lemmas on two lazily filled tables, a uniform digest under XOR, and names for two cells -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Halves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
set_option exponentiation.threshold 600

section
variable {Z : Type} {W : Z → Type} {ν : (z : Z) → PMF (W z)} {T T' : Tab W} {d : ℝ≥0∞}
theorem ask_same {z : Z} {k k' : W z → Prog Z W Bool} (e : T z = T' z) (old : ∀ v, T z = some v → lazy ν (k v) T true ≤ lazy ν (k' v) T' true + d)
    (new : T z = none → ∀ v, lazy ν (k v) (put T z v) true ≤ lazy ν (k' v) (put T' z v) true + d) :
    lazy ν (.ask z k) T true ≤ lazy ν (.ask z k') T' true + d := by
  rcases u : T z with _ | v
  · rw [lazy_new k u, lazy_new k' (e ▸ u), ← avg_plus]; exact avg_le_avg fun v _ => new u v
  · rw [lazy_ask_some k u, lazy_ask_some k' (e ▸ u)]; exact old v u
theorem fill_same {z : Z} {p p' : Prog Z W Bool} (e : T z = T' z) (old : ∀ v, T z = some v → lazy ν p T true ≤ lazy ν p' T' true + d)
    (new : T z = none → ∀ v, lazy ν p (put T z v) true ≤ lazy ν p' (put T' z v) true + d) : lazy ν p T true ≤ lazy ν p' T' true + d := by
  rcases u : T z with _ | v
  · rw [← fill_true p u, ← fill_true p' (e ▸ u), ← avg_plus]; exact avg_le_avg fun v _ => new u v
  · exact old v u
theorem both_two {P : Z → Prop} {I : Tab W → Tab W → Prop} (agree : ∀ T T' z, P z → I T T' → T z = T' z)
    (keep : ∀ T T' z v, P z → I T T' → I (put T z v) (put T' z v)) {p : Prog Z W α} (a : Only P p) {K K' : α → Prog Z W Bool}
    (h : ∀ r T T', I T T' → lazy ν (K r) T true ≤ lazy ν (K' r) T' true + d) :
    ∀ T T', I T T' → lazy ν (p >>= K) T true ≤ lazy ν (p >>= K') T' true + d := by
  induction p with
  | ret x => exact h x
  | draw q k ih =>
    intro T T' i
    refine (lazy_drawn q _ T).trans_le (le_trans ?_ (add_le_add (lazy_drawn q _ T').ge le_rfl))
    rw [← avg_plus]; exact avg_le_avg fun b _ => ih b (a b) T T' i
  | ask z k ih =>
    exact fun T T' i => ask_same (agree T T' z a.1 i) (fun v _ => ih v (a.2 v) T T' i) fun _ v => ih v (a.2 v) _ _ (keep T T' z v a.1 i)
end
theorem avg_xor (v : Dig) (F : Dig → ℝ≥0∞) : avg (unif Dig) F = avg (unif Dig) fun x => F fun n => x n ^^^ v n := by
  let e : Dig ≃ Dig := Function.Involutive.toPerm (fun x n => x n ^^^ v n) fun x => funext fun _ => Seal.xor_back ..
  simp only [avg, unif, PMF.uniformOfFintype_apply]
  exact (e.tsum_eq _).symm

abbrev sz (i : Party G) (s : Source) (t : Deal G) (j : Party G) : WideAt G := .inl (.inl (.inr (.sent i s t j)))
abbrev mz (j : Party G) (y : Short) : WideAt G := .inl (.inl (.inr (.made j y)))
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Halves
