import Sylvanite.Spec.Tokens.Visit
/-! More than 20 steps for a visit would only make the honest run succeed more often. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Visit
open Final hiding Bytes
open machine Impl Impl.Tok Engine

variable {T K St Sk' E' T' K' St' Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk' E')
  (J : sylvanite_core.scheme.Scheme T' K' St' Sk E) [sylvanite_core.Hasher] (z : Scene) (sk : Sk) (pk : V)

theorem run_longer {next next' : Option V → Bool → (U8 → V) → PMF Bool}
    (h : ∀ v first recs, next v first recs true ≤ next' v first recs true) {n m : ℕ} (e : n ≤ m) (first r recs) :
    run I J z sk pk next first n r recs true ≤ run I J z sk pk next' first m r recs true := by
  have bind {α} (p : PMF α) {f g : α → PMF Bool} (k : ∀ a, f a true ≤ g a true) : p.bind f true ≤ p.bind g true :=
    ENNReal.tsum_le_tsum fun a => mul_le_mul_right (k a) _
  induction n generalizing m first r recs with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt e)
    have ih := @ih m (by omega)
    unfold run
    repeat' split
    all_goals first | exact le_rfl | exact h .. | exact bind _ fun _ => ih ..

end Sylvanite.Tok.Visit
