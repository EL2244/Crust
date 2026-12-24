import Rime.Proof.Bound.Base
import Rime.Proof.Identity.SessAll
import Rime.Proof.Identity.SessJoinSpec
open Rime.Bound
noncomputable section
namespace Rime.Identity.Session
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound Rime.Model.Identity
theorem root_rises {x x' X : ℝ} (h : x ≤ x') (p : 0 ≤ X) : (√x + X) ^ 2 ≤ (√x' + X) ^ 2 :=
  pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) p) (add_le_add (Real.sqrt_le_sqrt h) le_rfl) 2
theorem keyed_rises {G : Setting} {T : Signer G} {c C' ld w A N e e'} {v : Gains} {x x' : ℕ → ℝ} (h : Pos v) (l : ∀ r, x r ≤ x' r)
    (l' : e ≤ e') : keyed T c C' ld w A v N x e ≤ keyed T c C' ld w A v N x' e' := by
  have s (r) : solvers.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x r) ≤
      solvers.run T c C' ld A (v.under id (calls G w N)) (calls G w N) (calls G w (calls G w N)) r (x' r) :=
    root_rises (by have := l r; linarith) (List.sum_nonneg fun _ m => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
      exact ((h _ _).1 _ (by positivity)).1)
  have := sum_le_sum (s := range G.W.qG) fun r _ => s r
  exact root_rises (by linarith) ((h _ _).1 _ (by positivity)).1
theorem run_le {ℓ : Line} {W : World ℓ.n} {C' : PieceSet (Open.setting ℓ W)} {ld} (f : Keygen.Fit (Open.signer ℓ W) C' ld (Sess.work ℓ))
    {δ d A N} (u : Rarely W.identity δ) (n : Sends Call.isOra A N) (y weak v r) :
    Bound.opened C' y weak ((toDealt (Open.signer ℓ W) C' ld r).run A) v (N + 2) ≤
      opened C' y δ d weak ((toDealt (Open.signer ℓ W) C' ld r).run A) v (N + 2) := by
  have z := (leads_dealt tools f r False).sends tools n
  rw [one_mul] at z
  generalize (toDealt (Open.signer ℓ W) C' ld r).run A = B at z ⊢
  exact claims.2.1 ℓ W C' y δ d weak B v _ z u.1 u.2
theorem sessions : Sessions := fun ℓ hl W C' ld y f ok δ d c A v N u p b n =>
  ((Bound.claims.1.1 ℓ hl W C' ld y f ok A v N p b n).1 c).trans (by
    unfold Bound.termsOpen
    exact keyed_rises (T := Open.signer ℓ W) (c := c) (A := A) p (fun r => add_le_add (run_le (fitOpen hl f) u n ..) le_rfl) le_rfl)
theorem both_of (H : Identity.Hop) : Both := fun ℓ hl W C' ld y f ok δ d c A v N u p b n h =>
  (sessions ℓ hl W C' ld y f ok δ d c A v N u p b n).trans (keyed_rises (T := Open.signer ℓ W) (c := c) (A := A) p (fun _ => le_rfl)
    (sum_le_sum fun i _ => H _ _ C' ld _ A v N δ d (fitOpen hl f) b n h u.1 u.2 i))
end Rime.Identity.Session
