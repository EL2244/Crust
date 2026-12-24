import Glaze.Game.Quantum.Proof.Sessions.CutStep
import Glaze.Game.Quantum.Proof.Sessions.CutOrder
import Glaze.Game.Quantum.Proof.Sessions.CutCounts
import Glaze.Game.Proof.Sessions.Lift
import Glaze.Game.Proof.Sessions.Join
/-! # Sessions against quantum calls: the game is the layer over the first desk -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Cutting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (Runs OnHashes Unsigned real₀ mixed hashLaws)
open scoped ENNReal
variable {Γ : Setting} (n : Numbers) (U : PieceSet Γ.ρ) (B : Adversary (scheme Γ) (Forgery (types Γ)))

/-- The verifier, and the test of the log. -/
def finish (k : Public) (r : Sess.Result Γ) : OnHashes Γ Prop :=
  (fun ok => ok ∧ Unsigned k r) <$> accepts (M := OnHashes Γ) (world Γ).hash 55 k.pk r.1.msg r.1.sig
/-- The game after the deal. -/
def dealtGame (k : Public) (d : Deal Γ.ρ) (K : Sess.Keys Γ) : OnHashes Γ Prop :=
  (Sess.outer U n.Qa n.Qs k B d K).serve (Sess.real k) (real₀ k d K) >>= fun r => finish k r.1
theorem same_dealt : ((model Γ n.Qa n.Qs).game U.1 plainWin B).Same (do
    let a ← sample (Common.unif (Rho × Mat)); let d ← sample (Sess.dealing Γ); let K ← sample (Common.unif (Sess.Keys Γ))
    dealtGame n U B (a, image a.2 d.secret) d K) := by
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun a => .right _ fun d => .right _ fun K => ?_
  refine ((Sess.same_outer U n.Qa n.Qs (a, image a.2 d.secret) B d K).symm.left _).trans ?_
  rw [bind_map_left]
  refine Sess.same_right (Runs.serve (J := fun _ => True) (fun y s _ _ => Runs.all _) (Sess.runs_outer U n.Qa n.Qs _ B d K) trivial)
    fun r h => .of_eq ?_
  rw [finish, ← h.1.1]; rfl
/-- The same game over the first desk, whose keys are `K'`. -/
def deskGame (k : Public) (d : Deal Γ.ρ) (K K' : Sess.Keys Γ) : OnHashes Γ Bool :=
  (Sess.outer U n.Qa n.Qs k B d K).serve (low U.1 k) (real₀ k d K, K', fun _ => 0) >>= fun r => (fun p => decide p) <$> finish k r.1
theorem given_mixed (k : Public) (d : Deal Γ.ρ) (K K' : Sess.Keys Γ) : Sess.given₀ U k d (mixed U K K') = Sess.given₀ U k d K := by
  refine congrArg (Prod.mk _) (funext fun i => ?_)
  split_ifs with c
  · refine congrArg (fun f => some (k, ({} : Ledger Γ), ({ key := d.heldBy i, pair := f } : Vault Γ))) (funext fun l => if_neg fun h => ?_)
    rcases le_total i l with e | e
    · exact h.1 (by rwa [min_eq_left e])
    · exact h.2 (by rwa [max_eq_left e])
  · rfl
theorem shown_first (k : Public) (d : Deal Γ.ρ) (K K' : Sess.Keys Γ) :
    shown U.1 (real₀ k d K, K', fun _ => 0) = real₀ k d (mixed U K K') := by
  refine congrArg (Sess.Real.mk · _) (funext fun i => congrArg (Vault.mk _ · _ _ _) (funext fun l => if_congr ?_ rfl rfl))
  rcases le_total i l with e | e
  · rw [min_eq_left e, max_eq_right e]
  · rw [min_eq_right e, max_eq_left e, and_comm]
theorem fixed_desk (G) (k : Public) (d : Deal Γ.ρ) (K K' : Sess.Keys Γ) :
    fixed G (deskGame n U B k d K K') = fixed G ((fun p => decide p) <$> dealtGame n U B k d (mixed U K K')) := by
  have e := fixed_abs G (shown U.1) (low_step k G U) (Sess.runs_outer U n.Qa n.Qs k B d K) (real₀ k d K, K', fun _ => 0)
  rw [dealtGame, _root_.map_bind, fixed_bind, Sess.outer, given_mixed, ← Sess.outer, ← shown_first, ← e, fixed_map, PMF.bind_map, deskGame, fixed_bind]
  rfl
theorem below_last (f) (s : (above n U).σ) (t) :
    ((above n U).last f s).serve (below U.1) t = (·, t) <$> (fun p => decide p) <$> finish s.1 (f, s.2.1) := by
  refine (serve_map ..).trans ((congrArg _ (still_accepts (f' := (world Γ).hash) (fun _ => rfl) ..)).trans ?_)
  simp only [finish, Functor.map_map]
  exact (Functor.map_map (f := OnHashes Γ) ..).trans (congrArg (· <$> _) (funext fun _ => congrArg (·, t) (decide_eq_decide.2 .rfl)))
theorem chance_first : (first U.1).chance ((above n U).run B) = (lazy (hashLaws Γ) (do
    let K' ← sample (Common.unif (Sess.Keys Γ)); let a ← sample (Common.unif (Rho × Mat)); let d ← sample (Sess.dealing Γ)
    let K ← sample (Common.unif (Sess.Keys Γ)); deskGame n U B (a, image a.2 d.secret) d K K') (fun _ => none) true).toReal := by
  rw [first_eq, Hop.comp_on, Hop.chance_on, show laws (above n U).ν Ora.law = hashLaws Γ from funext fun x => by cases x <;> rfl]
  refine congrArg (fun p => (lazy (hashLaws Γ) p (fun _ => none) true).toReal) ?_
  refine congrArg (Prog.draw _) (funext fun K' => congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun d =>
    congrArg (Prog.draw _) (funext fun K => ?_))))
  generalize hk : ((a, image a.2 d.secret) : Public) = k
  show (B (Sess.given₀ U k d K)).serve (Law.nest (above n U).host (below U.1)) ((k, Sess.top₀ U k (d.estimate ∅), real₀ k d K), K', fun _ => 0) >>=
    (fun r => ((above n U).last r.1 r.2.1).serve (below U.1) r.2.2 >>= fun r => pure r.1) = deskGame n U B k d K K'
  have e := serve_abs (fun u : Sess.Top Γ × Sess.Real Γ × Seeds Γ => (((k, u.1, u.2.1), u.2.2) : (above n U).σ × Seeds Γ))
    (h := Law.nest (Sess.ruling U n.Qa n.Qs k) (low U.1 k)) (h' := Law.nest (above n U).host (below U.1))
    (fun x u => by simp only [Law.nest, low, above, serve_map, serve_serve_pair, Functor.map_map]; rfl) (B (Sess.given₀ U k d K))
    (Sess.top₀ U k (d.estimate ∅), real₀ k d K, K', fun _ => 0)
  rw [← e, deskGame, Sess.outer, serve_serve_pair]
  simp only [bind_map_left, below_last, bind_pure_comp, Functor.map_map]
  rfl

theorem game_le : (model Γ n.Qa n.Qs).adv (world Γ).env U.1 plainWin B ≤ (first U.1).chance ((above n U).run B) := by
  refine ((same_dealt n U B).pr _).le.trans ?_
  have e (p : OnHashes Γ Prop) : (world Γ).env.Pr p = (lazy (hashLaws Γ) p (fun _ => none) True).toReal :=
    congrArg (fun q : PMF Prop => (q True).toReal) ((congrArg (Env.law · p) Sess.env_world).trans (Env.law_random ..))
  refine (e _).le.trans ?_
  rw [chance_first, ← mean_ind_true, ← mean_ind_eq]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) (averaged _ _ _ _ (hashLaws Γ) _ _ ind (fun b => ind (b = true)) fun G => le_of_eq ?_)
  change mean _ _ = mean _ _
  simp only [fixed_bind, fixed_sample, mean_bind, fixed_desk, fixed_map, mean_map, decide_eq_true_eq]
  refine Eq.trans (congrArg _ (funext fun a => Eq.trans (congrArg _ (funext fun d => ?_)) (mean_comm ..))) (mean_comm ..)
  exact (Sess.mean_mixed U _).trans (mean_comm ..)

end Glaze.Game.Quantum.Sessions.Cutting

namespace Glaze.Game.Quantum.Sessions
theorem cut : Cut := ⟨fun _ n U B row => ⟨Cutting.game_le n U B, Cutting.orderly n U B row⟩, Cutting.counts⟩
end Glaze.Game.Quantum.Sessions
