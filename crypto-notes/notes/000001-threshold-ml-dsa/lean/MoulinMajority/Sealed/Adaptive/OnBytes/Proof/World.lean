import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Plan
import MoulinMajority.Sessions.Proof.World
import Common.Threshold.Proof.Hierarchy
/-! # The machines around an adversary, as one game on oracles -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (serve_bind' serve_nest via_call')
open MoulinMajority.Threshold (pr_lazy)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type}
variable {D : Form G V}

theorem aside_alone {Q : Type} {R : Q → Type} (ν) (p : Prog Q R α) : aside ν (alone p) = p := by
  have : ∀ t, Prod.fst <$> (alone p).serve (Common.keeps ν) t = p := by
    intro t
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  exact this _
variable {fin : α → Seats D → X Bool}
theorem world_run' (A) : (worldBy D fin).run A () = Hop.play (opening' D) moving' (fun f s => aside' (fin f s)) A := by
  rw [← aside_alone (worldBy D fin).ν (Hop.play ..), alone, via_play]; rfl
theorem world_on' {Z τ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (Unit × τ)) (h : (x : Svc G) → τ → Prog Z W (x.Ans × τ))
    (l : Bool → τ → Prog Z W Bool) (A) : (Game.on ν f h l).chance ((worldBy D fin).run A) =
      (Game.on ν (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' D).serve h y.2) (Law.nest moving' h)
        fun a s => (aside' (fin a s.1)).serve h s.2 >>= fun r => l r.1 r.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [world_run', Hop.play, serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
def lifted (p : X α) : Prog (Oracle G) (Oracle.Ans G) α := p.via fun z => .ask (.inl z) .ret
/-- The set-up, with the machines that fell in it corrupt from the start. -/
def start' (D : Form G V) : Prog (Oracle G) (Oracle.Ans G) (Start D × Config (layered D)) := (fun r =>
  ((r.1, fun i => if i ∈ r.2.2 then some (r.2.1 i) else none), ⟨⟨r.1, r.2.2.map .corrupt⟩, r.2.1, r.2.2⟩)) <$> (layered D).setup
theorem adv_eq' (win : Goal (layered D) α) (A) : chance D win A =
    (Game.on (Oracle.law G) (start' D) (model D).answer fun f c => (fun b => decide b) <$> win f c).chance A := by
  rw [chance, pr_lazy, chance_on]
  refine congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, start', _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc]
theorem serve_aside (K) (p : X α) : (aside' p).serve withKeys K = (·, K) <$> lifted (G := G) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem avg_pair {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (Φ : X × Y → ℝ≥0∞) :
    avg (unif (X × Y)) Φ = avg (unif X) fun x => avg (unif Y) fun y => Φ (x, y) := by
  simp only [avg, unif, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, Fintype.card_prod, Nat.cast_mul]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc]
theorem countable_oracle : ∀ z, Countable (Oracle.Ans G z) := fun z => by
  rcases z with z | (_ | ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)
  · cases z <;> infer_instance
  · infer_instance
  · cases z <;> infer_instance
  all_goals infer_instance
theorem pure_le {a b : Prop} {_ : Decidable a} {_ : Decidable b} (h : a → b) : (PMF.pure (decide a)) true ≤ (PMF.pure (decide b)) true := by
  by_cases u : a
  · simp [u, h u]
  · simp [u]
end MoulinMajority.Adaptive.Sealed.OnBytes
