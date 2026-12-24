-- Counterpart under static corruption: `MoulinHelped.Proof.LinkMachJoin`.
import Common.Hops.Proof.On
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachBase
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} (k : Kit G)

theorem core_ora {τ : Type} (h : (x : SecretCall G) → τ → Sh (x.Reply × τ)) (p : X β) (t : τ) :
    (p.via (R' := Two (SecretCall.Reply (G := G)) Ora.Ans) fun y => .ask (.inr y) .ret).serve (Hop.under Ora.Ans h) t = (·, t) <$> onOra p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask z f ih => exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
theorem nest_low (last : α → Stand G → X Bool) :
    Law.nest (core last).host (Hop.under (core last).V (noted k (plain k))) = low k := by
  funext y σ
  rcases y with x | x
  · exact (congrArg _ (core_ora _ _ _)).trans (Law.map_bind ..)
  · exact Law.bind_assoc ..
theorem chance_via {I Q Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q') → σ → Prog Z V (R' x × σ)) (l : α → σ → Prog Z V Bool) (r : (x : Q) → Prog Q' R' (R x)) (B : I → Prog Q R α) :
    (Game.on ν f h l).chance (fun i => (B i).via r) = (Game.on ν f (fun x s => (r x).serve h s) l).chance B := by
  rw [chance_on, chance_on]; simp only [play, serve_via]
theorem shut_eq (last : α → Stand G → X Bool) (D : (Party G → Bytes) → Low G α) : (shut k).chance ((core last).run D) =
    (Game.on (laws Ora.law Cell.law) (second (begin k) >>= fun y => pure (y.1, Stand.init, y.2)) (low k)
      fun a s => (Log.verdict · s.2) <$> onOra (last a s.1)).chance D := by
  refine (comp_on ..).trans ?_
  rw [nest_low]
  congr 2
  funext a s
  exact (congrArg (· >>= _) (core_ora _ _ _)).trans (Law.map_bind ..)
end MoulinHelped.Adaptive.OnBytes.Linking.Mch
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.OnBytes.Linking.Mch
theorem joined : Joined := fun G k α last _ B => by
  rw [composes, funext (vault_run false B), shut_eq, chance_via, mach_eq]
  refine on_le _ (fun _ s t => t.1 = s) (fun g F F' h => ?_) (fun g x s t F F' r h => ?_) (fun g a s t r => ?_) B
  · have one (p : Sh ((Party G → Bytes) × HiddenStore G × Log)) (q : Mc _) (u : fixed g (second p) = fixed g q) :
        avg (fixed g (second p >>= fun y => pure (y.1, Stand.init, y.2))) F ≤
          avg (fixed g ((fun r => (r.1, (.init, r.2), {})) <$> q)) F' := by
      rw [fixed_map, ← u, avg_map]
      exact (congrArg (avg · F) (fixed_map g _ _)).le.trans ((avg_map ..).le.trans (avg_le_avg fun r _ => h _ _ _ rfl))
    exact one (begin k) (begin k) rfl
  · subst r
    rw [hostM, fixed_map, avg_map]
    exact avg_le_avg fun r _ => h _ _ _ rfl
  · subst r
    simp only [Bool.decide_coe, le_refl]
end MoulinHelped.Adaptive.OnBytes.Linking
