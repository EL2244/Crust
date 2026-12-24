import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinUnaided.Proof.Whole.Committees.ToldMarkTake
import MoulinUnaided.Whole.Game
open MoulinUnaided.Whole.Committees.Register
noncomputable section
namespace MoulinUnaided.Whole.Real.Mark
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise.KemCode (Val marks)
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open Common (Layer Game Nothing)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β : Type} (l : Places) (k : Kit G) (last : α → State G → X Bool)

theorem taking_host (x t) : (∃ a, (registering (β := β) l k last).host x t = pure a) ∨
    ∃ y f, (marks Up.isOra y → mark l k last x) ∧ (registering (β := β) l k last).host x t = f <$> call (Sum.inl y) := by
  rcases x with x | z
  swap; · exact .inr ⟨.inr z, _, fun _ => rfl, rfl⟩
  by_cases e : ∃ n v, x = .act (.go (n, none) v)
  · obtain ⟨n, v, rfl⟩ := e
    exact .inl ⟨_, rfl⟩
  have same : (registering (β := β) l k last).host (.inl x) t = ((Committees.Register.registering (β := β) k.base (family l k last)).host x t).via
      fun | .inl y => call (Sum.inl (Sum.inl y)) | .inr e => e.elim := by
    rcases x with b | x
    · rfl
    cases x with
    | go x v => obtain ⟨n, _ | y⟩ := x; exacts [absurd ⟨_, _, rfl⟩ e, rfl]
    | _ => rfl
  rw [same]
  rcases Committees.Register.taking_host (β := β) k.base (family l k last) x t with ⟨a, h⟩ | ⟨y, f, hy, h⟩
  · exact .inl ⟨a, congrArg (Prog.via _) h⟩
  · exact .inr ⟨.inl y, f, hy, congrArg (Prog.via _) h⟩
variable (L : Game (Input k.base) (Two (Up.Reply (net l k last) k.N) Val) β)
theorem over_pass {x} {u : ((registering l k last).comp L).σ} {y f} (h : (registering (β := β) l k last).host x u.1 = f <$> call (Sum.inl y)) :
    ((registering l k last).comp L).host x u = (fun r => ((f r.1).1, (f r.1).2, r.2)) <$> right (V₀ := Nothing) (L.host y u.2) := by
  show (fun r => (r.1.1, r.1.2, r.2)) <$> ((registering l k last).host x u.1).serve (L.inner Nothing) u.2 = _
  rw [h]
  show _ <$> (right (L.host y u.2) >>= fun r => pure (f r.1, r.2)) = _
  simp only [bind_pure_comp, Functor.map_map]
theorem over_host (x) (u : ((registering l k last).comp L).σ) : (∃ a t, ((registering l k last).comp L).host x u = pure (a, t, u.2)) ∨
    ∃ (y : _) (f : _ → _ × _), (marks Up.isOra y → mark l k last x) ∧ ((registering l k last).comp L).host x u =
      (fun r => ((f r.1).1, (f r.1).2, r.2)) <$> right (V₀ := Nothing) (L.host y u.2) := by
  rcases taking_host (β := β) l k last x u.1 with ⟨a, h⟩ | ⟨y, f, hy, h⟩
  · refine .inl ⟨a.1, a.2, ?_⟩
    show (fun r => (r.1.1, r.1.2, r.2)) <$> ((registering l k last).host x u.1).serve (L.inner Nothing) u.2 = _
    rw [h]; rfl
  · exact .inr ⟨y, f, hy, over_pass l k last L h⟩
end MoulinUnaided.Whole.Real.Mark
