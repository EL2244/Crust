import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Whole.Committees.WideRowSpec
open MoulinUnaided.Whole.DigestLayer.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.Committees.Solvers
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.OnHosts (Up Public)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Values Unset Strings Sparse)
open _root_.Common (Layer Nothing Sends onBelow)
open Common.Hop (Solver)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} {s : Split G} {k : Kit G} {last : α → State G → X Bool} {x : Fin (s.n + 1)}

section
variable {ι : Type} (D : Hop.Caller fun y : ι × Public k.N × Chained G => y.2.2.Val)
theorem run_coding : (coding k ι).run D = coded k.A D := funext fun i => by
  have all (p : Prog _ (fun y : ι × Public k.N × Chained G => y.2.2.Val) Bool) (T) : Prod.fst <$> (p.serve (coding k ι).host () >>= fun r =>
      (coding k ι).last r.1 r.2).serve (keeps (coding k ι).ν) T = p.via (DigestLayer.OnHosts.ask k.A) := by
    induction p with
    | ret a => rfl
    | draw q c ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y c ih => exact congrArg (Prog.ask _) (funext fun _ => ih _)
  exact all _ _
theorem run_searching : (searching k ι).run D () = asked k.A D := by
  refine congrArg (aside _) ?_
  show (D ()).serve _ [] >>= _ = _
  generalize D () = p, ([] : List (Public k.N × Chained G)) = l
  induction p generalizing l with
  | ret a => rfl
  | draw q c ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask y c ih => exact congrArg (Prog.ask _) (funext fun _ => ih _ _)
end

open Quantum (Yields yields_map yields_bind yields_all) in
theorem yields_inner {I' Q' α' I'' Q'' α'' Z₀ β : Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type}
    {L : Layer I' R' α' I'' R'' α''} {o : Q' → Bool} {Inv : L.σ → Prop} (h : ∀ y s, ¬ o y → Inv s → Yields (L.host y s) (Inv ·.2))
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} (u : Law.Spends (Sum.elim o fun _ => true) p 0 fun _ _ => True) {s} (hs : Inv s) :
    Yields (p.serve (L.inner V₀) s) (Inv ·.2) := by
  have up {γ : Type} {q : Prog (Q'' ⊕ L.Z) (Two R'' L.V) γ} {P} (h : Yields q P) : Yields (right (V₀ := V₀) q) P := by
    induction q with
    | ret b => exact h
    | draw q g ih => exact fun b hb => ih b (h b hb)
    | ask y g ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
  induction p generalizing s with
  | ret b => exact hs
  | draw q g ih => exact fun b hb => ih b (u b hb) hs
  | ask y g ih =>
    rcases y with y | z
    · have e : o y = false := by simpa using u.1
      exact yields_bind.2 ((up (h y s (by simp [e]) hs)).imp fun r hr => ih r.1 (by simpa [e] using u.2 r.1) hr)
    · exact absurd u.1 (by simp)
end MoulinUnaided.Whole.Committees.Solvers
