import Moulin.Proof.Majority.Link.ComCoin
import MoulinUnaided.Proof.Whole.Kem.Lift
import MoulinUnaided.Proof.Whole.Kem.MeanBase
import MoulinUnaided.Whole.Pairwise.KemHosts
open MoulinUnaided.Whole.Pairwise.KemCode
noncomputable section
namespace MoulinUnaided.Whole.Setting
open Classical Shared.Games Common MoulinUnaided.Box Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (Site Hash Ans marks serve_stay read)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (hosts given)
open Shared.Gauss (Key)
open _root_.Common (Game Layer Gains Sends onBelow)
open Common.ExpandA (With)
open Moulin.Proof.Called (via_via serve_via)
open Moulin.Proof.Box (X)
section
variable {Q Q' Z σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem aside_up (ν : (z : Z) → PMF (V z)) (p : Prog Q R β) :
    aside ν (p.via fun y => (call (Sum.inl y) : Prog (Q ⊕ Z) (Two R V) _)) = p := by
  have all (T) : Prod.fst <$> (p.via fun y => (call (Sum.inl y) : Prog (Q ⊕ Z) (Two R V) _)).serve (keeps ν) T = p := by
    induction p with
    | ret a => rfl
    | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x f ih => exact congrArg (Prog.ask _) (funext ih)
  exact all _
theorem serve_along (φ : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, h' x (φ s) = (fun r => (r.1, φ r.2)) <$> h x s) (p : Prog Q R β) (s : σ) :
    p.serve h' (φ s) = (fun r => (r.1, φ r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x f ih =>
    show h' x (φ s) >>= _ = _ <$> (h x s >>= _)
    rw [e, bind_map_left, _root_.map_bind]
    exact bind_congr fun r => ih r.1 r.2
theorem hosts_serve {G : Moulin.Engine.Setup} {N : Pairwise.OnHosts.Hosts G} (K : Kem)
    {g : (z : Site) → Prog Q R (Pairwise.KemCode.Val z)} {g' : (z : Site) → Prog Q' R' (Pairwise.KemCode.Val z)}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ} (e : ∀ z, (g z).serve h s = (·, s) <$> g' z) :
    (hosts (N := N) K g).serve h s = (·, s) <$> hosts K g' :=
  congrArg (Prog.draw _) (funext fun _ => (Moulin.Proof.Called.serve_via ..).trans (serve_stay e _))
end

end MoulinUnaided.Whole.Setting
