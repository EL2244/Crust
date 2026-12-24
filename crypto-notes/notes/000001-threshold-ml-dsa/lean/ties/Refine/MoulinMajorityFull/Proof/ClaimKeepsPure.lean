import Refine.MoulinMajorityFull.Proof.ClaimKeeps
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

theorem comp_host_ret {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (x : Q) (s : L.σ) (s' : L'.σ)
    (r : R x × L.σ) (h : L.host x s = Prog.ret r) : (L.comp L').host x (s, s') = Prog.ret (r.1, r.2, s') := by
  simp only [Layer.comp, Law.nest, h, Prog.serve]
  rfl

theorem besideProg_pure (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (x : Move G) (u : Fin 3 → Sixty) (t : Beside k N fin out last)
    (r : x.Reply × St G) (h : St.host k N x t.1 = Prog.ret r) :
    (besideProg k (relayPlain k N fin) out last).step x u t = Prog.ret (r.1, ((r.2, t.2) : Beside k N fin out last)) := by
  show (fun r => (r.1, feedOut k (relayPlain k N fin) out last r.2)) <$>
    (Hop.raise ((besideOn k (relayPlain k N fin) out last).host x (feedIn k (relayPlain k N fin) out last t (List.ofFn u)))).via
      (toPoint k (relayPlain k N fin) out last) = _
  rw [show (besideOn k (relayPlain k N fin) out last).host x (feedIn k (relayPlain k N fin) out last t (List.ofFn u)) =
    Prog.ret (r.1, r.2, (feedIn k (relayPlain k N fin) out last t (List.ofFn u)).2) from
    comp_host_ret (relayPlain k N fin).layer _ x t.1 _ r h]
  rfl

theorem fedQ_pure (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (x : Move G) (u : Fin 3 → Sixty) (t : Beside k N fin out last)
    (r : x.Reply × St G) (h : St.host k N x t.1 = Prog.ret r) :
    (fedQ k N fin out last).step X x u t = PMF.pure (r.1, ((r.2, t.2) : Beside k N fin out last), []) := by
  show (tracedAt X.pt ((besideProg k (relayPlain k N fin) out last).step x u t)).map (fun r => (r.1.1, r.1.2, r.2)) = _
  rw [besideProg_pure k N fin out last x u t r h]
  simp [tracedAt, PMF.pure_map]
  rfl
end Refine.MoulinMajorityFull
