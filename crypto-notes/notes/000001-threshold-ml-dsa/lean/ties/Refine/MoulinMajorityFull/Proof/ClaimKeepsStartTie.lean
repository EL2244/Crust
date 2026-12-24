import Refine.MoulinMajorityFull.Proof.ClaimKeepsStart
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartHedge
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem tied_refused_below (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c n : ℕ) (hist hist' : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q)
    (hp : t.st.procs h = some p) (hpass : w.Passes k N h (startCall new dd)) (hh : ∀ z ∈ hist, z ∈ hist')
    (hgood : ∀ z ∈ hist', ¬ Bad (Tables.of k r d) z)
    (htakes : ({ q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 } :
      SignerQ B W).Takes (Tables.of k r d)) (x : List Bytes) {c' : ℕ} :
    Tied k N fin out last (Tables.of k r d) pq (n + 1) hist'
      (w.take h (startCall new dd) (.ok (.started none none,
        { q with party := { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ }, calls := q.calls + 1 }))).2
      ((St.count k h new dd (.started none none) (t.st.put h { p with calls := p.calls + 1 }), { t.held with seen := x },
        (unfeed ((feedBelow t u).hedged p.hedge c'))) : Beside k N fin out last) :=
  tied_noforward k N fin out last pq r d h new dd f c n hist hist' w
    (Beside.hedged ((t.1, { t.2.1 with seen := x }, t.2.2) : Beside k N fin out last) p.hedge c') u (tied_hedged (tied_seen ht x) p.hedge c') q p hq hp hpass hh hgood htakes
end Refine.MoulinMajorityFull
