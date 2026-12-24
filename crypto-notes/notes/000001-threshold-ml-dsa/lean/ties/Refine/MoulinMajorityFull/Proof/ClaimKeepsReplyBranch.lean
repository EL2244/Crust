import Refine.MoulinMajorityFull.Proof.ClaimSide
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

def ReplyGoal (d : Drawn) (h : Party G) (y : Handle) (cm pr : Bytes) (n : ℕ) (f : Fault) (c : ℕ) (m0 : ℕ)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (hist : List Point) (u : Fin 3 → Sixty) (q : SignerQ B W)
    (shown : Shown) (pts : List Point) (t' : Beside k N fin out last) : Prop :=
  (w.take h (.step y cm pr n) (SignerQ.call pq (Tables.of k r d) (.step y cm pr n) ⟨u, f, w.disk h, c⟩ q)).1 = shown ∧
  Tied k N fin out last (Tables.of k r d) pq (m0 + 1) (hist ++ pts)
    (w.take h (.step y cm pr n) (SignerQ.call pq (Tables.of k r d) (.step y cm pr n) ⟨u, f, w.disk h, c⟩ q)).2 t'

theorem reply_wire_le (r : RunOf G) : r.round ≤ r.wire ∧ r.wire ≤ r.round + 1 := by
  unfold RunOf.wire; split_ifs <;> omega
theorem reply_wire_k14 {r : RunOf G} (h : r.kind = 1 ∨ r.kind = 4) : r.wire = r.round := by
  unfold RunOf.wire; rw [if_neg fun x => by rcases h with e | e <;> omega]

structure ReplyAt (d : Drawn) (h : Party G) (y : Handle) (cm pr : Bytes) (n : ℕ) (f : Fault) (c : ℕ) (m0 : ℕ)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (hist : List Point)
    (q : SignerQ B W) (p : Proc G) (rn : RunOf G) : Prop where
  ht : Tied k N fin out last (Tables.of k r d) pq m0 hist w t
  hm0 : m0 < M
  hwq : w.proc h = some q
  hp : t.st.procs h = some p
  hpass : t.st.Passes k N h p (.step y cm pr n) ∧ c + 4 < 2 ^ 64
  hwpass : w.Passes k N h (.step y cm pr n)
  hqc : q.calls < 2 ^ 39
  hlive : p.dead = false ∧ y.1 = p.number
  hlk : p.runs.lookup y.2 = some rn
  hfl : rn.wire = n
  side : Side k N fin out last pq (Tables.of k r d) w t
  names : NamesSeen (Tables.of k r d) hist t

structure Forwarded (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (t : Beside k N fin out last)
    (u : Fin 3 → Sixty) (h : Party G) (y : Handle) (cm pr : Bytes) (n : ℕ) (f : Fault) (c : ℕ) (p : Proc G) (rn : RunOf G)
    (shown : Shown) (s' : St G) (d' : Hosts G) (b' : Lower k last) (pts : List Point) : Prop where
  hedge : ∃ r1 b1 l1, LowerAct k last X (.hedge p.hedge (upTo 3 c)) (feedBelow t u, []) r1 (b1, l1) ∧
    ∃ y' l2 q', Approvals.Path (LowerAct k last X) (respond k rn.c cm pr t.held) (b1, l1) (y', d') (b', l2) ∧
      (shown, s') = (t.st.put h { p with calls := p.calls + 1 }).after h { p with calls := p.calls + 1 } f y.2
        (if rn.kind = 5 then rn else (rn.digestAt X cm).keyed cm pr)
        (if (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind then
          keyAtX X ((rn.digestAt X cm).keyed cm pr).rho ((rn.digestAt X cm).keyed cm pr).t else []) cm pr y' ∧
      pts = l2 ++ q'
  keyAsked : (rn.kind = 1 ∨ rn.kind = 4) ∧ n = storesAt rn.kind →
    keyHashPt X ((rn.digestAt X cm).keyed cm pr).rho ((rn.digestAt X cm).keyed cm pr).t ∈ pts

end Refine.MoulinMajorityFull
