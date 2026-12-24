import Gyre.Engine.Proof.Inv
/-! # What holds in each reachable state of the real game, with or without luck -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- The kind of node at which an event is taken. -/
def Event.kind : Event p → ℕ
  | .dealt .. => 9 | .sums _ => 0 | .coin _ => 1 | .echoed => 2 | .shown _ => 3 | .told => 4 | .message _ => 6
structure Basic (ω : Coins p) (s : State p) : Prop where
  honest : ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x → x.party ∉ p.C ∧ n < p.procs ∧
    (x.members = none → x.view = []) ∧ ∀ M, x.members = some M → s.member (x.task, M) x.party = some x ∧ M x.party = some n ∧
      p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task
  tested : ∀ sid j x, s.member sid j = some x → x.view ≠ [] → ∃ D h V, x.view = .dealt D h :: V ∧ j ∈ D ∧ p.T ≤ #D ∧
    ∀ i, if i ∈ D then (sid.2 i).isSome ∧ ∃ k ∈ h i, if i ∈ p.C then ∃ v ∈ k.points, j ∈ passing sid.2 k v
      else (∃ y ∈ s.member sid i, y.own = some k) ∧ k = header (rowsOf sid) (ω.of ((sid.2 i).getD 0)) k.gamma else h i = none
  said : ∀ j sid y, (j, sid, y) ∈ s.said → ∃ x, s.member sid j = some x ∧ match y with
    | .vouch V => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 = 2
    | .shares V v => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4} : Set ℕ) ∧
        v = (node Γ H E ω s sid j V).1.front.2.1
    | .vote => x.halted ∧ (skeleton Γ H E sid x.view).2 = false
  echoed : ∀ sid j x V, s.member sid j = some x → V ++ [.echoed] <+: x.view → p.T ≤ s.count sid (.vouch V)
  shown : ∀ sid j x V o, s.member sid j = some x → V ++ [.shown o] <+: x.view → ∃ P : List (Poly p), o = P.map (· 0) ∧
    2 * p.f + 1 ≤ #{i | s.valid sid (.shares V (P.map (·.at i))) i}
  fits : ∀ sid j x V e, s.member sid j = some x → V ≠ [] → V ++ [e] <+: x.view → (skeleton Γ H E sid V).1.front.1 = e.kind
  sized : ∀ sid j x V o, s.member sid j = some x → V ++ [.sums o] <+: x.view →
    o.length = (skeleton Γ H E sid V).1.front.2.1.length
  stored : ∀ j name v, (j, name, v) ∈ s.disk → name.members ∈ s.born ∧
    ∃ x, s.member (.keygen, name.members) j = some x ∧ x.view = name.view ∧
      (node Γ H E ω s (.keygen, name.members) j name.view).1 = .store name.rho name.t v
  holds : ∀ x ∈ s.procs, ∀ name w B, x.task = .sign name w B → (s.stored x.party name).isSome
  first : (s.first.map fun y => (y.1, y.2.1)).Nodup ∧ ∀ sid V k, (sid, V, k) ∈ s.first →
    (skeleton Γ H E sid V).2 = true ∧ k = (skeleton Γ H E sid V).1.front.2.2.length ∧ ∃ j v, (j, sid, .shares V v) ∈ s.said
  released : ∀ j sid V v, (j, sid, .shares V v) ∈ s.said → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s.first
  disclosed : ∀ j sid, (j, sid) ∈ s.disclosed → p.T ≤ s.count sid .vote
/-- The layer that needs no algebra. -/
def Reaches : Prop := ∀ (p : Setup) (Γ : Suite) (_ : Γ.Good) H E (ω : Coins p), p.Ok →
  (∀ s s', Later Γ H E ω s s' → Extends s s' ∧ (Lucky Γ H E ω s → Lucky Γ H E ω s')) ∧
  ∀ s, Reached Γ H E ω s → Basic Γ H E ω s
end Gyre.Engine
