import Gyre.Reshare.Proof.Inv
import Gyre.Engine.Proof.Basic
/-! # What holds in each reachable state, with or without luck -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

structure Basic (ω : Coins p) (s : State p) : Prop where
  honest : ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x → x.party ∉ p.C ∧ n < p.procs ∧ x.task.Ok ∧ x.party ∈ x.task.com.members ∧
    (x.members = none → x.view = []) ∧ ∀ M, x.members = some M → s.member (x.task, M) x.party = some x ∧ M x.party = some n ∧
      (∀ i, (M i).isSome → i ∈ x.task.com.members) ∧ x.task.com.T ≤ #{i | (M i).isSome} ∧
      #{i | (M i).isSome} ≤ x.task.com.T + x.task.com.f ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task
  tested : ∀ sid j x, s.member sid j = some x → x.view ≠ [] → ∃ D h V, x.view = .dealt D h :: V ∧ j ∈ D ∧ sid.1.com.T ≤ #D ∧
    ∀ i, if i ∈ D then (sid.2 i).isSome ∧ ∃ k ∈ h i, if i ∈ p.C then sid.1.com.cut k.sigma = k.sigma ∧ ∃ v ∈ k.points, j ∈ passing sid k v
      else (∃ y ∈ s.member sid i, y.own = some k) ∧ k = header (rowsOf sid) (dealt ω sid.1.com ((sid.2 i).getD 0)) k.gamma else h i = none
  said : ∀ j sid y, (j, sid, y) ∈ s.said → ∃ x, s.member sid j = some x ∧ match y with
    | .vouch V => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 = 2
    | .shares V v => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4} : Set ℕ) ∧
        if sid.1.kind matches .reshare .. then v = [] else v = (node Γ H E ω s sid j V).1.front.2.1
    | .vote => x.halted ∧ (skeleton Γ H E sid x.view).2 = false
  echoed : ∀ sid j x V, s.member sid j = some x → V ++ [.echoed] <+: x.view → sid.1.com.T ≤ s.count sid (.vouch V)
  shown : ∀ sid j x V o, s.member sid j = some x → V ++ [.shown o] <+: x.view → ∃ P : List (Poly p), o = P.map (· 0) ∧
    (∀ c ∈ P, sid.1.com.cut c = c) ∧ 2 * sid.1.com.f + 1 ≤ #{i | s.valid sid (.shares V (P.map (sid.1.com.at · i))) i}
  fits : ∀ sid j x V e, s.member sid j = some x → V ≠ [] → V ++ [e] <+: x.view → (skeleton Γ H E sid V).1.front.1 = e.kind
  sized : ∀ sid j x V o, s.member sid j = some x → V ++ [.sums o] <+: x.view →
    o.length = (skeleton Γ H E sid V).1.front.2.1.length
  stored : ∀ j name v, (j, name, v) ∈ s.disk → match name with
    | .born _ _ _ V rho t => name.sid ∈ s.born ∧ ∃ x, s.member name.sid j = some x ∧ x.view = V ∧
        (node Γ H E ω s name.sid j V).1 = .store rho t v
    | .moved old new _ _ V => j ∉ p.C ∧ j ∈ new.members ∧ name.sid.1.Ok ∧
        ∃ (J : Finset (Party p)) (P : Fin (5 * 256) → Poly p), J ⊆ old.com.members ∧ 2 * old.com.f + 1 ≤ #J ∧
          (∀ i ∈ J, i ∈ p.C ∨ (i, name.sid, .shares V []) ∈ s.said) ∧ (∀ k, old.com.cut (P k) = P k) ∧
          (∀ k, ∀ i ∈ J, i ∉ p.C → old.com.at (P k) i = (slice (node Γ H E ω s name.sid i V).1.sent j).getD k 0) ∧
          v = fun k => P k 0
  holds : ∀ x ∈ s.procs, ∀ n ∈ x.task.name, (s.stored x.party n).isSome
  first : (s.first.map fun y => (y.1, y.2.1)).Nodup ∧ ∀ sid V k, (sid, V, k) ∈ s.first →
    (skeleton Γ H E sid V).2 = true ∧ k = (skeleton Γ H E sid V).1.front.2.2.length ∧ ∃ j v, (j, sid, .shares V v) ∈ s.said
  released : ∀ j sid V v, (j, sid, .shares V v) ∈ s.said → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s.first
  disclosed : ∀ j sid, (j, sid) ∈ s.disclosed → sid.1.com.T ≤ s.count sid .vote
/-- The layer that needs no algebra. -/
def Reaches : Prop := ∀ (p : Setup) (Γ : Suite) (_ : Γ.Good) H E (ω : Coins p),
  (∀ s s', Later Γ H E ω s s' → Extends s s' ∧ (Lucky Γ H E ω s → Lucky Γ H E ω s')) ∧
  ∀ s, Reached Γ H E ω s → Basic Γ H E ω s
end Gyre.Reshare
