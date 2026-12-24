import Gyre.Engine.Proof.Steps
/-! # What holds in each reachable state of the real game that has met no luck -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- The transcript is true for the values that the sharings hold. -/
def TrueView (ω : Coins p) (sid : Sid p) : View p → Prop
  | .dealt D h :: V => (clear Γ H E ω sid D h fun i => (sid.1.keyPoly Γ H E ω i).eval 0).True V
  | _ => False
/-- `s'` extends `s`. -/
structure Extends (s s' : State p) : Prop where
  procs : ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x → ∃ x' : Proc p, s'.procs[n]? = some x' ∧ x'.party = x.party ∧ x'.task = x.task ∧
    (∀ M, x.members = some M → x'.members = some M ∧ x'.own = x.own) ∧ x.view <+: x'.view ∧ (x.halted → x'.halted ∧ x'.view = x.view)
  said : s.said <:+ s'.said
  disclosed : s.disclosed <:+ s'.disclosed
  disk : s.disk <+: s'.disk
  first : s.first <:+ s'.first
structure Inv (ω : Coins p) (s : State p) : Prop where
  /-- Processes belong to honest parties, and a process that joined a batch is its member there. -/
  honest : ∀ (n : ℕ) (x : Proc p), s.procs[n]? = some x → x.party ∉ p.C ∧ n < p.procs ∧
    (x.members = none → x.view = []) ∧ ∀ M, x.members = some M → s.member (x.task, M) x.party = some x ∧ M x.party = some n ∧
      p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task
  /-- A transcript begins with dealings that the member tested. -/
  tested : ∀ sid j x, s.member sid j = some x → x.view ≠ [] → ∃ D h V, x.view = .dealt D h :: V ∧ j ∈ D ∧ p.T ≤ #D ∧
    ∀ i, if i ∈ D then (sid.2 i).isSome ∧ ∃ k ∈ h i, if i ∈ p.C then ∃ v ∈ k.points, j ∈ passing sid.2 k v
      else (∃ y ∈ s.member sid i, y.own = some k) ∧ k = header (rowsOf sid) (ω.of ((sid.2 i).getD 0)) k.gamma else h i = none
  /-- After any transcript with the same dealings, a member's program is the program on sharings at its point. -/
  onPoly : ∀ sid j x, s.member sid j = some x → ∀ V, V ≠ [] → V.head? = x.view.head? →
    node Γ H E ω s sid j V = ((sharing Γ H E ω sid V).1.map (eval (point j)), (sharing Γ H E ω sid V).2) ∧
    (sharing Γ H E ω sid V).1.Low p.f
  /-- Statements come from members, at places of their own transcripts. -/
  said : ∀ j sid y, (j, sid, y) ∈ s.said → ∃ x, s.member sid j = some x ∧ match y with
    | .vouch V => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 = 2
    | .shares V v => V <+: x.view ∧ (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4} : Set ℕ) ∧
        v = (sharing Γ H E ω sid V).1.front.2.1.map (eval (point j))
    | .vote => x.halted ∧ (skeleton Γ H E sid x.view).2 = false
  /-- An echo passes only on a quorum. -/
  echoed : ∀ sid j x V, s.member sid j = some x → V ++ [.echoed] <+: x.view → p.T ≤ s.count sid (.vouch V)
  /-- Members agree up to each echo that one of them has passed, and on all that opens before the next message. -/
  agree : ∀ sid j j' x x' V V', s.member sid j = some x → s.member sid j' = some x' → V <+: x.view → V' <+: x'.view →
    (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4, 7} : Set ℕ) → (skeleton Γ H E sid V').1.front.1 ∈ ({3, 4, 7} : Set ℕ) →
    V <+: V' ∨ V' <+: V
  /-- A member that has locked holds a true transcript. -/
  locked : ∀ sid j x, s.member sid j = some x → (skeleton Γ H E sid x.view).2 = true → TrueView Γ H E ω sid x.view
  /-- A stored share is the point of the name's sharing, and it comes from a key generation that opened `ρ`. -/
  stored : ∀ j name v, (j, name, v) ∈ s.disk → v = (fun i => (keyPoly Γ H E ω name i).eval (point j)) ∧
    (∀ i, (keyPoly Γ H E ω name i).natDegree ≤ p.f) ∧ name.members ∈ s.born ∧
    ∃ x, s.member (.keygen, name.members) j = some x ∧ x.view = name.view ∧
      (skeleton Γ H E (.keygen, name.members) name.view).1 = .store name.rho name.t 0
  holds : ∀ x ∈ s.procs, ∀ name w B, x.task = .sign name w B → (s.stored x.party name).isSome
  /-- A first release after a lock was made by a locked member, once, and the count is that of its note. -/
  first : (s.first.map fun y => (y.1, y.2.1)).Nodup ∧ ∀ sid V k, (sid, V, k) ∈ s.first →
    (skeleton Γ H E sid V).2 = true ∧ k = (skeleton Γ H E sid V).1.front.2.2.length ∧ ∃ j v, (j, sid, .shares V v) ∈ s.said
  released : ∀ j sid V v, (j, sid, .shares V v) ∈ s.said → (skeleton Γ H E sid V).2 = true → ∃ k, (sid, V, k) ∈ s.first
  /-- A batch that was used has enough locked members, and none of its members disclosed. -/
  used : ∀ sid V k, (sid, V, k) ∈ s.first → lockView Γ H E s sid <+: V ∧ (∀ j, (j, sid) ∉ s.disclosed) ∧
    p.T ≤ #{j ∈ p.C | (sid.2 j).isSome} + #(used Γ H E s sid).lockers
  disclosed : ∀ j sid, (j, sid) ∈ s.disclosed → p.T ≤ s.count sid .vote
/-- Later states extend earlier ones, luck stays, and the invariant holds until luck. -/
def Invariant : Prop := ∀ (p : Setup) (Γ : Suite) (_ : Γ.Good) H E (ω : Coins p), p.Ok →
  (∀ s s', Later Γ H E ω s s' → Extends s s' ∧ (Lucky Γ H E ω s → Lucky Γ H E ω s')) ∧
  ∀ s, Reached Γ H E ω s → ¬ Lucky Γ H E ω s → Inv Γ H E ω s
end Gyre.Engine
