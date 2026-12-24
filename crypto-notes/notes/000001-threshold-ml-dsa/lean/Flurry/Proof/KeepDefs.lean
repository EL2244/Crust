import Flurry.Proof.Plan
import Flurry.Proof.BudgetBound
import Common.MLDSA
import Common.Basic
/-! # Keeping: a guarded game refines, for each key id and each root, a state of the budget machine

For a key id and a root, the keys with that id become the machine's processes with their budgets at that root, the parties
that opened under it its list of opened parties, the gifts under it its gifts, the Reveals under it its bound requests,
and the Answers under it its settled loads. The list of invitations is the game's whole list, which `Inv.invite` allows.
`Base` and `Agreed` hold the fields of `Mem.Inv` that need no budgets, and a few more that the steps use. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting}

/-- The opening of `kid`, if a party opened under it. -/
def Mem.openingOf (s : Mem G) (kid : Dig) : Option (Opening G) := (s.opened.find? fun e => e.2.1 = kid).map (·.2.2)
/-- The machine's board for `kid`: the makers from its opening, or the empty set. -/
def Mem.board (s : Mem G) (kid : Dig) : Budget.Board G.N (Request G) :=
  let D := (s.openingOf kid).elim ∅ (·.D)
  ⟨G.T, (G.row #D).B, G.P * 2 ^ 32, G.C, D, Request.S⟩
def Key.proc (k : Key G) (l : Fin 128) : Budget.Proc G.N Dig := ⟨k.i, k.budget l, k.checked, k.nu⟩
/-- The process of the key with the number `p`, if its id is `kid`. -/
def Mem.proc (s : Mem G) (kid : Dig) (l : Fin 128) (p : ℕ) : Option (Budget.Proc G.N Dig) :=
  (s.keys p).bind fun k => if k.kid = kid then some (k.proc l) else none
/-- A tag as a gift under `kid`. -/
def giftOf (kid : Dig) : Dig × Party G × Party G × Note → Option (Party G × Party G × Dig × ℕ)
  | (x, i, j, .gift nu γ) => if x = kid then some (i, j, nu, γ) else none
  | _ => none
/-- The machine's state for `kid` at the root `l`. -/
def Mem.proj (s : Mem G) (kid : Dig) (l : Fin 128) : Budget.State G.N (Request G) Dig :=
  ⟨s.proc kid l, (s.opened.filter fun e => e.2.1 = kid).map (·.1), s.invited, s.given.filterMap (giftOf kid),
    (s.revealed.filter fun e => e.2.1.kid = kid).map fun e => (e.1, e.2.2.2),
    (s.charged.filter fun e => e.2.1.kid = kid).map fun e => (e.1, e.2.1, G.load e.2.2 l)⟩
/-- The first fields of `Mem.Inv`, and two more: a tag names a key id that a party opened, and `loose` is false. -/
structure Mem.Base (s : Mem G) : Prop where
  offers : ∀ o a, s.offers o = some a → o < s.next ∧ a.i ∉ G.C ∧ s.keys o = none ∧ s.tokens o = none
  keys : ∀ κ k, s.keys κ = some k → κ < s.next ∧ k.i ∉ G.C ∧ k.i ∈ k.D ∧ G.T ≤ #k.D ∧ s.tokens κ = none ∧
    (k.checked → k.done ≠ none) ∧ (∃ e, (k.i, k.kid, e) ∈ s.opened ∧ e.Gives k.grp k.D k.terms k.ds ∧
      (k.done = none → e = k.toOpening)) ∧ ∀ d, k.done = some d → (k.i, k.grp, k.vouch d.1, k.ds) ∈ s.finished
  tokens : ∀ τ a, s.tokens τ = some a → τ < s.next ∧ ∃ k, s.keys a.key = some k ∧ ∀ ct, a.bound = some ct →
    ct.kid = k.kid ∧ G.T ≤ #ct.S ∧ ct.S ⊆ k.D ∧ k.i ∈ ct.S ∧ a.cm = ct.L k.i ∧ s.Bound ct k.i ∧ (k.i, ct) ∉ s.answered ∧
    ∀ τ' a' k', s.tokens τ' = some a' → a'.bound = some ct → s.keys a'.key = some k' → k'.i = k.i → τ' = τ
  opened : s.opened.length ≤ G.U ∧ (s.opened.map fun e => (e.1, e.2.1)).Nodup ∧
    (∀ e ∈ s.opened, ∀ e' ∈ s.opened, e.2.1 = e'.2.1 → e.2.2 = e'.2.2) ∧
    ∀ e ∈ s.opened, e.1 ∉ G.C ∧ e.1 ∈ e.2.2.D ∧ G.T ≤ #e.2.2.D
  finished : ∀ i grp r ds, (i, grp, r, ds) ∈ s.finished → ∃ e, (i, r.kid, e) ∈ s.opened ∧ e.Gives grp r.D r.terms ds
  vouched : ∀ i r, (i, r) ∈ s.vouched → ∃ grp ds, (i, grp, r, ds) ∈ s.finished
  revealed : (s.revealed.map fun e => (e.1, e.2.2.2)).Nodup ∧ ∀ i r msg ct, (i, r, msg, ct) ∈ s.revealed →
    ct.kid = r.kid ∧ G.T ≤ #ct.S ∧ ct.S ⊆ r.D ∧ i ∈ ct.S ∧ i ∉ G.C ∧ (∃ grp ds, (i, grp, r, ds) ∈ s.finished) ∧
    ∀ j ∈ r.D \ G.C, s.Opened r.kid j
  answered : s.answered.Nodup ∧ ∀ i ct, (i, ct) ∈ s.answered → s.Bound ct i
  invited : s.invited.Nodup
  given : ∀ e ∈ s.given, ∃ i o, (i, e.1, o) ∈ s.opened
  loose : ¬ s.loose
/-- The fields of `Mem.Inv` on sums and charges. -/
structure Mem.Agreed (s : Mem G) : Prop where
  sums : s.sums.map (fun e => (e.1, e.2.1)) = s.opened.map fun e => (e.1, e.2.1)
  made : ∀ κ k, s.keys κ = some k → (k.done = none → k.made) ∧ (k.made → (k.i, k.kid, k.sum) ∈ s.sums ∧
    (k.checked → ∀ j ∈ k.D \ G.C, (j, k.kid, k.sum) ∈ s.sums))
  agreed : ∀ kid i j x, (kid, i, j, .agree x) ∈ s.given → (i, kid, x) ∈ s.sums
  backed : ∀ i r, (i, r) ∈ s.vouched → ∃ x, ∀ j ∈ r.D \ G.C, (j, r.kid, x) ∈ s.sums
  charged : s.charged.map (fun e => (e.1, e.2.1)) = s.answered
/-- The property that `Keeping` names. -/
def Mem.Sound (s : Mem G) : Prop := s.Base ∧ s.Agreed ∧ ∀ kid l, Budget.Inv (s.board kid) G.C (s.proj kid l)
end Flurry
