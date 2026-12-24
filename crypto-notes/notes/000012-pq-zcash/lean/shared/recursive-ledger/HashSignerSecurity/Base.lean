import Mathlib
/-! Shared definitions: chances, runs, tables over a graph of addresses, the abstract signer. -/
open Finset BigOperators
namespace HashSigs
open Classical in
/-- Chance of an event under the uniform law on a finite type. -/
noncomputable def pr {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ := 𝔼 ω, if E ω then (1 : ℝ) else 0

/-- Size of a finite type, as a real. -/
abbrev crd (X : Type) [Fintype X] : ℝ := Fintype.card X

/-- History (newest first) after n steps of a deterministic strategy against an oracle. -/
def run {Q A : Type} (adv : List (Q × A) → Q) (ans : List (Q × A) → Q → A) : ℕ → List (Q × A)
  | 0 => []
  | n + 1 => (adv (run adv ans n), ans (run adv ans n) (adv (run adv ans n))) :: run adv ans n

/-- The query q occurs in the history. -/
def asked {Q A : Type} (θ : List (Q × A)) (q : Q) : Prop := ∃ a, (q, a) ∈ θ

/-- Addresses, with the cells (values of other addresses, or secrets) that form the honest message. -/
structure Graph (Ad Sec Val Out : Type) where
  tr : Out → Val
  kids : Ad → List (Ad ⊕ Sec)
  rank : Ad → ℕ
  rank_lt : ∀ T T', Sum.inl T' ∈ kids T → rank T' < rank T

namespace Graph
variable {Ad Sec Val Out : Type} (G : Graph Ad Sec Val Out)
def cell (V : Ad → Out) (S : Sec → Val) : Ad ⊕ Sec → Val
  | .inl T => G.tr (V T)
  | .inr s => S s
/-- The honest message M_T. -/
def msg (V : Ad → Out) (S : Sec → Val) (T : Ad) : List Val := (G.kids T).map (G.cell V S)
/-- The table of full outputs, evaluated bottom up. -/
def tab (h : Ad → List Val → Out) (S : Sec → Val) (T : Ad) : Out :=
  h T ((G.kids T).attach.map fun c => match c with
    | ⟨.inl T', _⟩ => G.tr (tab h S T')
    | ⟨.inr s, _⟩ => S s)
termination_by G.rank T
decreasing_by exact G.rank_lt _ _ ‹_›

theorem tab_eq (h : Ad → List Val → Out) (S : Sec → Val) (T : Ad) :
    G.tab h S T = h T (G.msg (G.tab h S) S T) := by
  rw [tab, msg]; congr 1
  rw [← List.attach_map_val (l := G.kids T) (f := G.cell (G.tab h S) S)]
  apply List.map_congr_left
  rintro ⟨c | c, hc⟩ _ <;> rfl

theorem msg_congr {V V' : Ad → Out} {S S' : Sec → Val} {T : Ad}
    (h : ∀ c ∈ G.kids T, G.cell V' S' c = G.cell V S c) : G.msg V' S' T = G.msg V S T :=
  List.map_congr_left h

theorem tab_unique {h : Ad → List Val → Out} {S : Sec → Val} {V : Ad → Out}
    (hV : ∀ T, V T = h T (G.msg V S T)) : G.tab h S = V := by
  funext T
  induction' hr : G.rank T using Nat.strong_induction_on with r ih generalizing T
  rw [tab_eq, hV T]; congr 1
  apply msg_congr
  rintro (c | c) hc
  · simp only [cell]; rw [ih _ (hr ▸ G.rank_lt _ _ hc) c rfl]
  · rfl
end Graph

/-- What the proofs use of the scheme. A counter word is part of the address.
hid: not public. hit V T o: the output o meets the table's value for T. isF: FORS secret. -/
structure Abs (Ad Sec Val Out : Type) extends Graph Ad Sec Val Out where
  top : Ad
  hid : (Ad → Out) → Ad ⊕ Sec → Prop
  hit : (Ad → Out) → Ad → Out → Prop
  isF : Sec → Prop
  sel : Out → Set Sec
  leaf : Sec → Ad
  sel_F : ∀ D s, s ∈ sel D → isF s
  leaf_kids : ∀ s, isF s → kids (leaf s) = [.inr s]
  leaf_only : ∀ s T, isF s → .inr s ∈ kids T → T = leaf s
  hid_F : ∀ V s, isF s → hid V (.inr s)
  hid_single : ∀ V T c, c ∈ kids T → hid V c → kids T = [c]
  hid_up : ∀ V T, hid V (.inl T) → ∃ c ∈ kids T, hid V c ∧ ∀ s, c = .inr s → ¬ isF s
  hid_congr : ∀ V V', (∀ T, ¬ hid V (.inl T) → V' T = V T) → hid V' = hid V
  hit_congr : ∀ V V' T, (∀ T, ¬ hid V (.inl T) → V' T = V T) → ¬ hid V (.inl T) → hit V' T = hit V T
  top_open : ∀ V c, c ∈ kids top → ¬ hid V c
  hit_top : ∀ V o, hit V top o ↔ o = V top
  hit_edge : ∀ V T c o, c ∈ kids T → hid V c → (hit V T o ↔ tr o = tr (V T))

namespace Abs
variable {Ad Sec Val Out : Type} (A : Abs Ad Sec Val Out)
/-- Inner: an evaluation meets V_T, M_T is public, and the input differs. -/
def Inner (V : Ad → Out) (S : Sec → Val) (ev : Ad → List Val → Out → Prop) : Prop :=
  ∃ T M o, ev T M o ∧ A.hit V T o ∧ (∀ c ∈ A.kids T, ¬ A.hid V c) ∧
    M.length = (A.kids T).length ∧ M ≠ A.msg V S T
/-- T is a chain edge: V_T is public, M_T is a hidden chain value or start. -/
def chainEdge (V : Ad → Out) (T : Ad) : Prop :=
  ¬ A.hid V (.inl T) ∧ ∃ c ∈ A.kids T, A.hid V c ∧ ∀ s, c = .inr s → ¬ A.isF s
def EdgeChain (V : Ad → Out) (ev : Ad → List Val → Out → Prop) : Prop :=
  ∃ T z o, ev T [z] o ∧ A.hit V T o ∧ A.chainEdge V T
/-- All selected leaves are met: Cover, or Edge at a leaf, whatever set is opened. -/
def Leaves (V : Ad → Out) (ev : Ad → List Val → Out → Prop) (D : Out) : Prop :=
  ∀ s ∈ A.sel D, ∃ z o, ev (A.leaf s) [z] o ∧ A.hit V (A.leaf s) o
/-- Outcome of the descent when the parameter is the key's own. -/
def Desc (V : Ad → Out) (S : Sec → Val) (ev : Ad → List Val → Out → Prop) (D : Out) : Prop :=
  A.Inner V S ev ∨ A.EdgeChain V ev ∨ A.Leaves V ev D
open Classical in
/-- All public values (full outputs), with the secrets in Op opened. -/
noncomputable def view (V : Ad → Out) (S : Sec → Val) (Op : Set Sec) :
    (Ad → Option Out) × (Sec → Option Val) :=
  (fun T => if A.hid V (.inl T) then none else some (V T),
   fun s => if A.hid V (.inr s) ∧ s ∉ Op then none else some (S s))
/-- Share of digests covered by a list of digests. -/
noncomputable def cov [Fintype Out] {Q : ℕ} (L : Fin Q → Out) : ℝ :=
  pr fun D => ∀ s ∈ A.sel D, ∃ j, s ∈ A.sel (L j)
end Abs
end HashSigs
