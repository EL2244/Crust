import LargeTables.Statement.Engine.Batch

/-! # The engine for large groups: rules for programs and the supply

The premises of the theorem. By their types, forms read neither masks nor covers, and they read the wires of a lift only as a lifted value or as its parity.
So rule (W2') of proofs/seed-engine-large.md asks here only that a place reads wires of earlier rounds and that each value has a piece of its own in its mask.
The supply is any pair of additive maps with the property Shifts,
which is what the proof reads of Lemma 2 there. The rules are wider than in that file: later places may read a value of a mask that serves no place, a domain is
any set of zeros of its rows, and one slot, f = 0 and a block count of 1 are admitted. The file Supply shows it for words that are dealt on pair keys and mixed. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

namespace Setting
variable {G : Setting} {ρ : G.Rg}
variable (G) in
/-- Sizes and fixed shapes. -/
structure Ok : Prop where
  holders : 2 * G.f' + 1 ≤ Fintype.card G.H
  shapes : ∀ ρ, (G.laned ρ).Laned ∧ (G.plain ρ).Plain
  nodes : Injective G.nodeAt
  shown : #(G.shown G.f) = G.f + 1 ∧ #(G.shown G.f') = G.f' + 1

namespace Program
variable (P : G.Program)
/-- The term reads wires and lifts of rounds before r, wires only in slots S that they use, and a lifted value only times a multiple of 2^(n - m). -/
def Reads (r : ℕ) (S : Finset G.σ) : G.Term ρ → Prop
  | .prod x y => ∀ t ∈ x.terms ++ y.terms, P.role ρ t.2 ≠ .idle ∧ P.round t.2 < r ∧ S ⊆ (P.shape ρ t.2).used
  | .lifted l c => P.liftRound l ≠ 0 ∧ P.liftRound l < r ∧ P.gap l ∣ c
/-- The wire, its shape and its round. -/
def WireOk (x : G.Wire ρ) : Prop := (P.shape ρ x).used.Nonempty ∧ (P.role ρ x ≠ .idle → ρ ∈ P.rings) ∧ match P.role ρ x with
  | .known _ => (P.shape ρ x).used = univ ∧ ¬ P.output ρ x
  | .parity _ l _ => (P.shape ρ x).used = univ ∧ P.liftRound l ≠ 0
  | .chosen feed => ∀ j a, feed j a ∈ (P.shape ρ x).domain
  | .kept r => 2 ≤ r ∧ r ≤ P.depth
  | .drawn => True
  | _ => ¬ P.output ρ x
/-- A value lies on a kept wire, its unit moves it and no other value of this wire, and its covers have the round of the wire. -/
def ValueOk (v : G.Value ρ) (u : G.Kept ρ) : Prop := let r := P.round u.wire
  P.role ρ u.wire = .kept r ∧ u.pos.1 ∈ (P.shape ρ u.wire).used ∧ u.unit ∈ (P.shape ρ u.wire).domain ∧
  (∀ v' u', P.value ρ v' = some u' → u'.wire = u.wire → (G.kind ρ).out (u.unit u'.pos.1) u'.pos.2 = if v' = v then 1 else 0) ∧
  (∀ t ∈ P.reads u.how, P.Reads r {t.2.1.1} t.2.2) ∧ ∀ l, u.how = .elements l → ∀ t ∈ l, ∃ φ, P.cover ρ t.2.2 = some (r, φ)
/-- Each product of a row has an entry apart from those of x₀ and y₀, with its right factor. -/
def Laid (ρ : G.Rg) : Prop := let n := (P.blocks ρ).prod
  P.atX ρ < n ∧ P.atY ρ < n ∧ P.atX ρ ≠ P.atY ρ ∧ P.lead ρ (P.atX ρ) = none ∧ P.lead ρ (P.atY ρ) = none ∧
  ∀ y z i t, (P.row y z)[i]? = some t → P.entry ρ z i < n ∧ P.entry ρ z i ≠ P.atX ρ ∧ P.entry ρ z i ≠ P.atY ρ ∧
    ∃ t', ((P.lead ρ (P.entry ρ z i)).bind fun z' => (P.row y z'.1)[z'.2]?) = some t' ∧ t'.2.2.2 = t.2.2.2
/-- Rows in use that share a pair of weights have factors that are independent over the values, and so have wires in the test of form over the points.
A pair for each row with the factor 1 is one case, and a basis is another. -/
def Separates (ρ : G.Rg) : Prop :=
  (∀ a (w : G.Row ρ → G.V ρ), ∑ z with P.pair ρ z = a, w z • P.scale ρ z = 0 → (∀ z, (∀ y, P.row y z = []) → w z = 0) → ∀ z, P.pair ρ z = a → w z = 0) ∧
  ∀ a (w : G.Held ρ × Bool → G.P ρ), ∑ x with P.Tested x ∧ P.formPair ρ x = a, w x • P.formScale ρ x = 0 →
    ∀ x, P.Tested x → P.formPair ρ x = a → w x = 0
/-- A further row reads wires of the program, and on all values of the wires its value lies in the ideal of the values of the rows that are not further rows. -/
def Backed (e : G.Further ρ) : Prop := (∀ t ∈ P.further ρ e, P.Reads (P.depth + 1) ∅ t.2.2) ∧
  ∀ w, P.rowValue w (.further e) ∈ Ideal.span {a | ∃ z : G.Row ρ, (∀ e', z ≠ .further e') ∧ a = P.rowValue w z}
/-- The rules that read no set of holders. -/
structure Good : Prop where
  depth : 2 ≤ P.depth
  wires : ∀ ρ (x : G.Wire ρ), P.WireOk x
  values : ∀ ρ v u, P.value ρ v = some u → P.ValueOk v u
  covers : ∀ ρ t r φ, P.cover ρ t = some (r, φ) → ρ ∈ P.rings ∧ 2 ≤ r ∧ r ≤ P.depth ∧ ∀ a ∈ φ, P.Reads r ∅ a
  lifts : ∀ ρ l u, P.lift ρ l = some u → ρ ∈ P.rings ∧ G.bit ∈ P.rings ∧ 1 ≤ u.m ∧ u.m ≤ (G.down ρ l).n ∧ 2 ≤ u.round ∧ u.round ≤ P.depth ∧
    ∀ φ ∈ u.form, ∀ a ∈ φ, P.Reads u.round univ a
  checks : ∀ ρ ∈ P.rings, P.blocks ρ ≠ [] ∧ (P.blocks ρ).length ≤ G.top ∧ (∀ b ∈ P.blocks ρ, 1 ≤ b ∧ b ≤ 8) ∧ P.Laid ρ ∧ P.Separates ρ
  further : ∀ ρ (e : G.Further ρ), P.Backed e

/-! ## The supply -/
/-- The wire has a draft. -/
def Drafted (x : G.Held ρ) : Prop := P.slice x ≠ 0 ∧ (∀ l, x ≠ .root l) ∧ ∀ l, x ≠ .iota l
/-- The cover is in use. -/
def Veils : G.Veil ρ → Prop | .prog t => (P.cover ρ t).isSome | .square l => P.liftRound l ≠ 0 | .opened _ => ρ ∈ P.rings
/-- The lift has a form, and so a cover over bits. -/
def Formed (l : G.Lift ρ) : Prop := ((P.lift ρ l).bind (·.form)).isSome
/-- The slots of a vector of points of all holders. -/
def slotsOf (ρ : G.Rg) (y : G.H → G.P ρ) (s : G.σ) : G.P ρ := (G.kind ρ).extend univ y ((G.kind ρ).slots.a s)
/-- **The codes.** The vectors d are words of their codes, where chosen rows have the slots that the private values δ give: a wire fits its degree and
domain, a value by elements is what it reads of its covers, a cover over bits has the parities of ϱ, and zero covers vanish. -/
def Words (d : G.H → G.Drafts) (δ : G.H → G.Priv) : Prop := ∀ ρ,
  (∀ x, P.Drafted x → (G.kind ρ).Fits univ ((P.held x).deg G.f) (fun j => (d j).1 ρ x) ∧ (P.held x).values univ (fun j => (d j).1 ρ x) ∈ (P.held x).domain) ∧
  (∀ x feed, P.role ρ x = .chosen feed → (P.shape ρ x).values univ (fun j => (d j).1 ρ (.prog x)) = ∑ p, feed p (δ p)) ∧
  (∀ v u l, P.value ρ v = some u → u.how = .elements l → (G.kind ρ).out (slotsOf ρ (fun j => (d j).1 ρ (.prog u.wire)) u.pos.1) u.pos.2 =
    (l.map fun t => t.1 * (G.kind ρ).out (slotsOf ρ (fun j => (d j).2.1 ρ (.prog t.2.2)) t.2.1.1) t.2.1.2).sum) ∧
  (∀ l, P.Formed l → ∀ s, (G.kind G.bit).out (slotsOf G.bit (fun j => (d j).2.2 ρ l) s) =
    (G.kind G.bit).out ((G.down ρ l).red (slotsOf ρ (fun j => (d j).1 ρ (.seed l)) s))) ∧
  (∀ l, P.liftRound l ≠ 0 → ∀ s, (G.kind ρ).out (slotsOf ρ (fun j => (d j).2.1 ρ (.square l)) s) = 0) ∧
  (ρ ∈ P.rings → ∀ t s, slotsOf ρ (fun j => (d j).2.1 ρ (.opened t)) s = 0)
/-- Two drafts agree on all that is in use. -/
def Agree (d d' : G.Drafts) : Prop := ∀ ρ, (∀ x, P.Drafted x → d.1 ρ x = d'.1 ρ x) ∧ (∀ t, P.Veils t → d.2.1 ρ t = d'.2.1 ρ t) ∧
  ∀ l, P.Formed l → d.2.2 ρ l = d'.2.2 ρ l
/-- **What the proof reads of Lemma 2.** Under each digest g of a name, any words that vanish on C', with any private values of dealers outside C', are the drafts of some hidden streams
on which all lists vanish. -/
def Shifts (C' : Finset G.H) : Prop := ∀ g (d : G.H → G.Drafts) (δ : G.H → G.Priv), (∀ j ∈ C', d j = 0 ∧ δ j = 0) → P.Words d δ →
  ∃ u : G.Streams, (∀ k, ¬ Disjoint (G.members k) C' → u k = 0) ∧ ∀ j, P.list g j (u, δ j) = 0 ∧ P.Agree (P.draft g j (u, δ j)) (d j)
/-- A party reads the streams of its own keys only. The theorem does not need this, and a supply that parties can run has it. -/
def Local : Prop := ∀ g j (u : G.Streams), (∀ k, j ∈ G.members k → u k = 0) → P.draft g j (u, 0) = 0 ∧ P.list g j (u, 0) = 0
/-- The sum of 1/k over the rings in use. -/
def load : ℝ := ∑ ρ ∈ P.rings, 1 / (residues (G.Λ ρ) : ℝ)
end Program
end Setting
end LargeTables
