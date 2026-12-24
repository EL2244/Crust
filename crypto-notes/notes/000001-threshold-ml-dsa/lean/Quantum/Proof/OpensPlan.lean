import Common.OracleGames.Proof.CoinCountPure
import Quantum.Proof.Joint
import Quantum.Statement.Tell
import Common.Prog
/-! # The steps of the proof of Opens

These statements are tools of the proof, and no claim names them. A joint state gives a vector for each value of the keys
and the secrets. The real run Ψ is compared with a run Ψ' of contractions, whose part with no disturbed key has one
weight in both games. U holds the addresses that are not shown. -/
noncomputable section
namespace Quantum.Opened
open Classical Common Common.Tell Finset Matrix
open scoped ENNReal
variable {Q α Z Y J K C : Type} {R : Q → Type} {S : Regs} [Fintype Y] [Fintype J] [Fintype K]

abbrev St (J K Y : Type) (S : Regs) := (J → K) × Y → S.Basis → ℂ
abbrev Flag (R : Q → Type) : Bool × Q → Type := fun c => R c.2
def nrm (Ψ : St J K Y S) : ℝ := (∑ w, mass (Ψ w)) / Fintype.card ((J → K) × Y)
/-- The mean over the keys of L. -/
def avg (L : Finset J) (Ψ : St J K Y S) : St J K Y S :=
  fun w z => (∑ u, Ψ (Joint.reset L u w.1, w.2) z) / Fintype.card (J → K)
def keep (P : (J → K) × Y → Prop) (Ψ : St J K Y S) : St J K Y S := fun w => if P w then Ψ w else 0
/-- The part of Ψ that reads each key of T and no other key of U. -/
def part (U T : Finset J) (Ψ : St J K Y S) : St J K Y S := avg (U \ T) (∑ A ∈ T.powerset, (-1 : ℂ) ^ A.card • avg A Ψ)
variable (G : Opening R Z Y J K C) (z : Z)
def unshown (xs : List Q) : Finset J := univ.filter (· ∉ G.shown xs)
/-- The mean over the secrets that fit the record and have the same cells on Θ. -/
def cond (fit : (J → K) × Y → Prop) (Θ : Set J) (Ψ : St J K Y S) : St J K Y S := fun w =>
  let A := univ.filter fun y => fit (w.1, y) ∧ ∀ j ∈ Θ, G.cell y j = G.cell w.2 j
  if fit w then fun b => (∑ y ∈ A, Ψ (w.1, y) b) / A.card else 0
/-- The projection W on safe sets, and with cond the projection Z W. -/
def onSafe (xs : List Q) (F : Set J → St J K Y S → St J K Y S) (Ψ : St J K Y S) : St J K Y S :=
  ∑ T ∈ (unshown G xs).powerset, if G.safe xs (G.shown xs ∪ T) then F (G.shown xs ∪ T) (part (unshown G xs) T Ψ) else 0
/-- The address and key that the first call of a routine names. -/
def named {β : Type} : Prog (Bool × Q) (Flag R) β → Option (J × K) | .ask c _ => G.names c.2 | _ => none
/-- The routine draws nothing and makes asks alone, which all name a. -/
def Names (o : Q → Bool) {β : Type} (a : Option (J × K)) : Prog (Bool × Q) (Flag R) β → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask c k => asks o c ∧ G.names c.2 = a ∧ ∀ r, Names o a (k r)
/-- The slots of a layer that name the address a, on the true oracle or on the table alone. -/
def atAddr (real : Bool) (xs : List Q) (l : Finset (Fin S.K)) (f : S.X → Prog (Bool × Q) (Flag R) S.V) (a : Option J)
    (Ψ : St J K Y S) : St J K Y S := fun w => shift l (fun x => if (named G (f x)).map Prod.fst = a then Joint.value
      (fun c : Bool × Q => some (if real then G.oracle (z, w.2, w.1) xs c.2 else G.table z xs c.2)) (f x) else 0) (Ψ w)
/-- O less the part from E_j to E_j that reads the cell, scaled by s and projected. -/
def mend (fit : (J → K) × Y → Prop) (xs : List Q) (j : J) (O O₀ : St J K Y S → St J K Y S) (s : S.Basis → ℝ) (Ψ : St J K Y S) : St J K Y S :=
  if j ∈ G.shown xs then O Ψ else onSafe G xs (cond G fit) fun w b =>
    (O Ψ - avg {j} (O (avg {j} Ψ) - O₀ (avg {j} Ψ))) w b / (1 + 2 * s b / Fintype.card K : ℝ)
def layerP (fit : (J → K) × Y → Prop) (xs : List Q) (l : Finset (Fin S.K)) (f : S.X → Prog (Bool × Q) (Flag R) S.V)
    (Ψ : St J K Y S) : St J K Y S := (univ : Finset J).toList.foldl (fun Φ j =>
  mend G fit xs j (atAddr G z true xs l f (some j)) (atAddr G z false xs l f (some j))
    (fun b => #{i ∈ l | (named G (f (b.1 i))).map Prod.fst = some j}) Φ) (atAddr G z false xs l f none Ψ)
def askP (fit : (J → K) × Y → Prop) (xs : List Q) (x : Q) (r : R x) (Ψ : St J K Y S) : St J K Y S :=
  let O : St J K Y S → St J K Y S := keep fun w => G.oracle (z, w.2, w.1) xs x = r
  (G.names x).elim (O Ψ) fun a => mend G fit xs a.1 O (keep fun _ => G.table z xs x = r) (fun _ => 1) Ψ
/-- The bound for a tree that plays the two games. -/
def GameOpens : Prop := ∀ (Q α Z Y J K C : Type) (R : Q → Type) (S : Regs) [Fintype Z] [Nonempty Z] [Fintype Y] [Nonempty Y]
  [Fintype J] [Fintype K] [Nonempty K] (G : Opening R Z Y J K C) o (t : Tree S (Bool × Q) (Flag R) α) ψ (q d h : ℕ)
  (win : α → List Q → Prop), G.Law → mass ψ = 1 → t.Caps (asks o) (fun f => Names G o (named G f) f) q d h →
  let Pr b := chanceOn o (G.step b) G.oracle [] (t.shadow ψ) fun a _ => win a
  |Pr true - Pr false| ≤ 16 * (√(d * q) + h) ^ 2 / Fintype.card K
end Quantum.Opened
