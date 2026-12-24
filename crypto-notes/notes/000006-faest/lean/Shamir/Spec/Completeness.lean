import Shamir.Spec.Simulator
/-!
# Honest members finish

`Secure` alone would hold for a protocol that never delivers. Here nobody is corrupt, all members join with one identifier, and messages keep
being delivered.
-/
namespace Faest.Shamir
open Rep3 (Program)
open Prog hiding pure bind
variable {n : Nat}

/-- All have joined, and then at least N periods follow, in each of which every channel delivers its next message. -/
def Fair (ident : Bits) (input : Fin n → Input) (N : Nat) (h : List (Action n)) : Prop :=
  ∃ (start : List (Action n)) (periods : List (List (Action n))), h = start ++ periods.flatten ∧
    (∀ i, joined start i = some (ident, input i)) ∧ N ≤ periods.length ∧ ∀ g ∈ periods, ∀ i j, i ≠ j → .deliver i j ∈ g

/-- Whatever the streams are, all output the result of the program on their inputs and some coins, or all stop. -/
def Finishes : Prop := ∀ (n : Nat) (G : Committee n) (P : Program) (choice : Bits → Choice n) (B : Nat) ident,
  G.scheme.Laws → (choice ident).Valid G P B → ∃ N, ∀ input h, Fair ident input N h →
  ∀ (E : Setting n) σ, (∀ i, E.corrupt i = false) →
    let v := E.real (protocol G P.inputs choice) G.ids (cut G.ids B σ) h
    (∀ i, v.status i = .stopped) ∨ ∃ coins, ∀ i, v.status i = .output (G.roles.only (· = i) (P.run (G.roles.inputs P input) coins))

/-- 2^64 plus the length of the first toss, for each check. -/
def stopWeight (path : List (Op n)) : Nat := (path.map fun | .toss _ p 0 _ => 2 ^ 64 + p.vars | _ => 0).sum

/-- With uniform streams, they stop with probability at most about 2^-64 for each check of the branch that has the most. -/
def RarelyStops : Prop := ∀ (n : Nat) (G : Committee n) (P : Program) (choice : Bits → Choice n) (B : Nat) ident (w : Nat),
  G.scheme.Laws → (choice ident).Valid G P B →
  (∀ branch, (choice ident).listing.Branch branch → stopWeight ((choice ident).settings.path P.inputs branch) ≤ w) →
  ∃ N, ∀ input h, Fair ident input N h → ∀ (E : Setting n) i, (∀ i, E.corrupt i = false) →
    Prog.prob ((bits (G.ids.length * B)).bind fun σ =>
      .pure ((E.real (protocol G P.inputs choice) G.ids (cut G.ids B σ) h).status i matches .stopped)) ≤ (w : Rat) / 2 ^ 128

/-- If nobody is corrupt, the collision finder of `Secure` finds nothing, whatever the hash is. -/
def HonestNeverClash : Prop := ∀ (n : Nat) (G : Committee n) (P : Program) (choice : Bits → Choice n) (B : Nat),
  G.scheme.Laws → (∀ ident, (choice ident).Valid G P B) → ∀ (E : Setting n) Z, (∀ i, E.corrupt i = false) →
    (G.frame B).collisionProb P (simulator G P.inputs choice E) E.corrupt Z = 0

end Faest.Shamir
