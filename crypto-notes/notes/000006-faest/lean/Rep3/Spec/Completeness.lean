import Rep3.Spec.Party
import Rep3.Spec.Worlds
/-!
# Three honest parties finish

`Secure` alone would hold for a protocol that never delivers. Here nobody is corrupt, all three join with one identifier, and messages
keep being delivered. The proofs are in `Rep3/Protocol/Complete.lean`. `ListingChecks.lean` evaluates the last bound for our listings.
-/
namespace Faest.Rep3.Three
open Prog hiding pure bind

/-- All three have joined, and then at least `n` periods follow, in each of which every channel delivers its next message. -/
def Fair (ident : Bits) (input : Party → Bits) (n : Nat) (h : List Action) : Prop :=
  ∃ (start : List Action) (periods : List (List Action)), h = start ++ periods.flatten ∧ (∀ i, joined start i = some (ident, input i)) ∧
    n ≤ periods.length ∧ ∀ g ∈ periods, ∀ i j, i ≠ j → .deliver i j ∈ g

/-- Whatever the streams are, all three output the result of the program on their inputs and some coins, or all three stop. -/
def Finishes : Prop := ∀ (P : Program) (choice : Bits → Choice) B ident, (choice ident).Valid P B →
  ∃ n, ∀ input h, Fair ident input n h → ∀ (expand : Party → Seed → Stream) (fresh : Party → Seed × Seed),
    let v := (netAfter none (fun i => (protocol P.inputs choice).start expand (fresh i) i) h).view none
    (∀ i, v.status i = .stopped) ∨ ∃ coins, ∀ i, v.status i = .output ((P.run (fun i => ofBits _ (input i)) coins).to i)

/-- `2^64` plus the length of the first toss, for each check. -/
def stopWeight (path : List Op) : Nat := (path.map fun | .toss p 0 => 2 ^ 64 + p.vars | _ => 0).sum

/-- If `σ₂` is uniform, they stop with probability at most about `2^-64` for each check of the branch that has the most. -/
def RarelyStops : Prop := ∀ (P : Program) (choice : Bits → Choice) B ident (w : Nat), (choice ident).Valid P B →
  (∀ branch, (choice ident).listing.Branch branch → stopWeight ((choice ident).settings.path P.inputs branch) ≤ w) →
  ∃ n, ∀ input h, Fair ident input n h → ∀ (E : Setting) i, E.corrupt = none →
    Prog.prob ((bits B).bind fun σ => .pure ((E.real (protocol P.inputs choice) σ.getLsbD h).status i matches .stopped)) ≤ (w : Rat) / 2 ^ 128

end Faest.Rep3.Three
