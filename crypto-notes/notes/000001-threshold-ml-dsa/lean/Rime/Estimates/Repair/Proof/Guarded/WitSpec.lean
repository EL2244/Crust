import Rime.Estimates.Proof.Guarded.WitSpec
import Rime.Estimates.Repair.Proof.Guarded.Signer
import Rime.Estimates.Repair.Proof.Statement.Wit
noncomputable section
namespace Rime.Estimates.Repair.Strict.Wit
open Rime.Estimates.Strict Rime.Estimates.Strict.Wit
variable [Caps]
open Classical Finset Function Shared.Games Common
variable {G : Setting}
abbrev Table (T : Signer G) := (x : Ask G T.P) → x.Reply T.A
export Rime.Estimates.Strict.Wit (free Parts)
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked
variable {ρ : Row} {W : World ρ.n}
export Rime.Estimates.Strict.Wit (Full)
def Answers (τ : Table (signer ρ W)) (g : Group (setting ρ W)) (a : Share (setting ρ W)) : List (Req ρ W) → Link ρ W × Dig → Prop
  | [], _ => True
  | x :: l, s => ∃ r ∈ (fixed τ (Strict.Masked.step g a free x s)).support, (∃ y ∈ r.1, Full x y) ∧ Answers τ g a l r.2.1
def Lives : Prop := ∃ ρ ∈ rows, Live.Hinted ρ ∧ ∃ W : World ρ.n, Live.Fair W ρ.t 0 ∧
  ∃ (τ : Table (signer ρ W)) (g : Group (setting ρ W)) (a : Share (setting ρ W)), (∀ X ∈ (fixed τ (noise (Point.estimate g.sid) id a.i)).support, ready a.i a.E X) ∧
    ∃ u salt S cms sealed ctx M sd want, Answers τ g a
      [.offer, .commit u salt, .reveal u S cms sealed ctx M, .sign u sd, .answer u want] (⟨none, none⟩, 0)
export Rime.Estimates.Strict.Wit (Test)
def Fails (τ : Table (signer ρ W)) (g : Group (setting ρ W)) (u : Dig) (v : Values ρ) (r : Seed) : Test → Prop
  | .draw => r = 0 | .last => τ (.h (.handle r)) = u | .zero => τ (.h (.handle r)) = (0 : Dig)
  | .twin => ¬ Injective (Strict.Masked.high g.toGroup v) | .sd => v.sd = 0 | .bare => ∃ j, v.pad j = 0
def Control (t : Test) (commit : Bool) : Prop := ∃ ρ ∈ rows, ∃ W : World ρ.n, Live.Fair W ρ.t 0 ∧
  ∃ (τ : Table (signer ρ W)) (g : Group (setting ρ W)) (a : Share (setting ρ W)) (u : _) (salt : _) (v : _), fixed τ (values g a u salt) = .pure v ∧
    (∀ r t', t' ≠ .draw → (Fails τ g u v r t' ↔ t' = t)) ∧
    let x : Req ρ W := if commit then .commit u salt else .offer
    ∀ o, Parts (t ≠ .draw) (fixed τ (step g a free x ⟨some u, o⟩)) (fixed τ (Strict.Masked.step g a free x (⟨some u, o⟩, u)))
      ((⟨if commit then none else some u, o⟩, u), (if t = .draw ∨ t = .last ∨ t = .zero then [.offer] else []) ++
        if commit then [.commit] else [])
def Controls : Prop := ∀ z ∈ [(Test.draw, false), (.last, false), (.zero, false), (.draw, true), (.last, true), (.zero, true),
  (.twin, true), (.sd, true), (.bare, true)], Control z.1 z.2
def Met : Prop := ∀ M : Caps, 1 ≤ M.devices → 1 ≤ M.keys → 1 ≤ M.messages → 1 ≤ M.perKey → 1 ≤ M.restores → ∀ z ∈ Live.sizes,
  ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W : World ρ.n, #W.C = z.2.2 ∧ @Bound.MetBy M _ (Strict.Masked.signer ρ W)
def Claims : Prop := Lives ∧ Controls ∧ Met
end Rime.Estimates.Repair.Strict.Wit
