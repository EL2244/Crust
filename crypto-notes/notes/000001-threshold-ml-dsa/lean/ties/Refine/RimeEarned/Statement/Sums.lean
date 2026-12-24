import Refine.RimeEarned.Statement.Bodies
import Refine.RimeEarned.Statement.Fixed
import Refine.RimeEarned.Statement.Pieces
import Refine.RimeEarned.Statement.Groups
/-! # Two facts on the specification's functions -/
noncomputable section
namespace Refine.RimeEarned
open Fips204 Rust RimeCapped
/-- Let the signers of a set answer one challenge on one view and attempt. If they mask their responses and agree on the keys of
pairs, the responses have the form that the coordinator asks for, and its sum is u plus the nonces plus c' times the shares,
centred modulo 2^20 or p'. For a fixed set the replies have that form too, and if each response fits, the sum is this value itself. -/
def Adds : Prop := ∀ φ (g : Group) set (a : ℕ → Signer) (y Z : ℕ → ℕ → ℤ) vw j c ctilde (u : ℕ → ℤ) (z : ℕ → Bytes), g.ρ ∈ rows →
  let S := g.ρ.members set; let total (p : ℕ) := u p + (S.map fun i => y i p + times c (Z i) p).sum
  (∀ i ∈ S, (a i).g = g ∧ (a i).responses φ set vw (Z i) [(j, ⟨y i, c, ctilde⟩)] = some (z i)) →
  (g.ρ.kind ≠ .fixed → (∀ i ∈ S, (a i).i = i ∧ ∀ l ∈ S, (a i).pair l = (a l).pair i) → (∀ i ∈ S, g.Framed (z i)) ∧
    ∃ s ∈ g.sum u (S.map z), ∀ p < 256 * g.ρ.l, s p = (total p).bmod (if g.ρ.kind = .groups then prime else 2 ^ 20)) ∧
  (g.ρ.kind = .fixed → (∀ i ∈ S, g.Framed (z i)) ∧ ((∀ i ∈ S, ((a i).clear (Z i) ⟨y i, c, ctilde⟩).isSome) →
    ∃ s ∈ g.sum u (S.map z), ∀ p < 256 * g.ρ.l, s p = total p))
/-- The groups that the records of the three kinds give meet the premises of Assembles. -/
def Stocks : Prop := ∀ φ,
  (∀ d b x, FixedSet.check φ d b = .ok x → x.2.1.g.Stock) ∧
  (∀ b d record vw signatures g, Pieces.describe φ b = .ok d → d.check φ record vw signatures = .ok g → g.Stock) ∧
  (∀ d kid record g, Groups.dealtGroup φ d kid record = .ok g → g.Stock) ∧
  ∀ d kid record cert g, Groups.runGroup φ d kid record cert = .ok g → g.Stock
end Refine.RimeEarned
