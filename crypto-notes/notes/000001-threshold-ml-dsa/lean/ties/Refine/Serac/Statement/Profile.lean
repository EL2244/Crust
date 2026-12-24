import Refine.NunatakCores.Statement.Profile
import Rust.Serac.Funs.Profile
/-! # Profiles, roles and blocks

Section 2 of specs/serac.md, the order of a batch in section 5 and the flag of section 10. Chains, ranges and the places of a slot are those of
Refine.NunatakCores on the field cores. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open serac.profile (Profile Kind)
open Refine.NunatakCores (block chain lines Serves)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)

/-- The table of rows, by T, N and f: κ, b', r, r₂ and k, then the lines and the dealers. -/
def table : ℕ → ℕ → ℕ → Option (List ℕ × ℕ × ℕ)
  | 2, 3, 1 | 3, 3, 1 => some ([1, 18, 10, 9, 480], 1, 1)
  | 3, 5, 2 => some ([1, 18, 10, 9, 480], 1, 2)
  | 5, 5, 2 => some ([1, 18, 10, 10, 480], 1, 2)
  | 5, 9, 4 => some ([1, 18, 10, 10, 384], 3, 9)
  | 3, 4, 1 => some ([2, 18, 10, 9, 480], 1, 1)
  | 5, 7, 2 => some ([3, 18, 10, 10, 480], 1, 2)
  | 7, 10, 3 => some ([4, 18, 10, 10, 480], 2, 6)
  | 9, 13, 4 => some ([5, 18, 10, 10, 480], 3, 9)
  | 17, 25, 8 => some ([9, 19, 11, 10, 480], 5, 20)
  | _, _, _ => none
/-- T, N, f, the stages n_B, the slots κ and r₂. -/
abbrev T (p : Profile) : ℕ := p.t.val
abbrev N (p : Profile) : ℕ := p.cores.n.val
abbrev f (p : Profile) : ℕ := p.cores.f.val
abbrev stages (p : Profile) : ℕ := p.cores.stages.val
abbrev slots (p : Profile) : ℕ := p.cores.slots.val
abbrev kept (p : Profile) : ℕ := p.cores.middle.val + 4
/-- The profiles that a party accepts, each in the plain and in the sealed form. The field cores bears no flag. -/
structure Row (p : Profile) : Prop where
  row : (table (T p) (N p) (f p)).map (·.1) = some [slots p, p.cores.block_digits.val, p.cores.cell_bits.val, kept p, p.scale.val]
  stages : 1 ≤ stages p ∧ stages p ≤ 3
  kind : p.kind = if T p = f p + 1 then .First else .Second
  coarse : p.cores.form = .Coarse ∧ p.cores.nonce_digits.val = 0 ∧ nats p.cores.masks.val = [0, 0, 0, 0] ∧ p.cores.approvers.val = 0
  plain : p.cores.sealed = false
/-- The five bytes of a profile. The last one is the version, plus 128 in the sealed form. -/
def profileBytes (p : Profile) : Bytes := le 1 (T p) ++ le 1 (N p) ++ le 1 (f p) ++ le 1 (stages p) ++ le 1 (1 + if p.sealed then 128 else 0)

/-- S holds T holders, and j is one of them. -/
def Chosen (p : Profile) (S : ℕ) : Prop := (members S).card = T p ∧ S < 2 ^ N p
def Signs (p : Profile) (j S : ℕ) : Prop := Chosen p S ∧ S.testBit j
/-- All holders, and the helpers. -/
def everyone (p : Profile) : ℕ := 2 ^ N p - 1
def helpers (p : Profile) (S : ℕ) : List ℕ := (List.range (N p)).filter (!S.testBit ·)
/-- The order of a batch lists the helpers, and then the signers from number τ on in a cycle. -/
def order (p : Profile) (S τ : ℕ) : List ℕ := helpers p S ++ (listed S).rotate τ
/-- The dealers of a chain, and the signers among them. With one line the last summand has no dealer. -/
def dealers (p : Profile) : ℕ := (chain p.cores).D - if lines p.cores = 1 then 1 else 0
def dealing (p : Profile) : ℕ := dealers p - (N p - T p)

/-- A block of a stage: its first place in the stage, its places, and its openers. -/
abbrev Part := ℕ × ℕ × ℕ
def part (x : Usize × Usize × U32) : Part := (x.1.val, x.2.1.val, x.2.2.val)
/-- The signers number b to b + ⌊T / 2⌋ modulo T. -/
def openers (S t b : ℕ) : ℕ := ∑ j ∈ (Finset.range (t / 2 + 1)).image fun i => (listed S)[(b + i) % t]!, 2 ^ j
/-- The blocks of a stage. -/
def blocks (p : Profile) (S : ℕ) : List Part :=
  let n := block p.cores
  if p.kind = .First then [(0, n, S)]
  else (List.range (T p)).map fun b => (b * n / T p, (b + 1) * n / T p - b * n / T p, openers S (T p) b)
/-- The places of a stage that j opens. -/
def opened (parts : List Part) (j : ℕ) : ℕ := ((parts.filter (·.2.2.testBit j)).map (·.2.1)).sum

/-- **Rows.** valid and row return on all arguments, and row gives the plain form. The five bytes fix a row, and its chain has the lines and
dealers of the table. sealed sets the sealed form alone. -/
def Rows : Prop := Words64 →
  (∀ p, Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄) ∧
  (∀ t n g s, Profile.row t n g s ⦃ r => ∀ p, r = some p ↔ Row p ∧ p.t = t ∧ p.cores.n = n ∧ p.cores.f = g ∧ p.cores.stages = s ∧
    p.sealed = false ⦄) ∧
  (∀ p, sealed.Profile.sealed p = .ok { p with sealed := true }) ∧
  (∀ p p', Row p → Row p' → profileBytes p = profileBytes p' → p = p') ∧
  ∀ p, Row p → Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ ∧ (∀ t, Profile.fits p t ⦃ r => (r = true ↔ Serves t p.cores) ⦄) ∧
    Profile.dealing p ⦃ r => r.val = dealing p ⦄ ∧ (table (T p) (N p) (f p)).map (·.2) = some (lines p.cores, dealers p)

/-- **Roles and blocks.** roles returns on all sets and turns. -/
def Crews : Prop := Words64 → ∀ p, Row p → ∀ S : U32,
  (∀ (P : U32) (τ : Usize), Profile.roles p S P τ ⦃ r => match r with
    | some x => Chosen p S.val ∧ P.val = everyone p ∧ τ.val < T p ∧ x.signers = S ∧ x.preparers = P ∧ nats x.order.val = order p S.val τ.val
    | none => ¬ (Chosen p S.val ∧ P.val = everyone p ∧ τ.val < T p) ⦄) ∧
  (Chosen p S.val → Profile.parts p S ⦃ r => r.val.map part = blocks p S.val ⦄)

/-- **The blocks meet the bounds that MoulinCores.Profile.Ok sets on scale, sizes, openers and places.** They also tile a stage,
and any two signers open one together. -/
def InBounds : Prop := ∀ p S, Row p → Chosen p S →
  (p.scale.val = 320 ∨ p.scale.val = 384 ∨ p.scale.val = 480) ∧ f p + 1 ≤ T p ∧ T p ≤ 256 ∧
  (∀ x ∈ blocks p S, members x.2.2 ⊆ members S ∧ x.2.2 < 2 ^ N p ∧ f p + 1 ≤ (members x.2.2).card) ∧
  (∀ j ∈ members S, 768 ≤ stages p * opened (blocks p S) j) ∧
  ((blocks p S).flatMap fun x => List.range' x.1 x.2.1) = List.range (block p.cores) ∧
  ∀ j ∈ members S, ∀ l ∈ members S, ∃ x ∈ blocks p S, x.2.2.testBit j ∧ x.2.2.testBit l

end Refine.Serac
