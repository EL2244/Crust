import MoulinTables.Statement.Honest

/-! # Frazil for outside signers: the profile and the ideal steps

The protocol and its proof stand in proofs/outside-tables.md. `M` *helpers*, at most `h` of them corrupt, hold the key and prepare. Any `T` of `N` outside *holders* sign. Tables, nonces,
kits, the number `T(c)`, the verdict and Pick are those of Frazil in three rounds (`MoulinTables`), among the helpers.

The *vault* holds all secrets of the ideal steps of section 4, and the oracle `H₊`. It tests no rule. As for Frazil, the model gives the adversary more than
proofs/outside-tables.md does: one call of Commit draws the noise of all honest makers and shows `Ω` whole, the adversary names its pieces of `r` and `r̂`, and
it may move the centre
of an honest noise. Digests are ideal, so an input of `H₊` holds the list itself in place of `d₁`. The list holds the message where `d₁` holds `μ`. So two messages with one `μ` split the view here
and do not in that file, which stops at such a collision (hop 1 of proofs/serac.md). This term, under `(h + 2m)² 2^-513` for `h` calls of the hash and `m` moves, is not in the bound. -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item Position Plus Split Row Short Dial Fp index statistic)
open Moulin (Digits)

/-- What is fixed outside the protocol. There are `n₀ = seeds + 1` seeds among the helpers, and the adversary knows all but one. -/
structure Profile where
  (M h N T T₁ T₂ seeds : ℕ)
  /-- The largest number of items of one kind in a batch. -/
  most : ℕ
  /-- The makers `R₁` and `R₂` of an attempt. -/
  (wide narrow : Name → Finset (Fin M))
  /-- The keepers of an attempt or a coin, by their places. -/
  keeper : Item → Fin (h + 1) → Fin M
  /-- The deviations of a maker's noise. -/
  dev : ℝ × ℝ
  /-- The 16 offsets that are hashed, in order. -/
  rank : Mat → Digits → Fin 16 → Fin 8192
namespace Profile
variable (p : Profile)
abbrev Helper := Fin p.M
abbrev Holder := Fin p.N
abbrev Place := Fin (p.h + 1)
/-- The helpers as the preparers of Frazil, with the makers of an attempt as the panels at all places. No signing step of Frazil runs. -/
@[reducible] def helpers : MoulinTables.Profile :=
  { N := p.M, f := p.h, T := p.M, T₁ := p.T₁, T₂ := p.T₂, seeds := p.seeds, preparers := univ
    wide a _ := p.wide a, narrow a _ := p.narrow a, dev := p.dev, rank := p.rank }
/-- The bounds on a profile that the proof reads. The first one holds those of Frazil on sizes, widths and the ranking, and asks `h < M ≤ 256`. The file proofs/outside-tables.md realizes the
ideal steps only for `2h + 1 ≤ M ≤ 25` and `n₀ = C(M, h)`. -/
structure Ok : Prop where
  base : p.helpers.Ok
  nested : ∀ a, p.wide a ⊆ p.narrow a
  /-- The keepers are distinct, and those of an attempt lie in `R₁`. -/
  keepers : (∀ y, Injective (p.keeper y)) ∧ ∀ a t, p.keeper (.attempt a) t ∈ p.wide a
end Profile

/-- Strings of 32 and of 64 bytes, with XOR as their sum. -/
abbrev Word := Fin 256 → ZMod 2
abbrev Long := Fin 512 → ZMod 2
/-- The name of the item at index `i` of the batch `b`. -/
abbrev nameOf (b i : ℕ) : Name := Nat.pair b i
variable (p : Profile)
/-- The seeds of a coin, one for each keeper. -/
abbrev Seeds := p.Place → Word
/-- A list, as `d₁` fixes it: `S`, the message, the coin with its commitments, and the positions, each with its `w*`. -/
structure Listing where (signers : Finset p.Holder) (msg : Bytes) (coin : Name) (sealed : p.Place → Long) (positions : List Position)

/-- The calls of the ideal steps. `C` is the set of corrupt helpers. -/
inductive Ask
  | key
  /-- A new nonce. It shows `e_u`. -/
  | nonce (a : Name) (known : Fin p.seeds → Fin 256 → Short)
  /-- A new kit. It shows the known `υ_U` and `e_o`. -/
  | kit (κ : Name) (known : Fin p.seeds → Fp)
  /-- Commit by all honest makers. It shows `Ω`. -/
  | commit (a : Name) (C : Finset p.Helper) (split : Split p.helpers)
  /-- The oracle `H₊`. -/
  | plus (e : Seeds p) (l : Listing p) (i : ℕ)
  /-- A list is complete. The adversary has named the seeds of corrupt keepers, or `⊥`. -/
  | complete (l : Listing p) (C : Finset p.Helper) (named : Option (Seeds p))
  | mask (a κ : Name) (c : Chal)
  /-- The verdict at the number `D`, and `Z` if it is a pass. -/
  | verdict (a κ : Name) (c : Chal) (Cs : Fp)
variable {p}
abbrev Ask.Reply : Ask p → Type
  | key => Option Public | nonce .. => Fin 256 → Short | kit .. => (Fin p.seeds → Fp) × Dial | commit .. => Vec 6 Fq
  | plus .. => Plus | complete .. => Seeds p | mask .. => Fp | verdict .. => Option (Vec 5 Fq)

variable (p) in
/-- Nonces and kits lie in the vault of Frazil, whose masks `μ` and coins are not read. `noise` holds `∑ y_a` over the honest makers. -/
structure Vault where
  items : MoulinTables.Vault p.helpers := {}
  noise : Name → Vec 5 Fq := 0
  shifts : Seeds p × Listing p × ℕ → Option Plus := fun _ => none
/-- The named seeds at the places of corrupt keepers, and `u` at the others. -/
def Listing.mix (l : Listing p) (C : Finset p.Helper) (named : Option (Seeds p)) (u : Seeds p) : Seeds p :=
  fun t => if p.keeper (.coin l.coin) t ∈ C then named.getD 0 t else u t
/-- The true answers. -/
def Vault.answer (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .key, V => pure (if MoulinTables.KeyTest key.2 then some key.pub else none, V)
  | .nonce a known, V => (fun r => (r.1, { V with items := r.2 })) <$> MoulinTables.Vault.answer key (.nonce a known) V.items
  | .kit κ known, V => (fun r => (r.1, { V with items := r.2 })) <$> MoulinTables.Vault.answer key (.kit κ known) V.items
  | .commit a C split, V => do
    let y ← each p.M fun j => if j ∈ C then pure 0 else split.noise a (V.items.nonces a).x j
    pure (image key.1.2 (∑ j, y j), { V with noise := update V.noise a (modq (∑ j, y j).1) })
  | .plus e l i, V => (fun r => (r.1, { V with shifts := r.2 })) <$> MoulinTables.lookUp V.shifts (e, l, i)
  | .complete l C named, V => (fun u => (l.mix C named u, V)) <$> unif (Seeds p)
  | .mask a κ c, V => pure (statistic key.2 (V.items.nonces a) c + (V.items.kits κ).mask, V)
  | .verdict a κ c Cs, V =>
    pure (if (V.items.kits κ).Passes .three (index p.seeds Cs) then some (V.noise a + modq (scale c key.2.1)) else none, V)

end OutsideTables
