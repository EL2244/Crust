import Refine.Yedoma.Statement.Codes
import Refine.SeedEngine.Statement.Long
import ExactSeeds.Statement.Schedule
/-! # The profile of a key

Section 1 of specs/yedoma.md: sizes, forms, slots and panels, and the residues modulo p. Section 10 adds the seals. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Terms keys.Keys Abort)
open _root_.seed_engine.program (Parties)
open Refine.SeedEngine (Matches Words64)
open Common (Bytes)

/-- Holders, corrupt holders borne, preparers, online parties, approvers and slots; whether batches name the online set if t is under m, whether runs
take the schedule among 3f + 1, and whether a round of approval comes first; and the seals: none, all, or lean ones. -/
structure Profile where (n f m t approvers slots : ℕ) (fixed flat approval : Bool) (seals : sealed.Seals)
deriving instance DecidableEq for sealed.Seals
/-- Bits 3 and 4 of the flags. -/
def sealFlags : sealed.Seals → ℕ | .None => 0 | .All => 1 | .Lean => 3
/-- n / b, rounded up. -/
def upTo (n b : ℕ) : ℕ := (n + b - 1) / b
/-- The first lane of piece i of count, a multiple of eight. -/
def cut (total i count : ℕ) : ℕ := if i = count then total else total * i / count / 8 * 8
/-- The guards of a batch: the online set that it names, or else all preparers. -/
def guardsOf (online preparers : U32) : U32 := if online = 0#u32 then preparers else online

namespace Profile
def of (p : profile.Profile) : Profile :=
  ⟨p.n.val, p.f.val, p.m.val, p.t.val, p.approvers.val, p.slots.val, p.fixed, p.flat, p.approval, p.seals⟩
variable (p : Profile)
/-- The profile takes the sealed form. -/
abbrev Sealed : Prop := p.seals ≠ .None
/-- The profiles that a party admits. -/
structure Valid : Prop where
  sizes : 1 ≤ p.f ∧ p.f ≤ 12 ∧ 2 * p.f < p.t ∧ p.t ≤ p.m ∧ p.m ≤ p.n ∧ p.n ≤ 31
  online : p.f < p.approvers ∧ p.approvers ≤ p.t ∧ (p.fixed ∨ p.t < p.m ∧ p.m + p.f < 2 * p.t)
  forms : (p.flat → 3 * p.f < p.t) ∧ (p.approval → p.fixed)
  packs : p.slots = 1 ∨ 1 ≤ p.slots ∧ p.slots ≤ p.f + 1 ∧ p.n = p.t ∧ p.flat ∧ (p.approval ∨ p.fixed ∧ p.Sealed)
  code : Code.of p.f p.m ≠ none
  sealing : (p.Sealed → ¬ p.approval) ∧ (p.seals = .Lean → 1 < p.slots)
/-- Its eight bytes. The last one is the version. -/
def bytes : Bytes := [p.n, p.f, p.m, p.t, p.approvers, p.slots,
  p.fixed.toNat + 2 * p.flat.toNat + 4 * p.approval.toNat + 8 * sealFlags p.seals, 1].map (.ofNat 256)
/-- The valid profile that has these bytes. -/
def decode (b : Bytes) : Except Abort Profile :=
  if b.length ≠ 8 then .error .Malformed else if h : ∃ p : Profile, p.Valid ∧ p.bytes = b then .ok h.choose else .error .Order
/-- A set-up has this count of holders, degree and slots. -/
def Fits (t : keys.Terms) : Prop := SeedEngine.Valid t ∧ t.n.val = p.n ∧ t.f.val = p.f ∧ t.slots.val = p.slots
/-- The keys are sealed just if the profile is. -/
def Kind (k : keys.Keys) : Prop := p.Sealed ↔ k.«seal».isSome
/-- The parties of a batch among the preparers U. The narrow panel is panel 0, or the guards if the profile is sealed. -/
def parties (U guards : U32) : Parties := ⟨U, 0#u32, U, if p.Sealed then guards else panel U 0 (p.f + 1), !p.flat⟩
/-- The guards that a batch or key generation names, with the kind of their seals. -/
def guarding (guards : U32) : Option (U32 × Bool) := if p.Sealed then some (guards, p.seals = .Lean) else none
/-- The code of batches, and the leaders of a line. -/
def codeOf : Code := (Code.of p.f p.m).getD (.leaders 0)
def leaders : ℕ := p.codeOf.leadersOf
/-- R, the greatest value of a gate. -/
def range : ℕ := (p.f + 1) * 1023
/-- The slot of the residues of slot j of the test, for the item with this index. -/
def shortSlot (index j : ℕ) : ℕ := (index + j) % p.slots
/-- The first place and the count of the places whose high bits lie in slot s. -/
def top (s : ℕ) : ℕ × ℕ :=
  let each := upTo 1536 p.slots
  (each * s, if each * (s + 1) ≤ 1536 then each else 1536 - each * s)
/-- The slot of the bits of item i among count new items of one kind. -/
def bitSlot (i count : ℕ) : ℕ := i / upTo count p.slots
/-- The degree of the field of the points of bits. -/
def degree : ℕ := SeedEngine.degree (p.n + p.slots - 1)

/-- The profile of the model of the protocol, which has neither the slots of the engine, nor a code, nor seals.
Kept parts are carried, the short schedule is that among 3f + 1, and with a fixed online set it marks gates
late. Place k of Low opens once the panel of its piece has sent. -/
def model : ExactSeeds.Profile where
  N := p.n
  f := p.f
  M := p.m
  T := p.t
  approvers := p.approvers
  σ := ExactSeeds.design
  fixed := p.fixed
  carry := true
  fast := p.flat
  approval := p.approval
  late := p.flat && p.fixed
  Opens O k P := ∀ i < p.t, cut 1536 i p.t ≤ k → k < cut 1536 (i + 1) p.t →
    ∀ j ∈ O, (panel (setOf (((List.finRange p.n).filter (· ∈ O)).map (·.val))) i (p.f + 1)).val.testBit j → j ∈ P
end Profile

/-- **The calls on profiles.** valid, encode, decode and fits return on all profiles, bytes and terms. -/
def OnProfiles : Prop := Words64 →
  (∀ b : Slice U8, profile.Profile.decode b ⦃ r => Matches (Profile.of · = ·) r (Profile.decode (bytes b.val)) ⦄) ∧
  (∀ f : Usize, f.val < 2 ^ 32 →
    profile.Profile.least f ⦃ r => .of r = (⟨2 * f + 1, f, 2 * f + 1, 2 * f + 1, f + 1, 1, true, false, false, .None⟩ : Profile) ⦄ ∧
    profile.Profile.packed f ⦃ r => .of r = (⟨3 * f + 1, f, 3 * f + 1, 3 * f + 1, f + 1, f + 1, true, true, true, .None⟩ : Profile) ⦄) ∧
  ∀ c : profile.Profile, let p := Profile.of c
    profile.Profile.valid c ⦃ r => (r = true ↔ p.Valid) ⦄ ∧ profile.Profile.encode c ⦃ r => bytes r.val = p.bytes ⦄ ∧
    (∀ t, profile.Profile.fits c t ⦃ r => (r = true ↔ p.Fits t) ⦄) ∧ (p.Valid →
      profile.Profile.code c ⦃ r => IsCode r p.codeOf ∧ p.codeOf.Known ⦄ ∧ profile.Profile.gate_range c ⦃ r => r.val = p.range ⦄ ∧
      (∀ s : Usize, s.val < p.slots → profile.Profile.top c s ⦃ a b => (a.val, b.val) = p.top s.val ⦄) ∧
      ∀ i j : Usize, (i.val + j.val < 2 ^ 64 → profile.Profile.short_slot c i j ⦃ r => r.val = p.shortSlot i.val j.val ⦄) ∧
        (0 < j.val → profile.Profile.bit_slot c i j ⦃ r => r.val = p.bitSlot i.val j.val ⦄))

/-- **The calls on seals.** sealed tells the form of a profile, and under gives the same profile with other seals and no round of approval. -/
def OnSeals : Prop := ∀ c : profile.Profile, let p := Profile.of c
  sealed.Profile.sealed c ⦃ r => (r = true ↔ p.Sealed) ⦄ ∧
  ∀ s, sealed.Profile.under c s ⦃ r => .of r = { p with approval := false, seals := s } ⦄

/-- **A valid profile is one of the model of the protocol**, with its bound on gates, and has one byte form. -/
def ProfileOfModel : Prop := ∀ p : Profile, p.Valid → p.model.Valid ∧ p.model.setting.B = p.range ∧ Profile.decode p.bytes = .ok p

/-- **Members, turns and panels**, and the rules, which all hold in the library as it ships. -/
def OnSets : Prop := Words64 → (∀ l r, rule.Limits.holds l r ⦃ b => b = true ⦄) ∧ rule.Limits.ALL.hints.val = 55 ∧ ∀ U : U32,
  seed_engine.program.members U ⦃ r => nats r.val = listed U ⦄ ∧ core.num.U32.count_ones U ⦃ r => r.val = card U ⦄ ∧
  ∀ turn size : Usize, (size.val = 0 ∨ 0 < card U) → turn.val + size.val < 2 ^ 64 →
    profile.in_turn U turn size ⦃ r => nats r.val = inTurn U turn.val size.val ⦄ ∧
    profile.panel U turn size ⦃ r => r = panel U turn.val size.val ⦄

open seed_engine in
/-- **Residues modulo p.** BelowP returns if the stream holds enough strings under p. -/
def OnShort : Prop := (∀ x : U32, fp.reduce x ⦃ r => r.val = x.val % 1021 ⦄) ∧
  (∀ a b : U32, a.val < 1021 → b.val < 1021 → fp.add a b ⦃ r => r.val = (a.val + b.val) % 1021 ⦄ ∧
    fp.sub a b ⦃ r => r.val = (a.val + 1021 - b.val) % 1021 ⦄ ∧ fp.mul a b ⦃ r => r.val = a.val * b.val % 1021 ⦄) ∧
  ∀ st t i (out : Slice U32) l j, Mldsa.Gives st t i → SeedEngine.manyBelowP t out.val.length i = some (l, j) →
    fp.residues st out ⦃ st' r => nats r.val = l ∧ Mldsa.Gives st' t j ⦄

end Refine.Yedoma
