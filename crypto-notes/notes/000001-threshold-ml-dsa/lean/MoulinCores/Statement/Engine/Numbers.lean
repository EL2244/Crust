import MoulinCores.Statement.Engine.Translator
import SeedEngine.Statement.Figures

/-! # Serac on the engine: the joined bound in numbers -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly SeedEngine SeedEngine.Setting Frame

/-- The caps on an adversary with `h''` calls of the engine's hash and `m` other moves: `2^128` calls of this hash, those of honest parties among them,
`2^120` moves, and `2^32` digests in a request. At the row 17 of 25, with batches of 128 and trees of 20 layers, a move counts as 5,462 calls of this
hash, so fewer than `2^116` moves fit, and in two stages a request has at most 4,379 digests that count (salts and the last digests of carried blocks). -/
def Capped {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (h'' m : ℕ) : Prop :=
  (⟨h'', m, m, m, 0⟩ : Setting.Counts).calls (F.setting C C') ≤ 2 ^ 128 ∧ m ≤ 2 ^ 120 ∧ X.profile.width ≤ 2 ^ 32

/-- **In numbers.** Take digests of 64 bytes, MACs of 32, nine sums in the link, a field `K` of `2^256` or `2^260` elements, `q^11` residues for `F`,
`2^256` or more for the two other check rings, and rings at `2^-252`. Let parties take at most `2^62` requests, and let the calls of `Hash` and of
`Wire/Game` number at most `2^128` together (a move counts as 4,610 at the row 17 of 25 in two stages, with batches and pools of up to 128). Then batches and
messages add at most `2^-122` to the bound of
`InNumbers`. **The floor stays:** `N.tests · 2^-166` is `2^-101` at `2^65` tests, and it reaches `2^-122` at `2^44` tests. -/
def NumbersOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (P : F.MailPlayer C C' (Bytes × Sig)) (l h h' h'' m : ℕ) (a : ℝ), Joined X (Common.q ^ 11) → (F.setting C C').Sized l → l = 256 ∨ l = 260 →
  2 ^ 256 ≤ residues F.short.check.Λ → 2 ^ 256 ≤ residues F.long.check.Λ → F.rings.Ok (bits 252) → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 →
  MailCalls P h h' h'' m → Names P (2 ^ 62) → let m' := F.perMove * m
  Capped X h'' m → h' + m' ≤ 2 ^ 128 →
  onMessages N X P ≤ bits 122 + bits 217 + N.tests * bits 166 + 2 ^ (0.185 + a / 1024) *
    max (endTerm C N (Wire.translate C C'.1 N (translate N X (through X P))) (h + 4 * m + 4 * m') (2 * m')) (bits a)

end MoulinCores.Run
