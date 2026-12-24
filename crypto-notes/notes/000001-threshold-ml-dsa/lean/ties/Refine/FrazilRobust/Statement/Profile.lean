import Refine.Frazil.Statement.Commit
import Refine.Frazil.Statement.Coordinator
import Rust.FrazilRobust.Ext
/-! # Profiles

Section 1 of specs/frazil-robust.md. The numbers, digests and Pick are those of Refine.Frazil. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
-- Modulo P these names mean those of the larger prime of the engine.
export Refine.SeedEngine.Large (Fp Six IsP IsSix RedP RedSix resP elSix elsSix inSix pointP pBytes unpackP sixBytes sixCoeffs sixFrom belowP manyBelowP)

/-- T₁ and the level by f. -/
def rows : ℕ → Option (ℕ × ℕ)
  | 1 => some (2, 392718184876) | 2 => some (3, 392725564251) | 3 => some (5, 392743771059) | 4 => some (6, 392788874764)
  | 5 => some (7, 392901316350) | 6 => some (9, 393183131647) | 7 => some (10, 393892486559) | 8 => some (12, 395684158919)
  | _ => none
/-- The profiles of specs/frazil-robust.md. -/
structure Robust (p : Profile) : Prop where
  sizes : p.n.val = 3 * p.f.val + 1 ∧ p.t.val = 2 * p.f.val + 1 ∧ p.slots.val = p.f.val + 1 ∧ p.cheaters = p.f
  row : ∃ x ∈ rows p.f.val, nats p.panels.val = [x.1, p.t.val] ∧ p.level.val = x.2 ∧ p.digits.val = if p.f.val = 1 then 11 else 12
  kind : p.form = .Three ∧ p.row = .Three ∧ p.last.val = 0 ∧ p.late = false ∧ p.seeds = .All ∧ p.signers.val = 0
  firm : p.firm = true ∧ p.guards = .None ∧ p.levers.val = 0
def firmBytes (p : Profile) : Bytes := le 1 4 ++ le 1 p.t.val ++ le 1 p.n.val ++ le 1 p.f.val ++ le 1 1
/-- A group and a share on such a profile, and keys on all sets that serve them. -/
abbrev FirmGroup := GroupOn Robust
structure Holds (sh : Share) (k : Keys) : Prop where
  share : ShareOn Robust sh
  keys : Fit k ∧ Serves k.terms sh.group.profile ∧ k.me = sh.me ∧ k.«name» = sh.group.setup
/-- The count of members of a set, and the rank of j among them. -/
def card (U : ℕ) : ℕ := (rising U).length
def rankIn (U j : ℕ) : ℕ := (rising U).idxOf j
/-- The set of some holders. -/
def setOf (l : List ℕ) : ℕ := l.foldl (fun U j => U ||| 2 ^ j) 0
/-- A test that passes, or the refusal e. -/
def need (c : Prop) (e : Abort) : Except Abort Unit := if c then .ok () else .error e

variable [X : Ext]
/-- Words have 64 bits, the calls on AES compute the cipher aes, and the hashes are the standard ones. -/
abbrev Sound (aes : Cipher) : Prop := Real X.toFrazil aes

omit X in
/-- **Rows.** These are the robust rows of Refine.Frazil, so that its claims on calls for numbers, views, shares and key generation on Tabled, Served or Loose
rows hold on them. Its Levels and its claims on Listed rows, among them Mirrors, Passes and KeyHeld on an honest key generation, leave them out. The
chain of the noise has no claim there. -/
def Rows : Prop := (∀ p, Robust p ↔ Loose p ∧ p.firm = true) ∧ ∀ p, Robust p → Served p ∧ profileBytes p = firmBytes p ∧
  (lanes p, heldBits p, cells p, ringBits p 0, ringBits p 1) = (p.f.val + 1, 17, 128, 17, 16) ∧ (Words64 → ∀ a h : Usize, a.val < 2 →
    h.val = panelSize p a.val - p.f.val → frazil.commit.noise p a h ⦃ r => (r.draws.val, r.extra.val) = noiseChain p a.val ⦄)

omit X in
/-- **These are the level and the chains of the model.** -/
def Levels : Prop := ∀ p, Robust p → let r := MoulinTables.Row.three
  (p.level.val : ℝ) = 2 ^ 40 * MoulinTables.lead (known p) ∧
  (∀ D : MoulinTables.Fp, (firstCell p D.val : ℤ) = MoulinTables.index (known p) D % 128) ∧
  MoulinTables.ChainsFit ⟨noiseChain p 0, noiseChain p 1⟩ ∧
  MoulinCores.Picked (2 ^ 17 * √((r.smooth₁ + 32 * 1183 ^ 2) / (panelSize p 0 - p.f.val : ℕ))) (noiseChain p 0) ∧
  MoulinCores.Picked (2 ^ 16 * √((r.smooth₂ + 1200 ^ 2) / (panelSize p 1 - p.f.val : ℕ))) (noiseChain p 1)

end Refine.FrazilRobust
