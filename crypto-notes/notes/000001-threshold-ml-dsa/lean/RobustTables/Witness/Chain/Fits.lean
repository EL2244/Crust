import RobustTables.Statement.Chain.Translator
import RobustTables.Witness.Batches.Met

/-! # What the rows meet for batches and the run for `u` together

The number `κ` counts the slots that nonces use. A request makes no nonce, or it makes any number of nonces among `2f + κ` or more preparers. At `κ = 1` each set of preparers may make
nonces, all in one slot. At `κ = f + 1` all holders make them, on all slots. -/
noncomputable section
namespace RobustTables.Chain.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Run
open MoulinTables.Run.Witness (Sized)
open MoulinTables.Wire.Witness (AsInText)
open MoulinCores (bits Picked)
open RobustTools (Extra)
open RobustTables.Witness.Rows (panel)
open Batch
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The request makes no nonce, or it has enough preparers for `κ` slots. -/
def Allowed (κ : ℕ) (o : Request F) : Prop := o.nonces = 0 ∨ 2 * p.f + κ ≤ #o.crew
/-- What the rules and the tools for one pair of sets meet beside `Tied`. -/
structure Takes (κ : ℕ) (E : Extra (F.setting C C')) (X : Batch.Rules F C C') : Prop where
  sizes : Fintype.card E.Salt = 2 ^ 256 ∧ Fintype.card E.Seed = 2 ^ 256 ∧ E.least = 2 ^ 256
  /-- The requests that have a string are those that fit and are allowed. -/
  requests : ∀ o : Request F, (∃ s, X.request s = some o) ↔ o.Fits ∧ Allowed κ o
  /-- Each reply has a string, beside each list of notes. -/
  replies : ∀ m h, ∃ e, (∀ P r, X.read P r e = some m) ∧ E.notes e = h
  /-- All preparers of a request stand on each panel, whatever the salts. -/
  panels : ∀ o, (∀ x, (X.layout o).panel x = o.crew) ∧ (X.layout o).wide = o.crew ∧ (X.layout o).narrow = o.crew ∧
    ∀ ν, X.layout { o with salt := ν } = X.layout o
  /-- Places are packed exactly if all holders prepare, and packed values read back. -/
  packs : ∀ o : Request F, let P := o.program (X.layout o)
    (∀ x, P.Checked x → ((P.bundle x).isSome ↔ o.crew = univ)) ∧
    ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V, ∀ x b, P.bundle x = some b →
      ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x
/-- All that the rows meet, with nonces on `κ` slots. -/
structure ChainMet (p : Profile) (d : MoulinTables.Chains) (F : Frame p) (Y : Yard F) (R : Y.firm.Course) [Fintype F.R.Slot] [Fintype F.R.R₁] (κ : ℕ) : Prop where
  rank : p.rank = Moulin.ranked
  chains : ChainsFit d ∧ p.dev = devs 17 d
  picked : Picked (2 ^ 17 * √((Row.three.smooth₁ + 32 * 1183 ^ 2) / (p.T₁ - p.f : ℕ))) d.first ∧
    Picked (2 ^ 16 * √((Row.three.smooth₂ + 1200 ^ 2) / (p.T₂ - p.f : ℕ))) d.second
  counted : F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted
  sized : Sized F
  levels : F.top = 13 ∧ Fintype.card F.A = 5900 ∧ Fintype.card F.B = 5900 ∧ F.depth ≤ 72
  rings : AsInText F.R 256 (p.f + 1)
  ok : Y.firm.Ok (bits 256)
  field : Fintype.card Y.Λ = Common.q ^ 11
  /-- Panels follow from the preparers and the index. -/
  panels : ∀ rid S a, p.T ≤ #S → ∀ i k, p.wide (Y.name rid S a) i = panel S a p.T₁ ∧ p.narrow (Y.name rid S a) k = panel S a p.T₂
  sets : ∀ C : Finset p.Party, #C ≤ p.f → ∃ C' : Sets p.Party p.f, C ⊆ C'.1
  /-- Nonces use `κ` slots, and kits use all slots. -/
  slots : #((range F.most).image F.nonceSlot) = κ ∧ ∀ s, ∃ a < F.most, F.kitSlot a = s
  /-- The slots of nonces follow the index modulo `κ`. No such rule is stated for kits. -/
  cyclic : ∀ a a', F.nonceSlot a = F.nonceSlot a' ↔ a % κ = a' % κ
  /-- Points of the holders modulo `P` are residues. -/
  residues : ∀ j, F.R.ptsL.x j ∈ F.R.up.range
  attempts : ∀ b, (Y.firm.attempts b).length = 128
  course : R.Ok
  least : R.least = 2 ^ 256 ∧ SeedEngine.residues R.Λ = 2 ^ 256
  digests : Fintype.card R.Dg = 2 ^ 512
  caps : R.most = 128 ∧ R.deep = 4
  /-- Both ways into the check ring of the run lose nothing. -/
  faithful : Injective R.emb ∧ Injective R.twice
  /-- A run has `κ` slots if its preparers suffice for them, and as few groups as its slots allow. -/
  zone : ∀ b, #(R.zone b) = (if 2 * p.f + κ ≤ #(Y.crew b) then κ else 1) ∧ R.width b = (128 + #(R.zone b) - 1) / #(R.zone b)
  folds : ∀ b, R.blocks b = if #(Y.crew b) < 3 * p.f + 1 then some [8, 8, 8, 6] else none
  /-- One reading of requests serves all pairs of sets. -/
  tied : ∃ decode, ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 →
    ∃ (E : Extra (F.setting C C')) (X : Batch.Rules F C C'), X.decode = decode ∧ Takes κ E X ∧ Tied E R X (bits 256)

end RobustTables.Chain.Witness
