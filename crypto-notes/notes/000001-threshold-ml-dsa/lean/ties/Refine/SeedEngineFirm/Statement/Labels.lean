import Refine.SeedEngineFirm.Statement.Account
import Refine.SeedEngineFirm.Statement.Spot
import Refine.SeedEngineFirm.Statement.Tally
import Refine.SeedEngineFirm.Statement.Words
import Refine.SeedEngine.Statement.Labels
/-! # Labels of H' in firm batches

These claims read no code. Fourteen uses of H' have labels of their own, and a commit names its holder. -/
noncomputable section
namespace Refine.SeedEngineFirm.Labels
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch
open Common (Bytes)

inductive Use | name | tally | commit | root | lock | coins | spot | rows | statement | account | accountCoins | summary | wordName | padName

def Use.label : Use → String
  | .name => "seed-engine/firm-name" | .tally => "seed-engine/firm-tally" | .commit => "seed-engine/firm-commit"
  | .root => "seed-engine/firm-root" | .lock => "seed-engine/firm-lock" | .coins => "seed-engine/firm-coins"
  | .spot => "seed-engine/firm-spot" | .rows => "seed-engine/firm-rows" | .statement => "seed-engine/firm-statement"
  | .account => "seed-engine/firm-account" | .accountCoins => "seed-engine/firm-account-coins" | .summary => "seed-engine/firm-summary"
  | .wordName => "seed-engine/firm-word-name" | .padName => "seed-engine/firm-pad-name"

/-- What a commit hashes. -/
def committed (nm g : Bytes) (j : ℕ) (entry : Bytes) : Bytes := nm ++ g ++ le 1 j ++ entry

/-- **The labels differ,** also from those of plain batches, and the input of a commit has one reading. -/
def Apart : Prop := (∀ u u' : Use, text u.label = text u'.label → u = u') ∧ (∀ (u : Use) (c : SeedEngine.Labels.Ask), text u.label ≠ text c.label) ∧
  ∀ nm g j e nm' g' j' e', nm.length = 64 → nm'.length = 64 → g.length = 64 → g'.length = 64 → j < 256 → j' < 256 →
    committed nm g j e = committed nm' g' j' e' → nm = nm' ∧ g = g' ∧ j = j' ∧ e = e'

/-- **The specification hashes under these labels.** -/
def Made : Prop :=
  (∀ b, birthName b = digest Use.name.label (bytes b.kid.val ++ bytes b.setup.val ++ birthBytes b)) ∧
  (∀ g a c, tallyName g a c = digest Use.tally.label (g ++ le 2 a ++ le 2 c)) ∧
  (∀ nm g j e, commitOf nm g j e = digest Use.commit.label (committed nm g j e)) ∧
  (∀ nm g l, rootOf nm g l = digest Use.root.label (nm ++ g ++ l.flatten)) ∧
  (∀ id j s, lockOf id j s = digest Use.lock.label (id ++ le 1 j ++ s)) ∧
  (∀ g c r, coinsOf g c r = oracle Use.coins.label (g ++ le 2 c ++ le 1 (classOf r))) ∧
  (∀ u s, spotDigest u s = digest Use.spot.label (u ++ spotBytes s)) ∧ (∀ p, rowsName p = digest Use.rows.label p.named) ∧
  (∀ kid c p, statementOf kid c p = digest Use.statement.label (kid ++ le 1 p.j ++ rowsName p ++ le 4 c.length ++ c ++ constantBytes p.book)) ∧
  (∀ h y, nextDigest h y = digest Use.account.label (h ++ y)) ∧ (∀ h, coinsAfter h = oracle Use.accountCoins.label h) ∧
  (∀ kid c t, summaryOf kid c t = digest Use.summary.label (kid ++ le 4 c.length ++ c ++ t)) ∧
  (∀ nm r g, wordLabel nm r g = digest Use.wordName.label (nm ++ le 2 r ++ g)) ∧
  ∀ u r g c B, padInput u r g c B = digest Use.padName.label (u ++ le 2 r ++ g) ++ le 4 B ++ le 1 (classNo c)

end Refine.SeedEngineFirm.Labels
