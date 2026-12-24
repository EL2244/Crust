import Gyre.Party.Bridge.Proof.OuterRecord
import Gyre.Party.Bridge.Proof.Top
import Gyre.Party.Bridge.Proof.Seeded
import Gyre.Party.Bridge.Proof.Start
import Gyre.Party.Bridge.Proof.Win
import Gyre.Party.Bridge.Proof.Join
import Gyre.Party.Bridge.Proof.OuterJoin
import Gyre.Party.Bridge.Proof.Count
import Gyre.Party.Proof.SeedAll
import Gyre.Keyed.TypedMain
/-! # The translator from its moves -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Engine

def Delivers : Prop := ∀ (p : Setup) κ H E Ends n b, p.Ok → CodedFor wd p → Sizes κ → MoveMirrors (p := p) κ H E Ends (.deliver n b)
theorem moves (hD : Delivers) (p : Setup) (κ H E Ends mv) (ok : p.Ok) (c : CodedFor wd p) (sz : Sizes κ) :
    MoveMirrors (p := p) κ H E Ends mv := by
  cases mv with
  | hash => exact moves_hash _
  | link => exact moves_link ok sz _ _
  | record => exact moves_record _
  | join => exact moves_join ok sz _ _
  | deliver => exact hD _ _ _ _ _ _ _ ok c sz
  | approve => exact moves_approve ok _ _ _
  | endorse => exact moves_endorse ok _ _ _
theorem translates_from (hD : Delivers) : TranslatesFor wd :=
  translates_of tables (couples_of (moves hD) starts seeded wins) counts
end Gyre.Party.Bridge
