import Rime.Proof.Bound.Statement.Wit
import Rime.Proof.End.Faces.SmallSpec
import Rime.Witness.ControlsStatement
import Rime.Witness.InnerControls.KeySpec
import Rime.Witness.InnerControls.SignSpec
open Rime.Bound Rime.Recorded
noncomputable section
namespace Rime.Witness.Stock
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Live
def Listed : Prop := (liveRows = allowed ∧ rows = gaussRows ++ stockAll) ∧ stockAll = stockRows ++ flagRows ∧ gaussRows.length = 10 ∧ stockAll.length = 20
def Each (P : ∀ ρ : Row, World ρ.n → Prop) : Prop := ∀ ρ ∈ liveRows, ∀ l < ρ.t, ∃ W, Fair W ρ.t l ∧ P ρ W
def Whole : Prop := Each fun ρ W => Sound W ∧ ∀ c, ∃ l, Live.Plays (game (Masked.signer ρ W) c) l ∧ Live.Keyed l ∧ SessionMasked l
def Dealt : Prop := Each fun ρ W => ∃ C', W.C ⊆ C'.1 ∧ ∀ c,
  ∃ l, Live.Plays (dealtGame (Masked.signer ρ W) c C') l ∧ ∃ S : SignerSet (Masked.setting ρ W), ∃ cms sealed ctx M m, ∀ j ∈ S.1, Honest j →
    ∃ k f u salt sd o n, (∃ r n, ⟨.request j k f (.commit u salt), (some r, n)⟩ ∈ l) ∧
      (∃ r n, ⟨.request j k f (.reveal u S cms sealed ctx M), (some r, n)⟩ ∈ l) ∧
      ⟨.request j k f (.sign u sd), (some o, n)⟩ ∈ l ∧ (o m).isSome
def Boxes : Prop := Each fun ρ W => ∃ C', W.C ⊆ C'.1 ∧ ∀ weak,
  ∃ l, Live.Plays (triesMasked ρ W C' weak) l ∧ ∃ m i c o k, ⟨.sign m i c, some o⟩ ∈ l ∧ (o k).2.2.isSome
def Wins : Prop := Each fun ρ W => ∃ C', W.C ⊆ C'.1 ∧
  (∀ c, (∃ A, 0 < (game (Masked.signer ρ W) c).chance A) ∧ ∃ B, 0 < (dealtGame (Masked.signer ρ W) c C').chance B) ∧
  ∀ weak, ∃ B, 0 < (triesMasked ρ W C' weak).chance B
def Recorded : Prop := Each fun ρ W => ∃ A, 0 < (Recorded.game (Masked.signer ρ W) Released).chance A
def Met : Prop := (∃ x : Choice, x.Ok) ∧ Each fun ρ W => MetBy (Masked.signer ρ W)
section
open Rime.Ctl Rime.Ctl.M
def Has (w : Switch) (lead : Lead) (B : Break) : Prop :=
  Each fun ρ W => Control (Masked.signer ρ W) (fun g a => stepWith g a w) lead B
def Switches : Prop := Has { Switch.all with offer := false } .equal (fun tb l _ => Twice tb l) ∧
  Has { Switch.all with listed := false } .empty Swapped ∧ Has { Switch.all with once := false } .empty (fun _ l log => Rebound l log) ∧
  Has { Switch.all with cap := false } .empty Over ∧ Has { Switch.all with seeds := false } .empty Swapped ∧
  Has { Switch.all with spent := false } .equal fun tb l _ => Twice tb l
end
def Keys : Prop := ∀ ρ ∈ liveRows, ρ.t = 2 → ρ.n = 3 →
  ∃ W, Fair W 2 1 ∧ (∀ r, Control.Holds (Masked.signer ρ W) r) ∧ Control.Shows (Masked.signer ρ W)
open Rime.Bound Top in
def Idle : Prop := ∀ ρ ∈ liveRows, ∀ l < ρ.t,
  ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (A : Foe (Masked.signer ρ W)),
    #W.C = l ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧
    (0 < Core.passRate (Masked.setting ρ W) ∧ (ρ.t < ρ.n ∨ ρ.dist = .uniform → Core.passRate (Masked.setting ρ W) = 1)) ∧
    (∀ c, HardMasked C' ld c A.shadow 0 0) ∧ ∀ e c, EndMasked e C' ld c A.shadow 0 0
section
open Rime.Model Rime.Witness.Controls
def Premised : Prop := ∀ ρ ∈ liveRows, ∀ C, ∃ W : World ρ.n, W.C = C ∧ Works W ∧ Controls.Passes W ∧ (∀ j, j ≤ W.h) ∧
  (∃ D : PieceSet (setting ρ W), W.h ∈ D.1) ∧ Nonempty (Output ρ W)
def Varied : Prop := ∀ ρ ∈ liveRows, ∀ C, ∃ W : World ρ.n, W.C = C ∧ Works W ∧ Controls.Passes W ∧ (∀ j, j ≤ W.h) ∧
  ∃ key key', ∀ lab lab', ρ.dist.draw (W.prf.use key (.piece lab)) ≠ ρ.dist.draw (W.prf.use key' (.piece lab'))
def Won : Prop := ∀ ρ ∈ liveRows, ρ.n = ρ.t + 1 → noTests.Ok ρ ∧ ∃ W : World ρ.n, W.C = univ.erase W.h ∧ #W.C = ρ.t ∧ Works W ∧
  Controls.Passes W ∧ (∀ j, j ≤ W.h) ∧ ∃ (D : PieceSet (setting ρ W)) (d : Output ρ W), W.h ∈ D.1 ∧
  (Sends Sum.isLeft (winner D d) 6 ∧ ∀ vk, Law.Calls Sum.isLeft (winner D d vk) (2 ^ 12)) ∧
  ∀ k : Counts, 1 ≤ k.qRun → 1 ≤ k.qG → 2 ^ 12 ≤ k.qH → ∀ e least weak, printed ⟨false, e⟩ _ k least weak (winner D d) = 1
end
def Claims : Prop := Listed ∧ Whole ∧ Dealt ∧ Boxes ∧ Wins ∧ Recorded ∧ Met ∧ Switches ∧ Keys ∧ Idle ∧ Premised ∧ Varied ∧ Won
end Rime.Witness.Stock
