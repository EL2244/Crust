import Nunatak.Whole.Bytes.Statement
import Nunatak.Engine.Keygen.Proof.Wire.Top
/-! # The honest parties and the solvers read one part of each record -/
noncomputable section
namespace Nunatak.Whole.Bytes
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Wire (Code LinkSource linkAt linkHost)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {X : Type} {RX : X → Type} {L L' : ℕ} {F F' : PairKey → Name → Both L L' × KRec G}
  (h : SameReads F F') (D : Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag) (c : Party)
  (expandA : Rho → Mat)
include h

theorem answer_same (m : Mode G κ (Both L L') X RX) (r i) : answer F c m r i = answer F' c m r i := by
  funext x T
  obtain ⟨km, pm, vm⟩ := m
  cases x with
  | derive p ss s => cases pm <;> simp only [answer, pairRec, map_pure, (h _ _).2.2]
  | seed p k s => cases vm <;> simp only [answer, valsRec, map_pure, (h _ _).2.2]
  | _ => rfl
theorem linkAt_same (m : Mode G κ (Both L L') X RX) : linkAt F c m = linkAt F' c m := by
  funext st p x T
  obtain ⟨km, pm, vm⟩ := m
  cases vm <;> simp only [linkAt, valsRec, map_pure, (h _ _).2.1]
theorem linkHost_same (m : Mode G κ (Both L L') X RX) : linkHost Mac F c m = linkHost Mac F' c m := by
  funext src r i rd j w x T
  cases x <;> simp only [linkHost, linkAt_same h, answer_same h]
theorem runStep_same (m : Mode G κ (Both L L') X RX) : runStep F c expandA m = runStep F' c expandA m := by
  funext r i ext ib
  simp only [runStep, answer_same h]
theorem host_same (mode : ℕ → Mode G κ (Both L L') X RX) (src) :
    Keygen.Wire.host D nm Mac F c expandA mode src = Keygen.Wire.host D nm Mac F' c expandA mode src := by
  funext x s
  rcases x with x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · rfl
  · rfl
  · simp only [Keygen.Wire.host, Keygen.Wire.deliver, Keygen.Wire.receive, Keygen.Wire.send, runStep_same h, linkHost_same h]
  · rfl
  · simp only [Keygen.Wire.host, Keygen.host]
    rcases s[k]? with _ | r
    · rfl
    · dsimp only
      split_ifs
      · rfl
      · generalize mode k = m
        obtain ⟨km, pm, vm⟩ := m
        cases vm
        · simp only [valsRec, pure_bind, map_pure, Option.map_some, (h _ _).1]
        · rfl
        · rfl
      · simp only [map_pure, Option.map_some, (h _ _).1]
  · rfl
theorem pair_same (A : Keygen.Wire.Adversary G κ (Raw L)) :
    Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Keygen.Wire.toPrfPair D nm Mac F c expandA A) =
    Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F' (Keygen.Wire.toPrfPair D nm Mac F' c expandA A) := by
  rw [Keygen.Wire.pair_eq, Keygen.Wire.pair_eq]
  unfold Keygen.Wire.odds Keygen.Wire.play
  simp only [host_same h]
theorem shared_same (A : Keygen.Wire.Adversary G κ (Raw L)) :
    Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Keygen.Wire.toPrfShared D nm Mac F c expandA A) =
    Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F' (Keygen.Wire.toPrfShared D nm Mac F' c expandA A) := by
  rw [Keygen.Wire.shared_eq, Keygen.Wire.shared_eq]
  unfold Keygen.Wire.odds Keygen.Wire.play
  simp only [host_same h]
theorem runs_same : realRuns (κ := κ) c D nm Mac F expandA = realRuns c D nm Mac F' expandA := by
  funext x s
  rcases x with y | k
  · simp only [realRuns, host_same h]
  · rfl
theorem loss_same (A : Keygen.Wire.Adversary G κ (Raw L)) (d q : ℕ) :
    keygenLoss c D nm Mac F expandA A d q = keygenLoss c D nm Mac F' expandA A d q := by
  unfold keygenLoss
  rw [pair_same h, shared_same h]
  unfold Keygen.Wire.toCca Keygen.Wire.toPrfMac Keygen.Wire.macPlay Keygen.Wire.play
  simp only [host_same h]
omit h in
theorem skips : Skips := fun expandA _ _ _ _ D nm Mac _ _ c h => ⟨runs_same h D nm Mac c expandA, loss_same h D nm Mac c expandA⟩
end Nunatak.Whole.Bytes
