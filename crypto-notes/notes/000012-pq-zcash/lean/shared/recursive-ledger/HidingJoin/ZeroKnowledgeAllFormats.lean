import HidingJoin.HidingAllFormats
import TowerZeroKnowledge.SeededSealZeroKnowledge
/-! zkK for every format of an image that passes okX. -/
open Classical
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SliceQuantum ReferenceVerifier
attribute [local irreducible] instFintypeQ okX lX vX in
theorem hideK {τ ρ E X D R IM Dat : Type} [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype IM] [Fintype Dat] {I : Im} {f c pin} {aL : ℕ → AdL τ ρ} (o : I.okX f c aL pin = true) {i} (l : i < I.nf)
    {sp mp} (h0) {dat : _root_.Fin (5 + 1) → (_root_.Fin 128 → Q) × Q → Dat} {dec : (IM → D × R) → _} (S) (ud : Unif dec) {p : ℝ} (p0 : 0 ≤ p)
    (hs : ∀ r y, (∀ j, (pr fun a : D × R => (a.1, (sp : _ → _ → _ → Dat) r j a) = y) ≤ p) ∧ (pr fun a : D × R => (a.1, (mp : _ → _ → Dat) r a) = y) ≤ p) (d0 : ∀ j y, (pr fun a : _root_.Fin 128 → fix Q 32 => ∃ z, dat j ((a ·), z) = y) ≤ p) {A q n} (bd : CosetLeafHiding.Bd A q n) :
    ((I.vX i).sl (E := E) (X := X) (c := 1) I.la (I.lX i (I.vX i)).1 sp mp h0 dat dec S).adv A ≤ n * (2 * q + n * (2 + (Fintype.card IM + ((I.lX i (I.vX i)).1.N + 1) * 6))) * p := by
  obtain ⟨⟨y, z, u⟩, -⟩ := geoX o i l
  refine (Vs.zkK h0 S z (y.sx _) u ud p0 hs d0 bd).trans_eq (by norm_num)
#print axioms hideK
end TowerProofs.ByteImages.FTwoLanes.Im
