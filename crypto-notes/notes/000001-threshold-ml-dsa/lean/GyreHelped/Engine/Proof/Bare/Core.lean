import GyreHelped.Engine.Proof.Bare.Until
import GyreHelped.Engine.Proof.Bare.Top
import GyreHelped.Engine.Proof.Bare.Potential
/-! # The step after the keys

After the forger names the keys, the bare layer's run is the middle run read through `toBare` (the kernel), a message is signed
in one exactly when it is signed in the other, the middle run is at most the joint run plus the chance that the joint run ends
bad, and that chance is at most the points of `toLayer`'s own table and the calls of `G`, over `|F|`. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField KeyShare NonceRec W realHost viewOf KeysFit)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- The joint run ends bad with chance at most the own table's points and the calls of `G`, over `|F|`. -/
def BadLe : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (ν : Type) (L : LockField) (N T : ℕ) (a : Rho × Mat)
  (s : Pair) (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
  (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)) (tab : Table ν L N) (m : ℕ),
  p.Calls (Sum.elim (fun _ => false) Ask.isOracle) m →
  mean (lawWith (compHost H expandA L T a s C K key) p (⟨[], tab⟩, Layer.State.empty)) (fun r => ind (Bad r.2)) ≤
    ({k | tab k ≠ none}.encard + m) * (Fintype.card L.F : ℝ≥0∞)⁻¹

/-- **The step after the keys**, from the bound on the bad event. -/
theorem coreLe_of (hbad : BadLe) : CoreLe := by
  intro H expandA ν L N T a s C P K key p tab m acc hN hCP hPT hfit hm
  have hu := inv_start (ν := ν) L T tab
  have hs := kept_start (ν := ν) (L := L) C tab
  rw [← toBare_start (H := H) (L := L) (a := a) (s := s) (C := C) (P := P) (K := K) (key := key) tab,
    kernel_run H expandA L T a s K key hN hCP hPT hfit p hu hs, mean_map]
  have e : mean (lawWith (midHost H expandA L T a s C K key) p (⟨[], tab⟩, Layer.State.empty))
      (fun r => ind (acc r.1 ∧ ¬ (toBare H L a s C P K key r.2).Signed C r.1.1)) =
      mean (lawWith (midHost H expandA L T a s C K key) p (⟨[], tab⟩, Layer.State.empty))
        (fun r => ind (acc r.1 ∧ ¬ r.2.2.Signed C r.1.1)) := by
    refine mean_congr _ fun r hr => ?_
    obtain ⟨h1, h2⟩ := inv_run H expandA L T a s K key Late.byNumber p hu hs r hr
    rw [signed_toBare H L T a s K key h1 h2]
  refine (le_of_eq e).trans ?_
  exact (mid_until_bad H expandA L T a s C K key p hu hs fun _ => ind_le_one _).trans
    (add_le_add le_rfl (hbad H expandA ν L N T a s C K key p tab m hm))

/-- The joint run ends bad with chance at most the own table's points and the calls of `G`, over `|F|`. -/
theorem badLe : BadLe := fun H expandA _ L _ T a s C K key _ tab _ hp => comp_bad_le H expandA L T a s C K key hp tab

/-- **The bare layer reduces to the signing layer** (the Statement's `Reduces`). -/
theorem reduces : Reduces := reduces_of_core (coreLe_of badLe)
end GyreHelped.Engine.Bare
