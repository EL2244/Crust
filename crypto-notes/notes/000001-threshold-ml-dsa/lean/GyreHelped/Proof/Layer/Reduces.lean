import GyreHelped.Proof.Layer.TopOuter
import GyreHelped.Proof.Layer.KHand
import GyreHelped.Proof.Layer.KRound1
import GyreHelped.Proof.Layer.KRound2
import GyreHelped.Proof.Layer.KRound3
import GyreHelped.Proof.Layer.KOracle
/-! # The signing layer reduces to the online game with false replies

For each seed, key and first stage of the forger, the honest holders' run wins at most as often as the reduction above the
online game, plus `Q/|F|` (`inner_le`); a forger that names `T` or more corrupt holders loses. The shared step of the
honest holders and the middle host is proved ask by ask in the files `KHand`, `KRound1`, `KRound2`, `KRound3` and
`KOracle`. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- **The reduction, from the shared step.** -/
theorem reduces_of_steps (H : Bytes → Out) (expandA : Rho → Mat)
    (hsteps : ∀ (L : LockField) (N T : ℕ) (a : Rho × Mat) (s : Pair) (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F)
      (key : Fin N → KeyShare L N), N < q → #C < T → KeysFit L T a s K key →
      ∀ x u, MidInv H L T a s C key u → StepOK H expandA L T a s C K key x u) :
    Reduces H expandA := by
  intro L N T n Q B hB hN
  have core : law (game H expandA T B) True ≤
      law (Online.game H expandA (toOnline H expandA T B)) True + Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
    rw [law_game_true, law_online_true]
    calc _ ≤ mean (law (W H expandA).matrix) (fun a => mean Stock.key fun s =>
          mean (law (B.first (a, image a.2 s))) fun f => (if T ≤ f.1.1.card then
            ind (accP H expandA (PK.of a (image a.2 s)) [] ⟨[], 0, fun _ => false⟩ ∧ ([] : Bytes) ∉ Online.State.empty.log)
          else mean (unif (Fin N → KeyShare L N)) fun held =>
            mean (lawWith (fun x u => law (midParties H expandA L T a s f.1.1 f.1.2 held none x u))
              (B.rest f.2 (viewOf f.1.1 held)) (MidSt.empty L))
              fun r => ind (accP H expandA (PK.of a (image a.2 s)) r.1.1 r.1.2 ∧ r.1.1 ∉ r.2.1.2.log)) +
            Q * (Fintype.card L.F : ℝ≥0∞)⁻¹) := by
          refine mean_mono _ fun a _ => mean_mono _ fun s _ => mean_mono _ fun f _ => ?_
          split
          · exact bot_le
          · rename_i hT
            have hC : #f.1.1 < T := by omega
            exact inner_le H expandA L T a s f.1.1 hN hC f.1.2 (fun K₀ i => if i ∈ f.1.1 then f.1.2 i else K₀ i)
              (fun _ => rfl) (B.rest f.2) (fun v => (hB f.2 v).2) (fun r => accP H expandA (PK.of a (image a.2 s)) r.1 r.2)
              (fun K key hfit x u hu => hsteps L N T a s f.1.1 K key hN hC hfit x u hu)
      _ = _ := by simp only [mean_add_const]
  have hne : law (Online.game H expandA (toOnline H expandA T B)) True + Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.2 (by simp))⟩
  have e := ENNReal.toReal_mono hne core
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.inv_ne_top.2 (by simp))), ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast] at e
  simp only [World.Pr, Env.Pr, div_eq_mul_inv]
  exact e

/-- **The shared step, at every ask.** -/
theorem stepOK_all (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
    (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N) (hkey : KeysFit L T a s K key)
    (x : (W H expandA).Q ⊕ Ask L N) (u : MidSt L N) (hu : MidInv H L T a s C key u) :
    StepOK H expandA L T a s C K key x u := by
  rcases x with y | x
  · exact y.elim
  cases x with
  | handoff d S named coord => exact stepOK_handoff H expandA L T a s C K key u hu d S named coord
  | round1 n j msg => exact stepOK_round1 H expandA L T a s C K key hu n j msg
  | round2 n j e => exact stepOK_round2 H expandA L T a s C K key hkey hu n j e
  | round3 n j psi psi' => exact stepOK_round3 hkey hu n j psi psi'
  | oracle d j g => exact stepOK_oracle H expandA L T a s C K key u hu d j g

/-- **The signing layer reduces to the online game with false replies** (the Statement's `Reduces`). -/
theorem reduces (H : Bytes → Out) (expandA : Rho → Mat) : Reduces H expandA :=
  reduces_of_steps H expandA fun L _ T a s C K key _ _ hkey x u hu => stepOK_all H expandA L T a s C K key hkey x u hu

end GyreHelped.Layer
