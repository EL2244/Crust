import OracleGames
import TowerBytes.EndTheoremBounds
import TowerBytes.NarrowSliceEnd
/-! The expressions that bitsGraded and bitsGradedQ evaluate are the bounds of the steps, for files whose margins are the graded ones. -/
set_option autoImplicit false
set_option maxRecDepth 20000
open Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut
namespace TowerProofs.ByteImages.FTwoLanes
open TowerProofs.BlakeCipher SliceQuantum TL Im
variable {σ τ ρ : Type} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} (i : (famA τ ρ adv).ι) (c : cids (opn i.1) = true) (m : margins (opn i.1) = true)
theorem margin_le {x y : ℕ} (l : x ≤ y) : (1 : ℝ) / 2 ^ (128 + y) ≤ 1 / 2 ^ (128 + x) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
theorem _root_.TowerProofs.QB.program {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {T E} {e n : ℝ} (h : QB (X := X) (Y := Y) T E e n) : QP T E (4 * T ^ 2 * (e + 2 * n)) := h.2
theorem QB_le {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {T E} {e e' n : ℝ} (h : QB (X := X) (Y := Y) T E e n) (l : e ≤ e') : QB T E e' n :=
  ⟨fun H _ _ q u Ψ r a => (h.1 H q u Ψ r a).trans (by gcongr), fun H _ _ φ q a b f g => (h.2 H φ q a b f g).trans (by gcongr)⟩
theorem QHB_le {t : TL} {T E e e'} (k : t.QHB T E e) (l : e ≤ e') : t.QHB T E e' := (pr_mono fun _ => mt fun u => QB_le u (by gcongr)).trans k
theorem QKB_le {t : TL} {T E e e'} (k : t.QKB T E e) (l : e ≤ e') : t.QKB T E e' := (pr_mono fun _ => mt fun u => QB_le u (by gcongr)).trans k
/-- the history proof at 2^-160, as in imageSpread_end: 2^128.49 calls -/
theorem history_bits : cC 160 (1.413 * 2 ^ 128) < 1 := by simp only [cC, BlakeCipher.ρ]; set_option exponentiation.threshold 300 in norm_num
include c m
attribute [local irreducible] opn gs tLanes pinF mG mH mK DownI DownKU DownKA Im.DownU Im.DownC cids
theorem classical_steps (Q : ℕ) : GSeal.ideal.Rare (¬ DownI i ·) ∅ Q (cG 4 Q) ∧ (EndTheorem.wH i).Rare (¬ (opn i.1).DownU _ ·) ∅ Q (cH 8 Q) ∧ (EndTheorem.wK i).Rare (¬ DownKU i ·) ∅ Q (cK 8 Q) := by
  obtain ⟨g, h, k⟩ := of_decide_eq_true m
  have H := ((FinGradedN i c).1 ∅ Q (fun _ m => (Finset.notMem_empty _ m).elim) fun ⟨_, _, n, _⟩ => (Finset.notMem_empty _ n).elim).1
  have K := (FinGradedN i c).2.1 ∅ Q (fun _ => 1) ((Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) fun _ m => (Finset.notMem_empty _ m).elim
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at H K
  refine ⟨(FinGraded.2.1 4 Q).imp fun _ => mt fun d => d i g, fun _ A a => (H _ A a).trans ?_, fun _ A a => (K _ A a).trans ?_⟩
  · have := margin_le h; unfold cH; gcongr
  · have := margin_le k; unfold cK; gcongr
/-- QGB, QHB and QKB bound a quantum program by 4 T^2 (e + 2 n) (QB.program), with the e and n of bitsGradedQ -/
theorem quantum_steps (T : ℕ) : let t := (famA τ ρ adv).t i
    QGB T (¬ DownI i ·) (1 / 2 ^ (128 + 4)) ∧ t.QHB T (¬ (opn i.1).DownC t ·) (1 / 2 ^ (128 + 8)) ∧ t.QKB T (¬ DownKA i ·) (1 / 2 ^ (128 + 8)) :=
  have ⟨g, h, k⟩ := of_decide_eq_true m; have F := EndTheorem.FinQThree T i c
  ⟨(FinGraded.2.2.1 4 T).imp fun _ => mt fun d => d i g, QHB_le F.2.1 (margin_le h), QKB_le F.2.2 (margin_le k)⟩
#print axioms classical_steps
#print axioms quantum_steps
end TowerProofs.ByteImages.FTwoLanes
