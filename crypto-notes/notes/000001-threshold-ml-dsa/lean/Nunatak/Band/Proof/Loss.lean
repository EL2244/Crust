import Nunatak.Band.Statement.Loss
import Nunatak.Band.Proof.Online.Top
import Common.LowBits.Main
import LowerBounds.Exact.Proof.Asks
import LowerBounds.Exact.Witness.Side
/-! # The size of the loss, the standard's public key and the count of hash calls -/
noncomputable section
namespace Nunatak.Band
open Classical Function Common Common.Regularity
open Finset hiding image
open scoped BigOperators

theorem small_of (h1 : SmallSigner) (h2 : SmallDealer) : Small := by
  have h0 := Common.Regularity.Main.meanFine
  have e : ∀ A : Mat, min 1 (lossOf A) ≤ signerGap A + dealerGap A + 7 / 4 * fine A := fun A => by
    have a := Chain.signerGap_nonneg A
    have b := Chain.dealerGap_nonneg A
    refine (min_le_right _ _).trans ?_
    unfold lossOf
    have : max (signerGap A) (dealerGap A) ≤ signerGap A + dealerGap A := max_le (by linarith) (by linarith)
    linarith
  unfold SmallSigner at h1
  unfold SmallDealer at h2
  unfold Small
  calc 𝔼 A, min 1 (lossOf A) ≤ 𝔼 A, (signerGap A + dealerGap A + 7 / 4 * fine A) := Finset.expect_le_expect fun A _ => e A
    _ = (𝔼 A, signerGap A) + (𝔼 A, dealerGap A) + 7 / 4 * 𝔼 A, fine A := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.mul_expect]
    _ ≤ 1 / 2 ^ 200 + 1 / 2 ^ 300 + 7 / 4 * (1 / 2 ^ 395) := by
        have := h0.2
        gcongr
    _ ≤ 1 / 2 ^ 199 := by
        set_option exponentiation.threshold 512 in norm_num

theorem uniformLoss_of (h : Small) : UniformLoss := by
  intro N
  have e : ∀ A : Mat, min 1 ((N : ℝ) * lossOf A) ≤ N * min 1 (lossOf A) := fun A => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rcases le_total 1 (lossOf A) with l | l
    · rw [min_eq_left l, mul_one]; exact (min_le_left _ _).trans h1
    · rw [min_eq_right l]; exact min_le_right _ _
  calc 𝔼 A, min 1 ((N : ℝ) * lossOf A) ≤ 𝔼 A, (N : ℝ) * min 1 (lossOf A) := Finset.expect_le_expect fun A _ => e A
    _ = N * 𝔼 A, min 1 (lossOf A) := by rw [Finset.mul_expect]
    _ ≤ N * (1 / 2 ^ 199) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = N / 2 ^ 199 := by rw [mul_one_div]

theorem randomExpand_of (h : UniformLoss) : RandomExpand := by
  intro N
  rw [Finset.expect_comm]
  refine le_trans (le_of_eq ?_) (h N)
  rw [show (fun rho : Rho => 𝔼 e : Rho → Mat, min 1 ((N : ℝ) * lossOf (e rho))) =
    fun _ => 𝔼 A, min 1 ((N : ℝ) * lossOf A) from
      funext fun rho => LowerBounds.Exact.expect_coord rho (fun A => min 1 ((N : ℝ) * lossOf A))]
  exact Finset.expect_const Finset.univ_nonempty _

theorem sizes : Sizes := fun h1 h2 =>
  ⟨small_of h1 h2, uniformLoss_of (small_of h1 h2), randomExpand_of (uniformLoss_of (small_of h1 h2))⟩

theorem lowBits_step (H : Bytes → Out) (e : Rho → Mat) (L n : ℕ) (pre : Bytes) (S : LowBits.Solver)
    (B : ((World.plain H e).mldsa true Stock.key L 55).Forger (Bytes × Sig)) :
    (World.plain H e).euf65 true L B ≤ (World.plain H e).euf65 false L (LowBits.reduce _ pre S n B) +
      (LowBits.atypical (.plain H e) pre Stock.key L + LowBits.cone n + n / 2 ^ 512) ∧
    (World.plain H e).suf65 true L B ≤ (World.plain H e).suf65 false L (LowBits.reduce _ pre S n B) +
      (LowBits.atypical (.plain H e) pre Stock.key L + LowBits.cone n + n / 2 ^ 512) :=
  Common.LowBits.Main.forTypicalKeys H e Stock.key L pre S n B fun _ hs => Stock.key_short hs

theorem standardKey_of (h : Unforgeable) : StandardKey := by
  intro H e N L n B pre S hB hL
  have h1 := h H e N L B hB hL
  have h2 := lowBits_step H e L n pre S (toStock (.plain H e) L B)
  dsimp only at h1 ⊢
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

theorem Protocol.standardKey_of (h : Protocol.Unforgeable) : Protocol.StandardKey := by
  intro H e M c N n L m B pre S hB hL
  have h1 := h H e M c N n L B hB hL
  have h2 := lowBits_step H e L m pre S (toStock (.plain H e) L (Protocol.toOnline (.plain H e) c B))
  dsimp only at h1 ⊢
  refine ⟨(h1.1.trans (add_le_add_left h2.1 _)).trans (le_of_eq ?_),
    (h1.2.trans (add_le_add_left (add_le_add_left h2.2 _) _)).trans (le_of_eq ?_)⟩
  · rw [add_right_comm, add_assoc]
    congr!
  · congr 1
    rw [add_right_comm, add_assoc]
    congr!

namespace Cost
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {hash : Bytes → Prog Q R Out} (hh : ∀ x, (hash x).Calls o 1)
include hh
theorem simulate (t mu) : (LowerBounds.Exact.simulate hash t mu).Calls o 2 :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.bind_le (b := 0) (Prog.Calls.challengeOf hh _ _) (fun _ => trivial) le_rfl
theorem failures (t mu) (n : ℕ) : (Gyre.Online.failures hash t mu n).Calls o (2 * n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact Prog.Calls.bind_le (b := 2 * n) (simulate hh t mu)
      (fun _ => Prog.Calls.ite trivial (Prog.Calls.map ih)) (by omega)
theorem asks (L t mu) : (Gyre.Online.asks hash L t mu).Calls o (416 * L * (L - 1)) := by
  refine Prog.Calls.bind_le (a := 208 * L * (2 * (L - 1))) (b := 0) ?_
    (fun _ => Prog.Calls.sample_bind fun _ => trivial) (le_of_eq (by ring))
  exact Prog.Calls.firstSome (o := o) (a := 2 * (L - 1))
    (p := do Gyre.Online.failures hash t mu (← sample (unif (Fin (L - 1 + 1)))))
    (Prog.Calls.sample_bind fun i => (failures hh t mu i).mono (by have := i.isLt; omega)) (208 * L)
theorem flat (A t n mu) : (Band.flat hash A t n mu).Calls o 2 :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.bind_le (b := 0) (Prog.Calls.challengeOf hh _ _) (fun _ => trivial) le_rfl
theorem failing (A t n mu) : (Band.failing hash A t n mu).Calls o 256 :=
  Prog.Calls.map (Prog.Calls.firstSome (o := o) (a := 2)
    (p := (fun x : Band.Shown => if x.2 = none then some x else none) <$> Band.flat hash A t n mu)
    (Prog.Calls.map (flat hh A t n mu)) 128)
theorem fit (A t n σ) : (Band.fit hash A t n σ).Calls o 1 :=
  Prog.Calls.bind (b := 0) (hh _) fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.sample_bind fun _ => trivial
theorem after (A t n mu σ) : (Chain.after hash A t n mu σ).Calls o 257 := by
  refine Prog.Calls.bind (a := 1) (b := 256) ?_ fun shown => ?_
  · cases σ with
    | none => trivial
    | some σ => exact fit hh A t n σ
  · cases shown with
    | none => exact failing hh A t n mu
    | some x => trivial
theorem simulated (L A t n) {signer : Prog Q R (Option Sig)} (hs : signer.Calls o 0) (mu) :
    (Band.simulated hash L A t n signer mu).Calls o (416 * L * (L - 1) + 257) := by
  rw [Chain.simulated_eq]
  refine Prog.Calls.bind (asks hh L t mu) fun b => ?_
  refine Prog.Calls.bind_le (a := 0) (b := 257) ?_ (after hh A t n mu) le_rfl
  split_ifs
  exacts [hs, trivial]
end Cost

theorem hashes : Hashes := by
  intro W L N n B h1 hB hn pk
  have hh (x : Bytes) : (LowerBounds.Exact.up W (W.hash x)).Calls (!·.isRight) 1 := LowerBounds.Exact.up_hashes W (h1 x)
  have := Prog.Calls.via_two (Q := W.Q ⊕ Band.Ask) (R := Two W.R fun _ => Band.Shown) (Q' := W.Q ⊕ Bytes)
    (R' := Two W.R fun _ => Option Sig) (o := Sum.isRight) (o' := (!·.isRight)) (k := 416 * L * (L - 1) + 259) (k' := 1)
    (m := N) (m' := n) (g := fun
    | .inl y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
    | .inr (n, m) => do
      Band.simulated (fun x => LowerBounds.Exact.up W (W.hash x)) L pk.1.2 pk.2 n
        (call (R := Two W.R fun _ => Option Sig) (Sum.inr m))
        (← digest (fun x => LowerBounds.Exact.up W (W.hash x)) (.of pk.1 pk.2) m)) (by
      rintro (y | ⟨n, m⟩)
      · exact Prog.Calls.call_one _
      · exact Prog.Calls.bind_le (Prog.Calls.digest (k := 1) hh _ m) (fun mu =>
          Cost.simulated hh L _ _ _ (Prog.Calls.call_zero rfl 0) mu) (by simp only [Sum.isRight_inr, if_true]; omega))
    (hB pk) (hn pk)
  rw [one_mul] at this
  exact this
end Nunatak.Band
