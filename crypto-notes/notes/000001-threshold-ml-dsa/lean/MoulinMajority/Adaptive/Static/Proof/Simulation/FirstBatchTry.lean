-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FirstBatchTry`.
import MoulinMajority.Adaptive.Static.Proof.Packed.SumAll
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstBatchLaw
import MoulinMajority.Adaptive.Static.Proof.Simulation.Lin
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkPlan
open Common Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.FirstBatch
open Classical Function Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Up.Gate (boxTry addBlocks)
variable {G : Setup} (w : World G) (a : PrepRun G) (κ : PrepResult G) (h : Party G)

def aimL (m : Fin 2816 → Fp) (z : Fin 8 → Drawn) (δ : Fin 32 → Pair) : OutputShares := let r := a.transcript.task.row
  let x (τ : ℕ) : ℕ → Fp := flat (modP (Proof.slice (z (.ofNat 8 (τ / 4))).1.nonce (.ofNat 4 τ)))
  let u (τ : ℕ) := (z (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)
  let live (τ : ℕ) (v : Vals) : Vals := if (κ.revealed τ).isSome then v else 0
  fun | .keyMask => ofP (nth m) | .nonce τ => live τ fun k => (x τ k, w.mq Task.plan a κ h τ (x τ) (nth δ τ) k)
      | .cross τ => live τ (ofP (below 256 fun k => ∑ b ∈ range 11, scaleOf r b * slot (x τ) b k * slot (nth m) b (255 - k)))
      | .noise τ => live τ (ofP fun | 0 => (u τ).1.gn + (u τ).2 | j + 1 => hotOf (u τ).2 j) | _ => 0
variable (R : Fin 32 → Pair)
def rho (τ : ℕ) : Pair := nth R τ - w.otherDithers a.transcript h (candidateOf a.transcript.task (a.transcript.reply 3) τ)
def aimR (u : Fin 3 → Fin 2960 → Twin) : OutputShares := fun
  | .keyMask => cut (2816, 0) (nth (u 0))
  | .nonce τ => ofQ fun k => (w.secrets a κ (.nonce τ) k).2 -
      (flat (a.transcript.task.plan.roundedShare a.transcript.task h (w.holds a.transcript h) (candidateOf a.transcript.task (a.transcript.reply 3) τ) - rho w a h R τ) k : ℤ)
  | _ => 0
def offset (τ : ℕ) : Both Fp := both (fun k => (w.secrets a κ (.nonce τ) k).1 -
  a.transcript.task.plan.additiveShare a.transcript.task h (w.holds a.transcript h) (2816 * candidateOf a.transcript.task (a.transcript.reply 3) τ + k)) - unlift a.transcript.task.row (rho w a h R τ)
variable (z : Fin 8 → Drawn) (δ : Fin 32 → Pair)
def made (τ : ℕ) : Box.Attempt :=
  boxTry a.transcript.task.row (fun i => offset w a κ h R (4 * (τ / 4) + i)) (z (.ofNat 8 (τ / 4))) (fun i => nth δ (4 * (τ / 4) + i)) (.ofNat 4 τ)
variable {w a κ h R z δ} {τ : ℕ} {m : Fin 2816 → Fp} {u : Fin 3 → Fin 2960 → Twin}
theorem place (τ : ℕ) : 4 * (τ / 4) + (Fin.ofNat 4 τ : ℕ) = τ := Nat.div_add_mod τ 4
theorem gap_nx (ho : (κ.revealed τ).isSome) (k : ℕ) : (aimL w a κ h m z (δ + R) (.nonce τ) - aimR w a κ h R u (.nonce τ)) k =
    (flat (modP (made w a κ h R z δ τ).x) k, ((flat (made w a κ h R z δ τ).y k : ℤ) : Fq)) := by
  have e : rounded a.transcript.task (fun g => flat (modP (made w a κ h R z δ τ).x) g - ((w.secrets a κ (.nonce τ) g).1 -
      a.transcript.task.plan.additiveShare a.transcript.task h (w.holds a.transcript h) (2816 * candidateOf a.transcript.task (a.transcript.reply 3) τ + g)))
      (nth (δ + R) τ - w.otherDithers a.transcript h (candidateOf a.transcript.task (a.transcript.reply 3) τ)) = (made w a κ h R z δ τ).y + rho w a h R τ := by
    have d : nth (δ + R) τ - w.otherDithers a.transcript h (candidateOf a.transcript.task (a.transcript.reply 3) τ) = nth δ τ + rho w a h R τ := by
      rw [rho, ← add_sub_assoc]; congr 1
      simp only [nth_eq]; split_ifs <;> simp
    simp only [d, made, boxTry, place, rounded, offset, ← Round.residue_shift']
    rw [add_right_comm]
    congr 2
    conv_rhs => rw [← both_flat (modP _)]
    rfl
  have add (x y : Pair) : flat (x + y) k = flat x k + flat y k := by
    simp only [flat, nth_eq]; split_ifs <;> simp
  have sub (x y : Pair) : flat (x - y) k = flat x k - flat y k := by
    simp only [flat, nth_eq]; split_ifs <;> simp
  refine Prod.ext (sub_zero _ |>.trans ?_) ?_
  · simp only [aimL, ho, if_true]; rfl
  · simp only [aimL, aimR, ho, if_true, Pi.sub_apply, Prod.snd_sub, ofQ, World.mq]
    erw [e]
    rw [add, sub]; push_cast; ring
theorem aimL_coin (ho : (κ.revealed τ).isSome) : (aimL w a κ h m z (δ + R) (.noise τ) 0).1 = ((made w a κ h R z δ τ).gn : Fp) + (made w a κ h R z δ τ).gr ∧
    ∀ j, (aimL w a κ h m z (δ + R) (.noise τ) (1 + j)).1 = hotOf (made w a κ h R z δ τ).gr j := by
  simp only [aimL, ho, if_true, Nat.add_comm 1]
  exact ⟨rfl, fun _ => rfl⟩
theorem gv_of (ho : (κ.revealed τ).isSome) {k : Pair} {d : ℕ → Fp} (hd : ∀ i < 2816, nth m i + d i = flat (modP k) i) {o : OutputShares}
    (hx : ∀ i, (o (.nonce τ) i).1 = (aimL w a κ h m z (δ + R) (.nonce τ) i).1) (hu : o (.cross τ) = aimL w a κ h m z (δ + R) (.cross τ))
    (hc : o (.noise τ) = aimL w a κ h m z (δ + R) (.noise τ)) (hk : ∀ i < 2944, (o .key i).1 = (keyAndGram a.transcript.task.row k i).1) (c) :
    testShare a.transcript.task d c τ o = (logRatio a.transcript.task.row (made w a κ h R z δ τ).x k c : ℤ) + (made w a κ h R z δ τ).gn + (made w a κ h R z δ τ).gr := by
  rw [gv_true a.transcript.task (made w a κ h R z δ τ).x k hd (fun i _ => ?_) (fun i hi => ?_) (fun i hi => ?_), hc, (aimL_coin ho).1, add_assoc]
  · rw [hx]; simp only [aimL, ho, if_true]; rfl
  · rw [hu]; simp only [aimL, ho, if_true, ofP, below, hi]; rfl
  · rw [hk _ (by omega)]
    simp [keyAndGram, cut, show 2816 + i < 2944 by omega]
theorem plain_low (r : Row) (k : Pair) {i : ℕ} (hi : i < 2816) : (keyAndGram r k i).1 = flat (modP k) i := by
  simp only [keyAndGram, cut, show i < 2944 by omega, hi, if_true, Prod.fst_intCast, flat, nth_eq, modP]
  split_ifs <;> simp
theorem image_flat (A : Mat) (y : Pair) : imageOf A (fun n => ((flat y n : ℤ) : Fq)) = Common.image A y := by
  have e : both (fun n => ((flat y n : ℤ) : Fq)) = (modq y.1, modq y.2) := by
    conv_rhs => rw [← both_flat y]
    rfl
  rw [imageOf, e]; rfl

theorem gvPoint_after (t : Task G) (d c τ o) : testShare t.afterCommit d c τ o = testShare t d c τ o := by
  unfold testShare; rw [Task.after_row]
theorem hides_try {g : Oracles} {s : State G} {C : Crowd G} {key : KeyInfo} {k : Pair} {K : Vals} (ht : C.t = a.transcript.task.afterCommit)
    (ho : (κ.revealed τ).isSome) (tot : ∀ x, x ≠ .key → x ≠ .pad → x ≠ .wideMask → C.tot x = aimL w a κ h m z (δ + R) x)
    (hk : ∀ i < 2944, (C.tot .key i).1 = (keyAndGram a.transcript.task.row k i).1) (hK : K = keyAndGram a.transcript.task.row k)
    (quiet : ∀ j d, s.Tagged j d → ¬ C.Under d) :
    HidesTry g s C key (update (aimL w a κ h m z (δ + R) - aimR w a κ h R u) .key K) τ k (made w a κ h R z δ τ) := by
  have hd (i) (hi : i < 2816) : nth m i + (C.pool g key).maskedKey i = flat (modP k) i := by
    simp only [Crowd.pool, Crowd.diff, cut, hi, if_true, Pi.sub_apply, Prod.fst_sub, hk i (by omega), plain_low _ _ hi,
      tot .keyMask nofun nofun nofun, aimL, ofP, add_sub_cancel]
  have nx (i) : update (aimL w a κ h m z (δ + R) - aimR w a κ h R u) .key K (.nonce τ) i =
      (flat (modP (made w a κ h R z δ τ).x) i, ((flat (made w a κ h R z δ τ).y i : ℤ) : Fq)) := by
    rw [update_of_ne (show Output.nonce τ ≠ .key from nofun)]; exact gap_nx ho i
  have coin : update (aimL w a κ h m z (δ + R) - aimR w a κ h R u) .key K (.noise τ) = aimL w a κ h m z (δ + R) (.noise τ) :=
    (update_of_ne (show Output.noise τ ≠ .key from nofun) _ _).trans (sub_zero _)
  refine ⟨fun c => ?_, fun j => ?_, fun _ => ⟨fun n => ?_, fun j => ?_⟩, fun _ => ?_, fun _ c => ?_, nofun, nofun, nofun,
    fun j d tg un => (quiet j d tg un).elim⟩
  · rw [ht, gvPoint_after, Task.after_row]
    exact gv_of ho hd (fun i => by rw [tot (.nonce τ) nofun nofun nofun]) (tot (.cross τ) nofun nofun nofun)
      (tot (.noise τ) nofun nofun nofun) hk c
  · rw [tot (.noise τ) nofun nofun nofun]; exact (aimL_coin ho).2 j
  · rw [nx]; simp [flat, nth_fin]
  · rw [coin]; exact (aimL_coin ho).2 j
  · simp only [nx]; exact image_flat _ _
  · rw [ht, gvPoint_after, Task.after_row]
    refine gv_of ho hd (fun i => ?_) ((update_of_ne (show Output.cross τ ≠ .key from nofun) _ _).trans (sub_zero _)) coin (fun i _ => by rw [update_self, hK]) c
    rw [nx]; simp only [aimL, ho, if_true]; rfl
end MoulinMajority.Adaptive.FirstBatch
