import Ml87.ShortLived.Proof.Joint
import Ml87.ShortLived.Proof.Kept
import Ml87.Common.Tools.Law
import Ml87.ShortLived.Proof.Deconvolves
-- A copy of `ShortLived.Proof.Copies` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # From real hints to hints from a noisy copy -/
noncomputable section
namespace ShortLived.Plan
open Common Common.Ladder Classical Finset Function ShortLived.Hints
open scoped ENNReal

theorem leaves_seq {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_each {Q α : Type} {R : Q → Type} {P : α → Prop} : ∀ {n : ℕ} {f : Fin n → Prog Q R α},
    (∀ i, Leaves P (f i)) → Leaves (fun v => ∀ i, P (v i)) (each n f)
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, h => leaves_seq (h 0) fun _ ha => leaves_seq (leaves_each fun i => h i.succ) fun _ hv => Fin.cases ha hv

/-- Each challenge that is read ahead has at most 60 signs. -/
theorem ahead_light (S : Signer) : Leaves (fun x => ∀ i, Light (x.2 i)) (ahead S) :=
  leaves_seq (P := fun _ => True) (fun _ => trivial) fun outs _ =>
    leaves_seq (leaves_each (P := Light) fun _ => fun o => light_ball o) fun cs h => fun i => by
      show Light (if h : i < S.cap then cs ⟨i, h⟩ else 0)
      split
      exacts [h _, light_zero]
theorem same_win {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {p p' : Prog Q R Prop} (e : Same p p')
    (s : σ) : win h p s = win h p' s := by
  unfold win; rw [e _ h s]

theorem win_bind_le_mul_of {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {k : ℝ≥0∞} {P : α → Prop}
    {p : Prog Q R α} (hp : Leaves P p) {f f' : α → Prog Q R Prop} (s : σ)
    (e : ∀ a t, P a → win h (f a) t ≤ k * win h (f' a) t) : win h (p >>= f) s ≤ k * win h (p >>= f') s := by
  rw [win_bind, win_bind, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (lawWith h p s).support
  · rw [mul_left_comm]; exact mul_le_mul_right (e _ _ (lawWith_leaves hp s r hr)) _
  · rw [(PMF.apply_eq_zero_iff _ r).2 hr, zero_mul]; exact zero_le

variable {S : Signer} {W : Widths} {eS μ : ℝ}
/-- The covariances of the hints on the kept challenges are positive semidefinite. -/
theorem fills (fit : S.Fit W eS μ) {cs : ℕ → Fin 256 → ℤ} (hc : ∀ i, Light (cs i)) :
    Fills 7 (Widths.cont W.y1) S.B (fun k : Fin S.cap => kept S cs k) ∧
    Fills 8 (Widths.cont W.y2) S.B fun k : Fin S.cap => kept S cs k := by
  obtain ⟨-, -, -, y1, y2, hB⟩ := fit.widths
  exact ⟨kept_cov hc hB 7 (by unfold Widths.cont; nlinarith), kept_cov hc hB 8 (by unfold Widths.cont; nlinarith)⟩

/-- The real source draws the share with its hints at once. -/
theorem real_same (𝒜 : Adversary S) (a : Rho × Mat) (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (t : Pair → Vec 8 Fq) :
    Same (do let s ← sample (gauss₂ W.s1 W.s2); let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
             onImage 𝒜 a x (t s) fun k => (scale (kept S x.2 k) s.1 + (ys k).1, scale (kept S x.2 k) s.2 + (ys k).2))
      (do let y ← sample (realHints W fun k : Fin S.cap => kept S x.2 k); onImage 𝒜 a x (t y.1) y.2) :=
  .symm ((Same.sample_bind _ _ _).trans (Same.right _ fun _ => (Same.sample_bind _ _ _).trans
    (Same.right _ fun _ => Same.sample_pure _ _)))

theorem copies : Copies := fun S W eS μ fit 𝒜 => by
  obtain ⟨-, s1, s2, y1, y2, hB⟩ := fit.widths
  rw [← rom_pr, ← rom_pr]
  change World.rom.env.Pr _ ≤ chi S * World.rom.env.Pr _
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s =>
    win_bind_le_mul_of _ (ahead_light S) _ fun x s hx => ?_
  refine (same_win _ (real_same 𝒜 a x (Common.image a.2)) s).trans_le ?_
  exact win_sample_le _ ((real_le_copy _ s1 s2 y1 y2 (by exact_mod_cast hB) (fills fit hx).1 (fills fit hx).2).mono
    (band_le S.cap)) (fun y => onImage 𝒜 a x (Common.image a.2 y.1) y.2) s
end ShortLived.Plan
