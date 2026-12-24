import Ml87.ShortLived.Proof.Plan
import Ml87.ShortLived.Proof.Copied
-- A copy of `ShortLived.Proof.Deconvolves` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The share given its copy is a stock secret plus a rest -/
noncomputable section
namespace ShortLived.Plan
open Common Common.Ladder Classical Finset Function MeasureTheory
open scoped ENNReal

theorem map_shift_apply {α β : Type} [AddCommGroup α] (p : PMF (α × β)) (u : α) (x : α × β) :
    p.map (fun y => (u + y.1, y.2)) x = p (x.1 - u, x.2) := by
  rw [PMF.map_apply]
  exact (tsum_eq_single (x.1 - u, x.2) fun y hy => if_neg fun c => hy (by rw [c]; simp)).trans (if_pos (by simp))
theorem conv_apply {α : Type} [AddCommGroup α] (p p' : PMF α) (x : α) : conv p p' x = ∑' u, p u * p' (x - u) := by
  rw [conv_eq, PMF.bind_apply]
  refine tsum_congr fun u => congrArg _ ?_
  rw [PMF.map_apply, tsum_eq_single (x - u) fun y hy => if_neg fun c => hy (by rw [c]; simp), if_pos (by simp)]

/-- The share with its hints lies within the ratio of the deconvolution of a stock secret plus the rest with its hints. -/
theorem copiedShare_le (W : Widths) (B : ℝ) {n : ℕ} (cs : Fin n → Fin 256 → ℤ) (h1 : 2 ≤ Widths.post B W.s1 W.y1)
    (h2 : 2 ≤ Widths.post B W.s2 W.y2) :
    RatioLe (.ofReal (Real.exp (1792 * slack (Widths.post B W.s1 W.y1) + 2048 * slack (Widths.post B W.s2 W.y2))))
      (copiedShare W B cs) (Stock.key.bind fun u => (copied W B cs).map fun y => (u + y.1, y.2)) := fun x => by
  have mr := measurable_restAt (a1 := Widths.post B W.s1 W.y1) (a2 := Widths.post B W.s2 W.y2) (by linarith) (by linarith)
  have m : ∀ u, Measurable fun e => restAt (Widths.post B W.s1 W.y1) (Widths.post B W.s2 W.y2) (centre W B e) (x.1 - u) *
      hintMass W B cs e x.2 := fun u => ((mr _).comp (measurable_centre W B)).mul (measurable_hintMass W B cs _)
  rw [copiedShare, copiedWith_apply W B cs (measurable_gaussAt _ _), PMF.bind_apply]
  simp only [map_shift_apply, copied, copiedWith_apply W B cs mr]
  simp only [← lintegral_const_mul _ (m _)]
  rw [← lintegral_tsum fun u => ((m u).const_mul _).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => ?_
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  rw [← conv_apply]
  exact mul_le_mul_left (ratioLe_gaussAt h1 h2 (centre W B e) x.1) _

/-- A bound by a ratio on a draw bounds the chance of the run that follows. -/
theorem win_sample_le {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {k : ℝ≥0∞} {p p' : PMF α}
    (e : RatioLe k p p') (f : α → Prog Q R Prop) (s : σ) : win h (sample p >>= f) s ≤ k * win h (sample p' >>= f) s := by
  rw [win_sample_bind, win_sample_bind, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by rw [← mul_assoc]; exact mul_le_mul_left (e a) _
theorem win_bind_le_mul {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {k : ℝ≥0∞} (p : Prog Q R α)
    {f f' : α → Prog Q R Prop} (s : σ) (e : ∀ a t, win h (f a) t ≤ k * win h (f' a) t) :
    win h (p >>= f) s ≤ k * win h (p >>= f') s := by
  rw [win_bind, win_bind, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun r => by rw [mul_left_comm]; exact mul_le_mul_right (e _ _) _
theorem pr_le_mul {Q : Type} {R : Q → Type} (E : Env Q R) {p p' : Prog Q R Prop} {k : ℝ} (hk : 0 ≤ k)
    (e : ∀ s, win E.answer p s ≤ .ofReal k * win E.answer p' s) : E.Pr p ≤ k * E.Pr p' := by
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_ofReal hk, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (law_ne_top E p')) ?_
  rw [law_true, law_true, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun s => by rw [mul_left_comm]; exact mul_le_mul_right (e s) _

variable {S : Signer}
/-- The run of the simulated signer on the image `t` and the hints `hs`, with the test of a win. -/
def onImage (𝒜 : Adversary S) (a : Rho × Mat) (x : (ℕ → Out) × (ℕ → Fin 256 → ℤ)) (t : Vec 8 Fq) (hs : Fin S.cap → Pair) :
    Prg Prop := do
  let r ← (𝒜 a).serve (simStep S a ⟨fun o => (t + o, t), x.1, x.2, kept S x.2,
    fun k => if h : k < S.cap then hs ⟨k, h⟩ else 0⟩) .empty
  winsWith S (look r.2.table) a r.1 (r.2.t.map (·.1)) r.2.sessions

theorem deconvolves : Deconvolves := fun S W eS μ fit 𝒜 => by
  rw [← rom_pr]
  have same : Same (do let a ← World.rom.matrix; toKey W 𝒜 a (image a.2 (← sample Stock.key)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S
          let y ← sample (Stock.key.bind fun u => (copied W S.B fun k : Fin S.cap => kept S x.2 k).map fun y => (u + y.1, y.2))
          onImage 𝒜 a x (image a.2 y.1) y.2) := by
    refine Same.right _ fun a => (Same.sample_comm Stock.key (ahead S) fun u x =>
      sample (copied W S.B fun k : Fin S.cap => kept S x.2 k) >>= fun y => onImage 𝒜 a x (image a.2 u + image a.2 y.1) y.2).trans
      (Same.right _ fun x => ?_)
    refine .symm ((Same.sample_bind Stock.key _ _).trans (Same.right _ fun u => (Same.sample_map _ _ _).trans ?_))
    simp only [image_add']
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (same.pr World.rom.env).ge (Real.exp_pos _).le)
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s => win_bind_le_mul _ _ _ fun x s => ?_
  exact win_sample_le _ (copiedShare_le W S.B _ (by linarith [fit.posterior.1]) (by linarith [fit.posterior.2]))
    (fun y => onImage 𝒜 a x (image a.2 y.1) y.2) s
end ShortLived.Plan
