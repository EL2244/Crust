import ShortLived.Proof.Copies
import ShortLived.Proof.Deconvolves
import ShortLived.Proof.Returns
/-! # The key leaves any run on its image and hints

The steps from real hints to a uniform key read nothing of what a run does with the image and the hints. So one term of
ML-DSA-65's own MLWE takes the key out of any such run. -/
noncomputable section
namespace ShortLived.Swap
open Common Common.Ladder ShortLived ShortLived.Plan ShortLived.Hints Classical Finset Function
open scoped ENNReal
variable {S : Signer} {W : Widths} {eS μ : ℝ}
/-- A run on the matrix, the values drawn ahead, the image part of the key and the hints. -/
abbrev Run (S : Signer) := Rho × Mat → (ℕ → Out) × (ℕ → Fin 256 → ℤ) → Vec 6 Fq → (Fin S.cap → Pair) → Prg Prop
variable (W) (run : Run S)
/-- The run on a real share with real hints on the kept challenges. -/
def real : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let x ← ahead S
  let y ← sample (realHints W fun k : Fin S.cap => kept S x.2 k); run a x (Common.image a.2 y.1) y.2
/-- The run with the share drawn given a noisy copy, and the hints from the copy. -/
def copy : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let x ← ahead S
  let y ← sample (copiedShare W S.B fun k : Fin S.cap => kept S x.2 k); run a x (Common.image a.2 y.1) y.2
/-- The run on a uniform image, with real hints on a share that the image does not hold. -/
def dummy : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let x ← ahead S; let t ← sample (unif (Vec 6 Fq))
  let y ← sample (realHints W fun k : Fin S.cap => kept S x.2 k); run a x t y.2
/-- The run as a distinguisher of MLWE. -/
def key : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let x ← ahead S
  let y ← sample (copied W S.B fun k : Fin S.cap => kept S x.2 k); run a x (b + Common.image a.2 y.1) y.2
variable {W}
theorem copies (fit : S.Fit W eS μ) : Pr (real W run) ≤ chi S * Pr (copy W run) := by
  obtain ⟨-, s1, s2, y1, y2, hB⟩ := fit.widths
  rw [← rom_pr, ← rom_pr]
  change World.rom.env.Pr _ ≤ chi S * World.rom.env.Pr _
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s =>
    win_bind_le_mul_of _ (ahead_light S) _ fun x s hx => ?_
  exact win_sample_le _ ((real_le_copy _ s1 s2 y1 y2 (by exact_mod_cast hB) (fills fit hx).1 (fills fit hx).2).mono
    (band_le S.cap)) (fun y => run a x (Common.image a.2 y.1) y.2) s
theorem deconvolves (fit : S.Fit W eS μ) : Pr (copy W run) ≤
    Real.exp (1280 * slack (Widths.post S.B W.s1 W.y1) + 1536 * slack (Widths.post S.B W.s2 W.y2)) *
      World.rom.Pr (do let a ← World.rom.matrix; key W run a (Common.image a.2 (← sample Stock.key))) := by
  rw [← rom_pr]
  have same : Same (do let a ← World.rom.matrix; key W run a (Common.image a.2 (← sample Stock.key)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S
          let y ← sample (Stock.key.bind fun u => (copied W S.B fun k : Fin S.cap => kept S x.2 k).map fun y => (u + y.1, y.2))
          run a x (Common.image a.2 y.1) y.2) := by
    refine Same.right _ fun a => (Same.sample_comm Stock.key (ahead S) fun u x =>
      sample (copied W S.B fun k : Fin S.cap => kept S x.2 k) >>= fun y =>
        run a x (Common.image a.2 u + Common.image a.2 y.1) y.2).trans (Same.right _ fun x => ?_)
    refine .symm ((Same.sample_bind Stock.key _ _).trans (Same.right _ fun u => (Same.sample_map _ _ _).trans ?_))
    simp only [image_add']
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (same.pr World.rom.env).ge (Real.exp_pos _).le)
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s => win_bind_le_mul _ _ _ fun x s => ?_
  exact win_sample_le _ (copiedShare_le W S.B _ (by linarith [fit.posterior.1]) (by linarith [fit.posterior.2]))
    (fun y => run a x (Common.image a.2 y.1) y.2) s
theorem returns (fit : S.Fit W eS μ) :
    World.rom.Pr (do let a ← World.rom.matrix; key W run a (← sample (unif _))) ≤ chi S * Pr (dummy W run) := by
  obtain ⟨-, s1, s2, y1, y2, hB⟩ := fit.widths
  rw [← rom_pr]
  have same : Same (do let a ← World.rom.matrix; key W run a (← sample (unif _)))
      (do let a ← sample (unif (Rho × Mat)); let x ← ahead S; let b ← sample (unif (Vec 6 Fq))
          let y : Pair × (Fin S.cap → Pair) ← sample (copied W S.B fun k : Fin S.cap => kept S x.2 k)
          run a x (b + Common.image a.2 y.1) y.2) :=
    Same.right _ fun a => Same.sample_comm (unif (Vec 6 Fq)) (ahead S) fun b x =>
      sample (copied W S.B fun k : Fin S.cap => kept S x.2 k) >>= fun y => run a x (b + Common.image a.2 y.1) y.2
  refine (same.pr World.rom.env).trans_le ?_
  refine pr_le_mul World.rom.env (Real.exp_pos _).le fun s => win_bind_le_mul _ _ _ fun a s =>
    win_bind_le_mul_of _ (ahead_light S) _ fun x s hx => win_uniform_le _ s (run a x) (Common.image a.2) fun G => ?_
  refine (copy_le_real _ (measurable_restAt ?_ ?_) y1 y2 (by exact_mod_cast hB) (fills fit hx).1 (fills fit hx).2 G).trans
    (mul_le_mul_left (band_le S.cap) _)
  exacts [by linarith [fit.posterior.1], by linarith [fit.posterior.2]]
/-- **One term of ML-DSA-65's own MLWE takes the key out of any run.** -/
theorem swap (fit : S.Fit W eS μ) : (1 + eS) ^ (S.cap + 1) * Pr (real W run) ≤
    keyFactor S W eS * World.rom.mlwe65 (key W run) + endFactor S W eS * Pr (dummy W run) := by
  have h3 := copies run fit
  have h4 := deconvolves run fit
  have h5 := returns run fit
  have split : World.rom.Pr (do let a ← World.rom.matrix; key W run a (Common.image a.2 (← sample Stock.key))) =
      World.rom.mlwe65 (key W run) + World.rom.Pr (do let a ← World.rom.matrix; key W run a (← sample (unif _))) := by
    simp only [World.mlwe65, World.mlwe, lwe, World.Pr]; ring
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have c0 : 0 < chi S := Real.exp_pos _
  set d := Real.exp (1280 * slack (Widths.post S.B W.s1 W.y1) + 1536 * slack (Widths.post S.B W.s2 W.y2)) with hd
  have d0 : 0 < d := Real.exp_pos _
  have key' : keyFactor S W eS = (1 + eS) ^ (S.cap + 1) * chi S * d := rfl
  have fin : endFactor S W eS = (1 + eS) ^ (S.cap + 1) * chi S * d * chi S := rfl
  rw [key', fin]
  rw [split] at h4
  have b := h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h5) d0.le)
  have c := h3.trans (mul_le_mul_of_nonneg_left b c0.le)
  exact (mul_le_mul_of_nonneg_left c k0).trans_eq (by ring)
end ShortLived.Swap
