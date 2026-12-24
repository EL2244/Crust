import LowerBounds.Resharing.Bytes.Proof.Top
import Common.Ladder.Proof.LowPart
import Common.Ladder.Proof.Convolve
/-! # Drawing the low parts afresh, one key at a time -/
noncomputable section
namespace LowerBounds.Resharing.Bytes
open Classical Function Common Common.Ladder Common.Ladder.Sim
open scoped ENNReal
variable {Z X α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {f L : ℕ}

theorem via_silent (k : OwnKeys f) {p : Prog (Ask Z f) (Reply V f) α} (h : p.Calls Sum.isRight 0) :
    p.via (signer ν L k) = p.via (silent ν) := by
  induction p with
  | ret a => rfl
  | draw p g ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x g ih =>
    obtain y | y := x
    · exact congrArg _ (funext fun r => ih r (h.2 r))
    · exact absurd h.1 (by simp)

theorem stock_short : ∀ k ∈ (each f fun _ => stockKey).support, ∀ i, size (k i).2.1 ≤ 4 ∧ size (k i).2.2 ≤ 4 := by
  intro k hk i
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 (each_support hk i)
  obtain ⟨s, hs, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [← e]; exact key_short s hs

theorem stock_matrix (i : Fin f) : (each f fun _ => stockKey).map (fun k => (k i).1.2) = unif Mat :=
  ext_mean fun g => by
    rw [mean_map, mean_each_update _ i]
    simp only [update_self, mean_const, stockKey, mean_bind, mean_map]
    exact mean_snd g

/-- The value of the attack for given public vectors. -/
def worth (ν : (z : Z) → PMF (V z)) (L : ℕ) (R : Run V f X) (m : Bytes) (k : Shown f) : ℝ≥0∞ :=
  run ν (play ν L R m k) empty fun v _ => ind v
/-- The value when the first `j` keys have drawn low parts. -/
def mix (ν : (z : Z) → PMF (V z)) (L : ℕ) (R : Run V f X) (m : Bytes) (j : ℕ) : ℝ :=
  (mean (each f fun i => if i.val < j then drawnLow else trueLow) (worth ν L R m)).toReal

variable (R : Run V f X) (m : Bytes)
theorem step (j : Fin f) : mix ν L R m j - mix ν L R m (j + 1) =
    (World.romWith ν).mlwe65 (embed ν L R m j) - (World.romWith ν).mlwe65 (embedDrawn ν L R m j) := by
  let at' (y : (Rho × Mat) × Vec 6 Fq) : ℝ≥0∞ :=
    mean (each f fun i => if i < j then drawnLow else trueLow) fun k => worth ν L R m (update k j y)
  have h1 : mix ν L R m j = (mean trueLow at').toReal := by
    unfold mix; rw [mean_each_update _ j, if_neg (lt_irrefl _)]; rfl
  have h2 : mix ν L R m (j + 1) = (mean drawnLow at').toReal := by
    have : (fun i : Fin f => if i.val < j + 1 then drawnLow else trueLow) =
        update (fun i : Fin f => if i < j then drawnLow else trueLow) j drawnLow := by
      funext i
      by_cases e : i = j
      · subst e; simp
      · have : i.val ≠ j.val := fun h => e (Fin.ext h)
        rw [update_of_ne e]
        exact if_congr (by rw [Fin.lt_def]; omega) rfl rfl
    unfold mix; rw [this, each_update, mean_bind]; simp only [mean_map]; rfl
  have pr (μ : Rho × Mat → PMF (Vec 6 Fq)) (D : (World.romWith ν).Distinguisher (Vec 6 Fq)) :
      (World.romWith ν).env.Pr (sample (unif (Rho × Mat)) >>= fun a => sample (μ a) >>= fun t => D a t) =
        (mean (unif (Rho × Mat)) fun a => mean (μ a) fun t => run ν (D a t) empty fun v _ => ind v).toReal := by
    rw [pr_eq_run]; simp only [run_bind, run_sample]
  have pr' (D : (World.romWith ν).Distinguisher (Vec 6 Fq)) :
      (World.romWith ν).env.Pr (sample (unif (Rho × Mat)) >>= fun a => sample Stock.key >>= fun s => D a (image a.2 s)) =
        (mean (unif (Rho × Mat)) fun a => mean Stock.key fun s => run ν (D a (image a.2 s)) empty fun v _ => ind v).toReal := by
    rw [pr_eq_run]; simp only [run_bind, run_sample]
  have e1 a t : run ν (embed ν L R m j a t) empty (fun v _ => ind v) = at' (a, t) := by
    simp only [embed, run_bind, run_sample]; rfl
  have e2 a t : run ν (embedDrawn ν L R m j a t) empty (fun v _ => ind v) = mean (refill (high t)) fun t' => at' (a, t') := by
    simp only [embedDrawn, run_bind, run_sample, e1]
  have m1 : (World.romWith ν).mlwe65 (embed ν L R m j) = _ - _ :=
    congrArg₂ (· - ·) (pr' (embed ν L R m j)) (pr (fun _ => unif _) (embed ν L R m j))
  have m2 : (World.romWith ν).mlwe65 (embedDrawn ν L R m j) = _ - _ :=
    congrArg₂ (· - ·) (pr' (embedDrawn ν L R m j)) (pr (fun _ => unif _) (embedDrawn ν L R m j))
  have u a : mean (unif (Vec 6 Fq)) (fun t => mean (refill (high t)) fun t' => at' (a, t')) =
      mean (unif (Vec 6 Fq)) fun t => at' (a, t) := by rw [← mean_bind, unif_refill]
  rw [h1, h2, m1, m2]
  simp only [e1, e2, u, drawnLow, trueLow, stockKey, mean_bind, mean_map]
  ring

theorem claimHidden_holds : ClaimHidden := by
  intro Z V ν f X L qh₀ qh qs R m hH hR hm
  have h := claim_holds Z V ν f X _ L qh₀ 0 qh qs R m stock_short stock_matrix hR hm
  have h0 : (World.romWith ν).env.Pr (attack ν (each f fun _ => stockKey) L R m) = mix ν L R m 0 := by
    have : (each f fun i : Fin f => if i.val < 0 then drawnLow else trueLow) = (each f fun _ => stockKey).map shown := by
      simp only [Nat.not_lt_zero, if_false, trueLow]
      exact Common.Ladder.each_map _ _ _
    rw [pr_eq_run, mix, this, mean_map]
    simp only [attack, worth, play, run_bind, run_sample, via_silent _ (hR _).2.1]
  have hf : (World.romWith ν).env.Pr (attackHidden ν L R m) = mix ν L R m f := by
    rw [pr_eq_run, mix]
    simp only [attackHidden, run_bind, run_sample, Fin.is_lt, if_true, drawnLow]
    rw [each_bind, mean_bind]
    refine congrArg _ (mean_congr _ fun k _ => mean_congr _ fun k' hk' => ?_)
    obtain ⟨e1, e2⟩ := hH k k' fun i => by
      obtain ⟨t, ht, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (each_support hk' i)
      rw [← e]; exact ⟨rfl, (high_refill ht).symm⟩
    simp only [e1, e2, worth, play, run_bind]
  have sum : ∑ j : Fin f, (mix ν L R m j - mix ν L R m (j + 1)) = mix ν L R m 0 - mix ν L R m f := by
    rw [Fin.sum_univ_eq_sum_range (fun j => mix ν L R m j - mix ν L R m (j + 1)) f, Finset.sum_range_sub']
  simp only [step] at sum
  rw [hf, sum]
  linarith

end LowerBounds.Resharing.Bytes
