import LargeTables.Proof.Engine.Marked

/-! The steps, joined. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ}

theorem ofReal_bound (N : Setting.Counts) (pos : 0 ≤ η) : ENNReal.ofReal (G.bound N η) =
    3 * (N.all G : ℝ≥0∞) ^ 2 / Fintype.card G.Dg + (N.calls / Fintype.card G.Mac + N.steps / Fintype.card G.Mac) + N.calls * .ofReal (14 * η) +
      5 * (N.names * .ofReal η) + 2 * (N.calls * .ofReal (14 * G.spare)) := by
  have sp : 0 ≤ G.spare := sum_nonneg fun _ _ => by positivity
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  have m : (0 : ℝ) < Fintype.card G.Mac := by exact_mod_cast Fintype.card_pos_iff.2 ⟨0⟩
  unfold Setting.bound
  rw [ENNReal.ofReal_add (by positivity) (by positivity), show (N.calls : ℝ) * (28 * G.spare) = 2 * (N.calls * (14 * G.spare)) by ring,
    ENNReal.ofReal_mul (p := 2) (by positivity), ENNReal.ofReal_mul (p := N.calls) (q := 14 * G.spare) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_div_of_pos m,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 3) (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (p := N.calls) (by positivity), ENNReal.ofReal_mul (p := N.names) (by positivity), ENNReal.ofReal_mul (p := 5) (by positivity),
    ENNReal.add_div]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

section
variable (g₀ : Given G C C' X η) {α : Type} (A : Prog G.Call (Setting.Call.Ans G) α)
include g₀
/-- The move changes no mean off the bad events. -/
theorem move_eq (move : StepMove) (fake : Bool) (g : α → ℝ≥0∞) :
    avg C C' X fake false A (fun ω a z τ => ind (z.Good ∧ Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ) * g a) =
      avg C C' X fake true A fun ω a z τ => ind (z.Good ∧ Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ) * g a := by
  have key (a z τ) (r : Reach C C' X z τ) :
      (world C C' fake false).mass (fun ω => ind (z.Good ∧ Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ) * g a) τ =
        (world C C' fake true).mass (fun ω => ind (z.Good ∧ Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ) * g a) τ := by
    rw [World.mass_mul_const, World.mass_mul_const]
    by_cases z0 : z.Good
    · simp only [z0, true_and]; rw [move G C C' X η g₀ fake z τ r z0]
    · simp [z0, World.mass_zero]
  exact le_antisymm (avg_le_avg A fun a z τ r => (key a z τ r).le) (avg_le_avg A fun a z τ r => (key a z τ r).ge)
omit g₀ in
theorem on_le_on {W W' : World (Peek.Ans (G := G)) (Omega G)} {φ φ' : Omega G → α → Pub G → Log G → ℝ≥0∞} (h : ∀ a z τ, Reach C C' X z τ →
      W.mass (φ · a z τ) τ ≤ W'.mass (φ' · a z τ) τ) : avgOn C C' X W A φ ≤ avgOn C C' X W' A φ' :=
  Peeks.compare _ _ (α × Pub G) _ _ W W' _ _ (fun ω (a : α × Pub G) τ => φ ω a.1 a.2 τ)
    (fun ω (a : α × Pub G) τ => φ' ω a.1 a.2 τ) (stepReach G C C' X α A).1 fun a τ r => h a.1 a.2 τ r
omit g₀ in
theorem good_le {W W' : World (Peek.Ans (G := G)) (Omega G)} {E E' : Omega G → Log G → Prop} (h : ∀ z τ, Reach C C' X z τ → z.Good →
      W.mass (fun ω => ind (E ω τ)) τ ≤ W'.mass (fun ω => ind (E' ω τ)) τ) (g : α → ℝ≥0∞) :
    avgOn C C' X W A (fun ω a z τ => ind (z.Good ∧ E ω τ) * g a) ≤ avgOn C C' X W' A fun ω a z τ => ind (z.Good ∧ E' ω τ) * g a :=
  on_le_on A fun a z τ r => by
    rw [World.mass_mul_const, World.mass_mul_const]
    by_cases z0 : z.Good
    · simp only [z0, true_and]; exact mul_le_mul_left (h z τ r z0) _
    · simp [z0, World.mass_zero]
theorem off_drop (drop : StepDrop) (fake W) {N : Setting.Counts} (hN : N.Bound A) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    avgOn C C' X W A (fun ω a z τ => ind (z.Good ∧ Sound C C' fake ω τ) * g a) ≤
      avgOn C C' X W A (fun ω a z τ => ind (z.Good ∧ Sound C C' fake ω τ ∧ ¬ Drop C C' fake ω τ) * g a) + N.calls * .ofReal (14 * G.spare) := by
  refine le_trans ?_ (add_le_add le_rfl (drop G C C' X η g₀ fake W α A N hN))
  refine le_trans (mean_mono _ fun r _ => ?_) (mean_add ..).le
  dsimp only
  by_cases k : r.2.1.2.Good ∧ Sound C C' fake r.1 r.2.2
  · by_cases s : Drop C C' fake r.1 r.2.2
    · rw [ind_pos k, one_mul, ind_pos (⟨k.1, s⟩ : _ ∧ _)]; exact le_add_left (hg _)
    · rw [ind_pos k, ind_pos (⟨k.1, k.2, s⟩ : _ ∧ _ ∧ _)]; exact le_self_add
  · rw [ind_neg k, zero_mul]; exact zero_le
theorem swap_le (swap : StepSwap) (widen : StepWiden) (drop : StepDrop) {N : Setting.Counts} (hN : N.Bound A) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    avg C C' X false true A (fun ω a z τ => ind (z.Good ∧ Sound C C' false ω τ) * g a) ≤
      avg C C' X true true A (fun ω a z τ => ind (z.Good ∧ Sound C C' true ω τ) * g a) + 2 * (N.calls * .ofReal (14 * G.spare)) := by
  have less (W fake) : avgOn C C' X W A (fun ω a z τ => ind (z.Good ∧ Sound C C' fake ω τ ∧ ¬ Drop C C' fake ω τ) * g a) ≤
      avgOn C C' X W A fun ω a z τ => ind (z.Good ∧ Sound C C' fake ω τ) * g a := mean_mono _ fun _ _ => mul_le_mul_left (ind_mono fun k => ⟨k.1, k.2.1⟩) _
  rw [two_mul, ← add_assoc]
  refine (off_drop g₀ A drop false (world C C' false true) hN hg).trans (add_le_add ?_ le_rfl)
  refine (good_le A (fun z τ r k => (widen G C C' X η g₀ false z τ r k).le) g).trans ((less ..).trans ((good_le A (swap G C C' X η g₀) g).trans ?_))
  exact (off_drop g₀ A drop true _ hN hg).trans (add_le_add ((good_le A (fun z τ r k => (widen G C C' X η g₀ true z τ r k).ge) g).trans (less ..)) le_rfl)
theorem stuck_le (stuck : StepStuck) (opened : StepOpen) (blind : StepBlind) (fake : Bool) {N : Setting.Counts} (hN : N.Bound A) :
    avg C C' X fake true A (fun ω _ z τ => ind (z.Good ∧ Sound C C' fake ω τ ∧ Stuck C C' fake ω τ)) ≤ N.names * .ofReal η + N.names * .ofReal η := by
  refine le_trans ?_ (add_le_add (opened fake G C C' X η g₀ α A N hN) (blind fake G C C' X η g₀ α A N hN))
  rw [← avg_add]
  exact avg_mono A fun ω _ z τ r w => (ind_mono fun h => stuck G C C' X η g₀ fake z τ ω r h.1 w h.2.1 h.2.2).trans (ind_or_le ..)
end

theorem realizes_of (real : StepReal) (ideal : StepIdeal) (move : StepMove) (swap : StepSwap) (sound : StepSound) (stuck : StepStuck)
    (clash : StepClash) (early : StepEarly) (forged : StepForged) (lucky : StepLucky) (opened : StepOpen) (blind : StepBlind) (last : StepLast)
    (widen : StepWiden) (drop : StepDrop) :
    Realizes := by
  intro G C C' X η ok sub card prof pos α A N hN
  have g₀ : Given G C C' X η := ⟨ok, sub, card, prof, pos⟩
  refine (statDist_le_iff (by unfold Setting.bound Setting.spare; positivity)).2 (excess_le_of_means fun g hg => ?_)
  rw [ofReal_bound N pos, real G C C' X η g₀ α A g]
  let K (fake : Bool) (ω : Omega G) (z : Pub G) (τ : Log G) : Prop := z.Good ∧ Sound C C' fake ω τ ∧ ¬ Stuck C C' fake ω τ
  -- the chance of the bad events is the same before and after the move
  have whole (moved : Bool) : avg C C' X false moved A (fun ω _ z τ => ind (K false ω z τ) * 1) +
      avg C C' X false moved A (fun ω _ z τ => ind (¬ K false ω z τ)) = 1 := by
    rw [← avg_add]; simp only [mul_one, ind_add_ind_not, avg_const]
  have same : avg C C' X false false A (fun ω _ z τ => ind (¬ K false ω z τ)) = avg C C' X false true A fun ω _ z τ => ind (¬ K false ω z τ) := by
    have e := (whole false).trans (whole true).symm
    rw [move_eq g₀ A move false fun _ => 1] at e
    refine (ENNReal.add_right_inj ?_).1 e
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((le_self_add).trans (whole true).le)
  have bad : avg C C' X false true A (fun ω _ z τ => ind (¬ K false ω z τ)) ≤ 3 * (N.all G : ℝ≥0∞) ^ 2 / Fintype.card G.Dg +
      (N.calls / Fintype.card G.Mac + N.steps / Fintype.card G.Mac) + N.calls * .ofReal (14 * η) + N.names * .ofReal η +
      (N.names * .ofReal η + N.names * .ofReal η) := by
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add (add_le_add (clash G C C' X η g₀ α A N hN) (add_le_add (early G C C' X η g₀ α A N hN)
      (forged G C C' X η g₀ α A N hN))) (lucky G C C' X η g₀ α A N hN)) (last G C C' X η g₀ α A N hN)) (stuck_le g₀ A stuck opened blind false hN))
    simp only [← avg_add]
    refine avg_mono A fun ω _ z τ r w => ?_
    by_cases k : K false ω z τ
    · rw [ind_neg (not_not_intro k)]; exact zero_le
    rw [ind_pos k]
    by_cases c : z.clash
    · exact le_add_right (le_add_right (le_add_right (le_add_right (ind_pos c).ge)))
    by_cases e : z.early
    · exact le_add_right (le_add_right (le_add_right (le_add_left (le_add_right (ind_pos ⟨e, c⟩).ge))))
    by_cases f : z.forged
    · exact le_add_right (le_add_right (le_add_right (le_add_left (le_add_left (ind_pos ⟨f, c, e⟩).ge))))
    have z0 : z.Good := ⟨c, e, f⟩
    by_cases l : Lucky C C' false ω z
    · exact le_add_right (le_add_right (le_add_left (ind_pos ⟨z0, l⟩).ge))
    by_cases h : Has (LastHit C C' false ω) τ
    · exact le_add_right (le_add_left (ind_pos h).ge)
    have s := sound G C C' X η g₀ z τ ω r z0 w l h
    exact le_add_left (ind_pos ⟨z0, s, by_contra fun n => k ⟨z0, s, n⟩⟩).ge
  have one : avg C C' X false false A (fun _ a _ _ => g a) ≤ avg C C' X false false A (fun ω a z τ => ind (K false ω z τ) * g a) +
      avg C C' X false false A fun ω _ z τ => ind (¬ K false ω z τ) := by
    rw [← avg_add]
    refine avg_mono A fun ω a z τ _ _ => ?_
    by_cases k : K false ω z τ
    · rw [ind_pos k, one_mul]; exact le_self_add
    · rw [ind_pos k]; exact le_add_left (hg a)
  have two : avg C C' X false true A (fun ω a z τ => ind (K false ω z τ) * g a) ≤
      avg C C' X true true A (fun ω a z τ => ind (z.Good ∧ Sound C C' true ω τ) * g a) + 2 * (N.calls * .ofReal (14 * G.spare)) :=
    (avg_mono A fun ω a z τ _ _ => mul_le_mul_left (ind_mono fun k => ⟨k.1, k.2.1⟩) _).trans (swap_le g₀ A swap widen drop hN hg)
  have three : avg C C' X true true A (fun ω a z τ => ind (z.Good ∧ Sound C C' true ω τ) * g a) ≤
      avg C C' X true true A (fun ω a z τ => ind (K true ω z τ) * g a) +
        avg C C' X true true A fun ω _ z τ => ind (z.Good ∧ Sound C C' true ω τ ∧ Stuck C C' true ω τ) := by
    rw [← avg_add]
    refine avg_mono A fun ω a z τ _ _ => ?_
    by_cases k : z.Good ∧ Sound C C' true ω τ
    · by_cases s : Stuck C C' true ω τ
      · rw [ind_pos k, one_mul, ind_pos (⟨k.1, k.2, s⟩ : _ ∧ _ ∧ _)]; exact le_add_left (hg a)
      · rw [ind_pos k, ind_pos (show K true ω z τ from ⟨k.1, k.2, s⟩)]; exact le_self_add
    · rw [ind_neg k, zero_mul]; exact zero_le
  have four : avg C C' X true true A (fun ω a z τ => ind (K true ω z τ) * g a) ≤ mean ((func C C' X).law (simulated C C' X A)) g :=
    (move_eq g₀ A move true g).ge.trans ((avg_mono A fun ω a z τ _ _ => mul_le_mul_left (ind_mono fun k => ⟨k.1, k.2.1⟩) _).trans
      (ideal G C C' X η g₀ α A g))
  have five := stuck_le g₀ A stuck opened blind true hN
  refine one.trans ((add_le_add ((move_eq g₀ A move false g).le.trans (two.trans (add_le_add (three.trans (add_le_add four five)) le_rfl))) (same.le.trans bad)).trans_eq ?_)
  ring

end LargeTables.Engine
