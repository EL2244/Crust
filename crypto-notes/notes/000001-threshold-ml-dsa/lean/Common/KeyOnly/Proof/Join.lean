import Common.KeyOnly.Proof.Strict
/-! # The steps for released signatures with a random oracle -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal
variable {F : Signer} {C : Caps} {X : Sparing F} {χ : PMF Pair} {excused : F.State → Bytes → High → Prop} (A : Forger F)
  {good : Key → Prop} {κ : ℝ}

theorem law_top (p : P Prop) : law p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
theorem fixed_false (g : Bytes → Out) : fixed (V := fun _ => Out) g (pure False) True = 0 :=
  (pure_true False).trans (ind_neg not_false)
theorem swapStrict {l : List Stage} (ok : ∀ s ∈ l, s.Ok) (close : CloseStrict C X excused good (chain l)) (hκ : 0 ≤ κ)
    (ratio : RatioLe (.ofReal κ) F.key (ideal χ)) {y : ℝ} (hy : 0 < y) (bound : κ * Pr (unarmed X χ A (netHost C X)) ≤ y) :
    Pr (strictWritten C excused A) ≤ chain l y + (F.key.toOuterMeasure {k | ¬ good k}).toReal := by
  obtain ⟨-, -, c, d, hc, hd, line, touch⟩ := tangent ok hy
  have h := Whole.lift (fun _ : Bytes => unif Out) _ _ (pure False) (pure False) _ _ fun g => by
    simpa only [fixed_false, add_zero] using fixed_swapStrict A g close ratio hc hd line
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero] at h
  simp only [← Ladder.law_eq_lazy] at h
  have bad := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one F.key {k | ¬ good k})
  have t1 := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (ENNReal.ofReal_ne_top (r := κ)))
    (law_top (unarmed X χ A (netHost C X)))
  have t2 := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top (r := d), bad⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, t2⟩) h
  rw [ENNReal.toReal_add t1 t2, ENNReal.toReal_add ENNReal.ofReal_ne_top bad, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hκ, ENNReal.toReal_ofReal hd] at h
  unfold Pr at *
  nlinarith [mul_le_mul_of_nonneg_left bound hc]
variable (C X χ)
def forgingStrict : P Prop := do
  let k ← sample (ideal χ); let a ← toNmaG C X A k.pub
  accepts call 55 k.pub.pk a.1 a.2
def clashingStrict : P Prop := do
  let k ← sample (ideal χ); let o ← call k.pub.pk.encode
  let r ← A.serve (sparseHostG C X k.pub) (X.start, [], [], fun _ => none)
  let l ← seen (points k.pub.pk (take 64 o) (r.1.1 :: r.2.2.1))
  pure (∃ a ∈ l, ∃ b ∈ l, take 64 a.2 = take 64 b.2 ∧ a.1 ≠ b.1)
theorem sharp_run (g : Bytes → Out) (k : Public) : ∀ r ∈ (fixed (V := fun _ => Out) g
    (A.serve (sparseHostG C X k) (X.start, [], [], fun _ => none))).support, Sharp g k.pk r.2.2 := by
  refine fixed_keeps g (sparseHostG C X k) (fun s => Sharp g k.pk s.2) (fun x s hs r hr => ?_) A _ fun _ h => absurd rfl h
  rcases x with x | c
  · rw [sparseHostG, fixed_map, fixed_read, PMF.pure_map, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
  · rw [sparseHostG, fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    refine fixed_keeps g (sparseG C X k.pk) (Sharp g k.pk) (fun y s hs r hr => ?_) _ _ hs r' hr'
    rcases y with ct | ⟨msg, p⟩
    · rw [sparseG, fixed_map, fixed_call, PMF.pure_map, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
    · rw [sparseG] at hr; split_ifs at hr
      · simp only [fixed_bind, fixed_digest (fixed_read g _), fixed_sample, fixed_looks, fixed_pure, PMF.pure_bind,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨z, -, f, -, rfl⟩ := hr; exact hs.step _ _ _
      · exact (PMF.mem_support_pure_iff ..).1 hr ▸ hs
theorem fixed_lean (g : Bytes → Out) : fixed (V := fun _ => Out) g (unarmed X χ A (sparseHostG C X)) True ≤
    1 * (fixed (V := fun _ => Out) g (forgingStrict C X χ A) True + fixed (V := fun _ => Out) g (clashingStrict C X χ A) True +
      fixed (V := fun _ => Out) g (looping χ) True) + 0 := by
  rw [one_mul, add_zero, fixed_unarmed, fixed_looping]
  simp only [forgingStrict, clashingStrict, toNmaG, fixed_bind, fixed_sample, fixed_map, fixed_accepts (fixed_call g),
    bind_true, pure_true, mean_map', fixed_call, fixed_seen, PMF.pure_bind, fixed_pure, List.mem_map, exists_exists_and_eq_and,
    ← mean_add]
  refine mean_mono _ fun k _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  exact (ind_mono fun w => or_assoc.2 (forwardStrict (sharp_run C X A g k.pub r hr) w.1 w.2)).trans
    ((ind_or_le ..).trans (by gcongr; exact ind_or_le ..))
theorem forgingStrict_eq : Pr (forgingStrict C X χ A) = World.rom.nma true χ 55 (toNmaG C X A) := by
  refine Eq.trans ?_ (Ladder.nma_eq (W := World.rom) true χ 55 (toNmaG C X A)).symm
  rw [← Ladder.rom_pr]
  refine Ladder.Same.pr ?_ _
  refine Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun a => ?_)
  exact Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun s => Ladder.Same.sample_pure _ _)
theorem lean_le : Pr (unarmed X χ A (sparseHostG C X)) ≤
    World.rom.nma true χ 55 (toNmaG C X A) + Pr (clashingStrict C X χ A) + 1 / 2 ^ 512 := by
  have h := Whole.lift (fun _ : Bytes => unif Out) _ _ _ _ _ _ (fixed_lean C X χ A)
  simp only [← Ladder.law_eq_lazy, one_mul, add_zero] at h
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨law_top _, law_top _⟩, law_top _⟩) h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨law_top _, law_top _⟩) (law_top _), ENNReal.toReal_add (law_top _) (law_top _)] at h
  rw [← forgingStrict_eq]
  exact h.trans (add_le_add_right (looping_le (χ := χ)) _)
end Common.KeyOnly
