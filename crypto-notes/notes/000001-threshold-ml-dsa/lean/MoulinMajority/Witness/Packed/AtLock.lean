import MoulinMajority.Witness.Packed.PassK
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {g : Oracles} {z : Play five} {key : KeyInfo}

def s0 : Party five := ⟨0, by decide⟩
def s1 : Party five := ⟨1, by decide⟩
def s2 : Party five := ⟨2, by decide⟩
def s3 : Party five := ⟨3, by decide⟩

abbrev vK (key : KeyInfo) (L : ℕ) (T : Table five) (δ : Row → ℕ → Pair) : ℕ → View five := vw (tk key) (hubK (tk key) L) T δ
abbrev cK (key : KeyInfo) (L : ℕ) : Party five → ℕ := numberedC (tk key) L
abbrev κK (key : KeyInfo) (L : ℕ) (T : Table five) (δ : Row → ℕ → Pair) : PrepResult five :=
  ended (tk key) (DK (tk key) (vK key L T δ) 18).reply

structure AtLock (g : Oracles) (key : KeyInfo) (z : Play five) (T : Table five) (δ : Row → ℕ → Pair)
    (y₀ y z' : Play five) (x : Move five) : Prop where
  dith : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support
  goes : Goes (tk key) (γOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)) 17
  true : TrueUpTo (tk key) (γOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ))
    (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)) 17
  path₀ : ∃ xs, Witness.Path Task.plan g z xs y₀
  step : Witness.Path Task.plan g y₀ [x] y
  path₁ : ∃ ys, Witness.Path Task.plan g y ys z'
  half₀ : HalfK (tk key) T δ (vK key z.1.runs.length T δ) (cK key z.1.runs.length) 17 ∅ y₀.1
  half₁ : HalfK (tk key) T δ (vK key z.1.runs.length T δ) (cK key z.1.runs.length) 17 {s0} y.1
  half₂ : HalfK (tk key) T δ (vK key z.1.runs.length T δ) (cK key z.1.runs.length) 17 three z'.1
  passed₀ : y₀.1.committed = z.1.committed
  passed₁ : y.1.committed = passedAfter z.1.committed (ridK (tk key) (vK key z.1.runs.length T δ))
  length : z'.1.runs.length = z.1.runs.length + 4 ∧ y.1.runs.length = z.1.runs.length + 4 ∧
    y₀.1.runs.length = z.1.runs.length + 4
  keep : ∀ i < z.1.runs.length, y₀.1.runs[i]? = z.1.runs[i]? ∧ y.1.runs[i]? = z.1.runs[i]? ∧ z'.1.runs[i]? = z.1.runs[i]?
  state : z'.2 = (enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three
    (passedAfter z.1.committed (ridK (tk key) (vK key z.1.runs.length T δ))) 17
    (fun _ => κK key z.1.runs.length T δ) [s0, s1, s2] z.2.1, z.2.2)
  lucky : ¬ Unlucky (tk key) (values (tk key) (pointsOf (tk key)
    (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ))))
  coin : ∀ e < roots (tk key), ∀ s < (tk key).slots, values (tk key) (pointsOf (tk key)
    (oOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ))) false
    ((tk key).slots * (rest (tk key) false + e) + s) = ctgt (tk key) e s

theorem mem_three {j : Party five} : j ∈ three ↔ j.val < 3 := by simp [three]
theorem hon_five {key : KeyInfo} (h : key.committee = 0) {j : Party five} : j ∈ Witness.hon (tk key) ↔ j.val ≠ 4 := by
  rw [hon_tp h, mem_sdiff, mem_C]; simp

theorem at_lock (hk : KeyFive g five z key) : ∃ T δ y₀ y z' x, AtLock g key z T δ y₀ y z' x := by
  have hhome : key.committee = 0 := hk.2.1
  obtain ⟨T, δ, ys, w₂, hδ, hg, htrue, hT, hA, hp, hw₂, hlen, hpass, hkeep⟩ := early_five hk
  have ht : Ok (tk key) := tp_pack hhome
  have hcalm := calmK ht (hubK_ok (tk key) z.1.runs.length) (T := T) (δ := δ) hg
  have hv := viewK_honest (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)
  have hci := numberedC_inj (tk key) z.1.runs.length
  have hf : ∀ j ∈ three, Witness.after (tk key) j (LK (vK key z.1.runs.length T δ) 18) = .done (κK key z.1.runs.length T δ) := by
    intro j hj
    rw [after_lock ht (hubK_ok _ _) hg j, tk_keepers hhome, if_pos hj]
  have he : ∀ P (j : Party five), (entryAtK (tk key) T δ (vK key z.1.runs.length T δ) P 17 j (κK key z.1.runs.length T δ)).transcript.task =
      .batch three key 4 := fun P j => (entryAtK_t P 17 j _).trans (tk_after hhome)
  have hon : ∀ j : Party five, j.val ≠ 4 → j ∈ Witness.hon (tk key) := fun j h => (hon_five hhome).2 h
  obtain ⟨said, hs⟩ := enter_batch g (entryAtK (tk key) T δ (vK key z.1.runs.length T δ) w₂.committed 17 s0
    (κK key z.1.runs.length T δ)) three key 4 (he _ _) z.2.1
  obtain ⟨w₂', hst, hw₂', hlen', hpass', -, hkeep'⟩ := step_passK g (tk key) T δ (vK key z.1.runs.length T δ) z.2 hv
    (cK key z.1.runs.length) hci (N := 18) (n := 17) (by omega) hcalm hw₂ (hon s0 (by decide)) (notMem_empty _)
    (fun h => absurd h (by omega)) (hf s0 (by decide)) _ hs
  have hp₁ := Path.single g (pins five Task.plan (later five g) false World.ideal 0 T δ _ _ hδ hst)
  obtain ⟨xs, w₃, hp₂, hw₃, hlen₃, hpass₃, -, -, hkeep₃⟩ := round_passK g (tk key) T δ (vK key z.1.runs.length T δ) pins hδ hv
    (cK key z.1.runs.length) hci (N := 18) (n := 17) (by omega) hcalm (fun _ => κK key z.1.runs.length T δ) z.2.2 [s1, s2] {s0}
    w₂' _ _ (by decide) (fun j hj => ⟨hon j (by simp [s1, s2] at hj; rcases hj with rfl | rfl <;> decide),
      by simp [s0, s1, s2] at hj ⊢; rcases hj with rfl | rfl <;> decide⟩) hw₂'
    (fun h => absurd h (by omega)) (fun j hj => hf j (by simp [s1, s2] at hj; rcases hj with rfl | rfl <;> decide))
    (enters_allK g (tk key) T δ _ key three w₂'.committed 17 _ [s1, s2] (fun j _ => he _ j) _)
  have hP : w₂'.committed = passedAfter z.1.committed (ridK (tk key) (vK key z.1.runs.length T δ)) := by rw [hpass', hpass]
  refine ⟨T, δ, (w₂, z.2), (w₂', (_, z.2.2)), (w₃, (_, z.2.2)), _, AtLock.mk hδ hg htrue ⟨ys, hp⟩ hp₁ ⟨xs, hp₂⟩ hw₂
    (by simpa using hw₂') ?_ hpass hP ⟨by rw [hlen₃, hlen', hlen], by rw [hlen', hlen], hlen⟩ (fun i hi => ?_) ?_ hT hA⟩
  · have e : ({s0} ∪ [s1, s2].toFinset : Finset (Party five)) = three := by decide
    rw [← e]; exact hw₃
  · have hne : ∀ j ∈ Witness.hon (tk key), i ≠ cK key z.1.runs.length j := fun j _ h => by simp [numberedC] at h; omega
    refine ⟨hkeep i hi, (hkeep' i (hne s0 (hon s0 (by decide)))).trans (hkeep i hi), ?_⟩
    rw [hkeep₃ i fun j hj => hne j (hon j (by simp [s1, s2] at hj; rcases hj with rfl | rfl <;> decide)),
      hkeep' i (hne s0 (hon s0 (by decide))), hkeep i hi]
  · simp only [enterAllK, hP, hpass, entryAtK_idem]
    rfl
end MoulinMajority.Packed.Wit
