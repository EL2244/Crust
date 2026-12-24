import ExactSeeds.Proof.OneFiner
/-! # What a strategy sees before the response is a function of a finer view -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (cAt)
open scoped BigOperators ENNReal

/-- At a place that passes, the low part lies in the passing range. -/
theorem lowPart_range (low : LowTest) {w : Vec 6 Fq} {e : Vec 6 ℤ} (he : ∀ k, |e k| ≤ 196) (h : AllPass (leakW w e))
    (k : Fin (6 * 256)) : 197 ≤ lowPart w e k ∧ lowPart w e k ≤ G - 197 :=
  ((low (w k) (e k) (he k)).2 (h k)).2.2.2

theorem abs_shiftW (H : Bytes → Out) {s : Pair} (mu : Bytes) (k2 : size s.2 ≤ 4) (a : Tops) (k : Fin (6 * 256)) :
    |shiftW H s mu a k| ≤ 196 := abs_scale_key _ k2 k

theorem gate_range (S : Setting) {n : ℤ} (h : 0 ≤ n ∧ n ≤ S.f * 1023) (m : Fin 1024) :
    0 ≤ (m.val : ℤ) + n ∧ (m.val : ℤ) + n ≤ (S.B : ℤ) := by
  have := m.2
  have e : (S.B : ℤ) = S.f * 1023 + 1023 := by simp only [Setting.B]; push_cast; ring
  omega

section Same
variable {S : Setting} {t : Vec 6 Fq} {c : Tops → Chal} {eW named : Tops → Vec 6 ℤ} {x x' : Draw} {m m' : Gate}

/-- Two draws with one finer view, at which all places of the low part pass, hint at the same places. -/
theorem few_of_finer (low : LowTest) (he : ∀ a k, |eW a k| ≤ 196) (hn : ∀ a k, 0 ≤ named a k ∧ named a k ≤ S.f * 1023)
    (h : finer (cuts S.B t c eW named) x m = finer (cuts S.B t c eW named) x' m') (p : AllPass (leakW x.2 (eW (tops x.2)))) :
    Few t (tops x.2) (c (tops x.2)) (lowPart x.2 (eW (tops x.2))) ↔
      Few t (tops x.2) (c (tops x.2)) (lowPart x'.2 (eW (tops x.2))) := by
  have p' : AllPass (leakW x'.2 (eW (tops x.2))) := leakW_of_finer h _ ▸ p
  have key (k : Fin (6 * 256)) : Hints (tops x.2 k) (scale (c (tops x.2)) (Common.low t) k) (lowPart x.2 (eW (tops x.2)) k) ↔
      Hints (tops x.2 k) (scale (c (tops x.2)) (Common.low t) k) (lowPart x'.2 (eW (tops x.2)) k) := by
    have s := sum_of_finer h k
    rcases mask_of_finer h k with q | ⟨-, q⟩
    · rw [q] at s
      simp only [lowPart, add_right_cancel s]
    · have r := lowPart_range low (he _) p k
      have r' := lowPart_range low (he _) p' k
      have g := gate_range S (hn (tops x.2) k) (m k)
      have g' := gate_range S (hn (tops x.2) k) (m' k)
      rw [mem_cuts] at q
      simp only [lowPart] at r r' ⊢
      exact hints_of_not_cut r.1 r.2 r'.1 r'.2 (by omega) (by omega) (by omega) (by omega) q
  simp only [Few, key]

/-- Two draws with one finer view are both good or both not. -/
theorem good_of_finer {eY : Tops → Vec 5 ℤ} (low : LowTest) (he : ∀ a k, |eW a k| ≤ 196)
    (hn : ∀ a k, 0 ≤ named a k ∧ named a k ≤ S.f * 1023)
    (h : finer (cuts S.B t c eW named) x m = finer (cuts S.B t c eW named) x' m') :
    Good S t c eW eY x ↔ Good S t c eW eY x' := by
  simp only [Good, ← tops_of_finer h, ← leakW_of_finer h, ← leakY_of_finer h]
  exact and_congr_right fun q => and_congr_right fun _ => few_of_finer low he hn h q.2

/-- Two draws with one finer view open alike under the gate, if the masks can show only under the summands of the view. -/
theorem opened_of_finer (h : finer (cuts S.B t c eW named) x m = finer (cuts S.B t c eW named) x' m') (clear : Bool)
    (n : Vec 6 ℤ) (hn : clear → n = named (tops x.2)) :
    opened S t (tops x.2) (c (tops x.2)) (lowPart x.2 (eW (tops x.2))) clear n m =
      opened S t (tops x.2) (c (tops x.2)) (lowPart x'.2 (eW (tops x.2))) clear n m' := by
  have hV : (fun k => lowPart x'.2 (eW (tops x.2)) k + (m' k).val + n k) =
      fun k => lowPart x.2 (eW (tops x.2)) k + (m k).val + n k := funext fun k => by
    have s := sum_of_finer h k
    simp only [lowPart]
    omega
  simp only [opened, hV]
  refine Prod.ext rfl ?_
  dsimp only
  split_ifs with q
  · refine congrArg some (funext fun k => ?_)
    split_ifs with d
    · rcases mask_of_finer h k with e | ⟨-, e⟩
      · rw [e]
      · have r : 197 ≤ lowPart x.2 (eW (tops x.2)) k + (m k).val + n k ∧
            lowPart x.2 (eW (tops x.2)) k + (m k).val + n k ≤ G - 197 + (S.B : ℤ) := by
          by_contra z
          exact q.2.1 (.inl ⟨k, z⟩)
        have u := cut_of_doubt (Int.natCast_nonneg S.B) r.1 r.2 (mem_filter.1 d).2
        rw [mem_cuts, ← hn q.1] at e
        simp only [lowPart] at u
        exact absurd ⟨by omega, by omega⟩ e
    · rfl
  · rfl
end Same

/-- What shows to the strategy, from the high bits, the leaks for each shift and the openings under the gate. -/
def shownFrom (S : Setting) (s : Pair) (σ : Strategy S.f) (c : Chal) (w1 : Tops) (lW : Vec 6 ℤ → Leak 6)
    (lY : Vec 5 ℤ → Leak 5) (gate : Option (Leak 5) → Vec 6 ℤ × Option Band) : Shown :=
  let lw := lW (scale ((σ.lieW w1).getD c) s.2)
  let o1 := if σ.lieW w1 = none ∧ S.σ.low.Clear lw then none else some lw
  let ly := lY (scale ((σ.lieY w1 o1).getD c) s.1)
  let o2 := if o1.isNone ∧ σ.lieY w1 o1 = none ∧ S.σ.ClearY ly then none else some ly
  (w1, o1, o2, if o1 = none then gate o2 else (0, none))

theorem shownOn_eq (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (σ : Strategy S.f) (x : Draw) (m : Gate) :
    shownOn H S A s mu σ x m = shownFrom S s σ (cAt H mu (tops x.2)) (tops x.2) (leakW x.2) (leakY x.1) fun o =>
      opened S (image A s) (tops x.2) (cAt H mu (tops x.2)) (lowPart x.2 (shiftW H s mu (tops x.2))) o.isNone
        (σ.named (tops x.2) o) m := rfl

/-- Two draws with one finer view show the same to the strategy. -/
theorem shownOn_of_finer {H : Bytes → Out} {S : Setting} {A : Mat} {s : Pair} {mu : Bytes} {σ : Strategy S.f} {x x' : Draw}
    {m m' : Gate} (h : finer (cuts S.B (image A s) (cAt H mu) (shiftW H s mu) fun a => σ.named a none) x m =
      finer (cuts S.B (image A s) (cAt H mu) (shiftW H s mu) fun a => σ.named a none) x' m') :
    shownOn H S A s mu σ x m = shownOn H S A s mu σ x' m' := by
  have eW : leakW x'.2 = leakW x.2 := funext fun e => (leakW_of_finer h e).symm
  have eY : leakY x'.1 = leakY x.1 := funext fun e => (leakY_of_finer h e).symm
  simp only [shownOn_eq, ← tops_of_finer h, eW, eY]
  refine congrArg (shownFrom S s σ _ _ _ _) (funext fun o => opened_of_finer h _ _ fun q => ?_)
  rw [Option.isNone_iff_eq_none.1 q]

theorem restWide_of (low : LowTest) : RestWide := by
  intro H S A s mu σ G k2 G1
  have h := (mean_wide A (card_cuts S.B (image A s) (cAt H mu) (shiftW H s mu) fun a => σ.named a none)
    (fun x m => ind (¬ (KeyGood H S A s mu x ∧ σ.Honest (tops x.2))) * G (shownOn H S A s mu σ x m) none)
    (fun x m => mul_le_one' (ind_le_one _) (G1 _ _)) fun x m x' m' e => by
      rw [shownOn_of_finer e, tops_of_finer e,
        ind_congr (not_congr (and_congr_left' (good_of_finer low (abs_shiftW H mu k2) (fun a => σ.range a none) e)))]).1
  simp only [mean_mul] at h
  exact h

theorem goodWide_of (low : LowTest) : GoodWide := by
  intro H S A s mu F k2 F1
  have h := (mean_wide A (card_cuts S.B (image A s) (cAt H mu) (shiftW H s mu) 0)
    (fun x _ => ind (KeyGood H S A s mu x) * F (tops x.2))
    (fun x m => mul_le_one' (ind_le_one _) (F1 _)) fun x m x' m' e => by
      rw [tops_of_finer e, ind_congr (good_of_finer low (abs_shiftW H mu k2)
        (fun a k => ⟨le_rfl, show (0 : ℤ) ≤ S.f * 1023 by positivity⟩) e)]).2
  simp only [mean_const] at h
  exact h
end ExactSeeds.Proof.One
