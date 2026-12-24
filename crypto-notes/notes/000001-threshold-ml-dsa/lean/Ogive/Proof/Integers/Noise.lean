import Ogive.Proof.Integers.Lane
import Rime.Proof.Figures.SampBase
import Rime.Proof.Lemmas.Sampler.Joint
import Common.Ladder.Proof.Convolve
import Common.Tools.Mean
/-! # The noise of a score against independent lanes -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common Lanes
open scoped ENNReal
open Rime (B le unif_map_invol)
open Rime.Lemmas.Sampler hiding value
open Rime.Constants (unif_restrict unif_map_bij)
namespace Score
variable {W : ℕ} (T : Blk)

/-! ## Bits -/
section
variable {X X' : ℕ → Bool} {pos pos' : ℕ → ℕ} {k : ℕ}
theorem bits_congr (h : ∀ t < k, X (pos t) = X' (pos' t)) : bitsNat X pos k = bitsNat X' pos' k :=
  numL_congr (f := fun t => X (pos t)) (f' := fun t => X' (pos' t)) h
theorem bits_inj (h : bitsNat X pos k = bitsNat X' pos' k) (t : ℕ) (ht : t < k) : X (pos t) = X' (pos' t) :=
  have e (f : ℕ → Bool) : numL k f = numL k (extB fun i : Fin k => f i) := numL_congr fun t ht => by rw [extB_lt _ t ht]
  congrFun (numL_extB_inj k ((e fun t => X (pos t)).symm.trans (h.trans (e fun t => X' (pos' t))))) ⟨t, ht⟩
end
theorem le_inj {n : ℕ} : Injective (le (n := n)) := fun _ _ h =>
  finFunctionFinEquiv.injective (Fin.ext (by rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]; exact h))
/-- The 64 strings of a draw. -/
def strings (b : Fin W → B 8) (i : Fin 64) (x : Fin W) : Bool := (le (b x)).testBit i
theorem string_eq (b : Fin W → B 8) (i : Fin 64) : string b i = extB (strings b i) := rfl
theorem unif_strings : (unif (Fin W → B 8)).map strings = unif (Fin 64 → Fin W → Bool) := by
  refine unif_map_bij ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun b b' h => funext fun x => le_inj (Nat.eq_of_testBit_eq fun t => ?_), ?_⟩)
  · by_cases ht : t < 64
    · exact congrFun (congrFun h ⟨t, ht⟩) x
    · have l (d : B 8) : le d < 2 ^ t := (le_lt d).trans_le (le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (i := 64) two_pos (by omega)))
      rw [Nat.testBit_lt_two_pow (l _), Nat.testBit_lt_two_pow (l _)]
  · simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [show 256 ^ 8 = 2 ^ 64 by norm_num, ← pow_mul, ← pow_mul, mul_comm]

/-! ## Lane 0 of a string -/
/-- Adds the second and the third pool to the first. -/
def fold (ω : Fin W → Bool) (x : Fin W) : Bool := if 180 ≤ x.val ∧ x.val < 240 then (ω x ^^ extB ω (x + 60)) ^^ extB ω (x + 123) else ω x
theorem fold_out (ω : Fin W → Bool) {x : ℕ} (h : ¬ (180 ≤ x ∧ x < 240)) : extB (fold ω) x = extB ω x := by
  unfold extB; split_ifs <;> simp [fold, h]
theorem fold_fold : Involutive (fold (W := W)) := fun ω => funext fun x => by
  by_cases h : 180 ≤ x.val ∧ x.val < 240
  · rw [fold, if_pos h, fold_out ω (by omega), fold_out ω (by omega), fold, if_pos h]
    cases ω x <;> cases extB ω (x + 60) <;> cases extB ω (x + 123) <;> rfl
  · rw [fold, if_neg h, fold, if_neg h]
/-- The places of the bits that lane 0 reads. -/
def place (r : ℕ) : ℕ := if r < 45 then 4 * r else if r < 105 then 135 + r else 4 * r - 51
def pick (h : 369 + 4 * T.m.sum ≤ W) (r : Fin (105 + T.m.sum)) : Fin W := ⟨place r, by unfold place; split_ifs <;> omega⟩
theorem pick_inj (h : 369 + 4 * T.m.sum ≤ W) : Injective (pick T h) := fun a b e => Fin.ext (by
  have : place a = place b := congrArg Fin.val e
  unfold place at this; split_ifs at this <;> omega)
def inputs (f : Fin (105 + T.m.sum) → Bool) : Fin 256 × Bool × Fin (2 ^ 96) × (Fin T.m.sum → Bool) :=
  (⟨bitsNat (extB f) id 8, bitsNat_lt ..⟩, extB f 8,
    ⟨bitsNat (extB f) (9 + ·) 36 * 2 ^ 60 + bitsNat (extB f) (45 + ·) 60, u_lt _ _ (bitsNat_lt ..) (bitsNat_lt ..)⟩, fun r => extB f (105 + r))
theorem split_inj {a b a' b' : ℕ} (l : b < 2 ^ 60) (l' : b' < 2 ^ 60) (h : a * 2 ^ 60 + b = a' * 2 ^ 60 + b') : a = a' ∧ b = b' := by omega
theorem inputs_bij : Bijective (inputs T) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun f f' h => funext fun r => ?_, ?_⟩
  · have h1 : ∀ t < 8, extB f t = extB f' t := bits_inj (pos := id) (pos' := id) (congrArg (·.1.val) h)
    have h2 : extB f 8 = extB f' 8 := congrArg (·.2.1) h
    have s := split_inj (bitsNat_lt (extB f) (45 + ·) 60) (bitsNat_lt (extB f') (45 + ·) 60) (congrArg (·.2.2.1.val) h)
    have h3 : ∀ t < 36, extB f (9 + t) = extB f' (9 + t) := bits_inj (pos := (9 + ·)) (pos' := (9 + ·)) s.1
    have h4 : ∀ t < 60, extB f (45 + t) = extB f' (45 + t) := bits_inj s.2
    clear s
    have h5 (t : Fin T.m.sum) : extB f (105 + t) = extB f' (105 + t) := congrArg (·.2.2.2 t) h
    rw [← extB_fin f, ← extB_fin f']
    rcases (by omega : r.val < 8 ∨ r.val = 8 ∨ 9 ≤ r.val ∧ r.val < 45 ∨ 45 ≤ r.val ∧ r.val < 105 ∨ 105 ≤ r.val) with c | c | c | c | c
    · exact h1 r c
    · rwa [c]
    · simpa only [Nat.add_sub_cancel' c.1] using h3 (r - 9) (by omega)
    · simpa only [Nat.add_sub_cancel' c.1] using h4 (r - 45) (by omega)
    · simpa only [Nat.add_sub_cancel' c] using h5 ⟨r - 105, by omega⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    ring
theorem lane_law (h : 369 + 4 * T.m.sum ≤ W) : (unif (Fin W → Bool)).map (fun ω => value 4 T (extB ω) 0) = lane T := by
  suffices e : (fun ω => value 4 T (extB ω) 0) = (fun ω => val1 T ω.1 ω.2.1 ω.2.2.1 (extB ω.2.2.2)) ∘ inputs T ∘ (· ∘ pick T h) ∘ fold by
    rw [e, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, unif_map_invol fold_fold, unif_restrict (pick_inj T h), unif_map_bij (inputs_bij T)]; rfl
  funext ω
  set f := extB (fold ω ∘ pick T h) with hf
  have e (r) (hr : r < 105 + T.m.sum) : f r = extB (fold ω) (place r) := (extB_lt _ _ hr).trans (extB_fin (fold ω) (pick T h ⟨r, hr⟩)).symm
  have out (r x) (hr : r < 105 + T.m.sum) (c : r < 45 ∨ 105 ≤ r) (hx : x = place r) : extB ω x = f r := by
    rw [e r hr, hx, fold_out]; unfold place; split_ifs <;> omega
  have h3 (t) (ht : t < 60) : ((extB ω (45 * 4 + t) ^^ extB ω (45 * 4 + 60 + 0 + t)) ^^ extB ω (46 * 4 + 119 + 2 * 0 + t)) = f (45 + t) := by
    rw [e _ (by omega), show place (45 + t) = 180 + t by unfold place; split_ifs <;> omega, extB_lt (fold ω) _ (by omega), fold,
      if_pos (by dsimp only; omega), ← extB_fin ω,
      show 45 * 4 + 60 + 0 + t = 180 + t + 60 by omega, show 46 * 4 + 119 + 2 * 0 + t = 180 + t + 123 by omega]
  change _ = val1 T (bitsNat f id 8) (f 8) (bitsNat f (9 + ·) 36 * 2 ^ 60 + bitsNat f (45 + ·) 60) (extB fun r : Fin T.m.sum => f (105 + r))
  rw [value, val1, div_split (bitsNat_lt ..), mod_split (bitsNat_lt ..), out 8 (8 * 4 + 0) (by omega) (by omega) rfl,
    show idx 4 (extB ω) 0 = bitsNat f id 8 from bits_congr fun t ht => out t _ (by omega) (by omega) (by unfold place; split_ifs <;> omega),
    show hi 4 (extB ω) 0 = bitsNat f (9 + ·) 36 from bits_congr fun t ht => out _ _ (by omega) (by omega) (by unfold place; split_ifs <;> omega),
    show lo 4 (extB ω) 0 = bitsNat f (45 + ·) 60 from bits_congr h3, ladSum_congr T.m fun r hr =>
      (out (105 + r) _ (by omega) (by omega) (by unfold place; split_ifs <;> omega)).trans (extB_lt (fun r : Fin T.m.sum => f (105 + r)) r hr).symm]

/-! ## Ties -/
def flip (h : Fin 144 → Bool) (ω : Fin W → Bool) (x : Fin W) : Bool := if 36 ≤ x.val then ω x ^^ extB h (x - 36) else ω x
theorem flip_flip (h : Fin 144 → Bool) : Involutive (flip (W := W) h) := fun ω => funext fun x => by
  unfold flip; split_ifs <;> simp
theorem all_tie (hW : 180 ≤ W) : mean (unif (Fin W → Bool)) (fun ω => ind (∀ p < 4, Tied 4 T (extB ω) p)) ≤ 1 / 2 ^ 144 := by
  have e (h) := mean_unif_equiv (flip_flip (W := W) h).toPerm fun ω => ind (∀ p < 4, Tied 4 T (extB ω) p)
  rw [← mean_const (unif (Fin 144 → Bool)) (mean _ _), ← funext e, mean_comm]
  refine mean_le _ fun ω _ => (mean_unif_set {h | ∀ p < 4, Tied 4 T (extB (flip h ω)) p} 1 (Set.encard_le_one_iff.2 fun h h' t t' => ?_)).trans ?_
  · funext j
    have i (h) : idx 4 (extB (flip h ω)) (j % 4) = idx 4 (extB ω) (j % 4) := bits_congr fun t ht => by
      rw [extB_lt _ _ (by omega), extB_lt _ _ (by omega), flip, if_neg (by dsimp only; omega)]
    have a := t (j % 4) (by omega)
    have b := t' (j % 4) (by omega)
    rw [Tied, i] at a b
    have c := bits_inj (Nat.cast_injective (a.trans b.symm)) (j / 4) (by omega)
    rw [extB_lt _ _ (by omega), extB_lt _ _ (by omega), flip, flip, if_pos (by dsimp only; omega), if_pos (by dsimp only; omega)] at c
    simpa only [show 9 * 4 + j.val % 4 + 4 * (j.val / 4) - 36 = j by omega, extB_fin, Bool.xor_right_inj] using c
  · simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, le_refl]
theorem draw_none (hW : words (4 * 1) T = W) (h : 180 ≤ W) : mean (unif (Fin (words (4 * 1) T) → B 8)) (fun b => ind (draw T 1 b = none)) ≤ 1 / 2 ^ 138 := by
  subst hW
  calc _ ≤ mean (unif _) fun b => ind (∃ i ∈ (univ : Finset (Fin 64)), ∀ p < 4, Tied 4 T (extB (strings b i)) p) := mean_ind_mono _ fun b _ e => by
        unfold draw at e
        split_ifs at e with c
        obtain ⟨i, hi, c⟩ := c
        have := eq_of_subset_of_card_le (filter_subset _ (range (4 * 1))) (by simpa using c)
        exact ⟨⟨i, hi⟩, mem_univ _, fun p hp => (mem_filter.1 (this.ge (mem_range.2 hp))).2⟩
    _ ≤ ∑ _i : Fin 64, 1 / 2 ^ 144 := (mean_ind_exists_le ..).trans (sum_le_sum fun i _ => by
        rw [← mean_map _ strings fun s => ind (∀ p < 4, Tied 4 T (extB (s i)) p), unif_strings, unif_pi, mean_each_update _ i]
        simpa only [update_self, mean_const] using all_tie T h)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, show (2 : ℝ≥0∞) ^ 144 = (64 : ℕ) * 2 ^ 138 by norm_num, one_div, one_div,
          ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-! ## Both pad values and the dither -/
theorem pad_law (h : 369 + 4 * T.m.sum ≤ W) (φ : ℤ → ℝ≥0∞) :
    mean (unif (Fin 4 → Fin W → Bool)) (fun s => φ (joined fun i => value 4 T (extB (s i)) 0)) = mean (padOf (lane T)) φ := by
  rw [← lane_law T h, padOf, Ladder.each_map, mean_map', mean_map, unif_pi]
theorem two_blocks {S : Type} [Fintype S] [Nonempty S] (ψ : (Fin 4 → S) → (Fin 4 → S) → ℝ≥0∞) :
    mean (unif (Fin 64 → S)) (fun s => ψ (fun i => s ⟨i, by omega⟩) fun i => s ⟨i + 4, by omega⟩) =
      mean (unif (Fin 4 → S)) fun y => mean (unif (Fin 4 → S)) fun x => ψ x y := by
  let e : Fin 4 ⊕ Fin 4 → Fin 64 := Sum.elim (fun i => ⟨i + 4, by omega⟩) fun i => ⟨i, by omega⟩
  have he : Injective e := by decide
  rw [← mean_unif_prod fun z : (Fin 4 → S) × (Fin 4 → S) => ψ z.2 z.1, ← mean_unif_congr (Equiv.sumArrowEquivProdArrow ..), ← unif_restrict he, mean_map]
  rfl
theorem unif_word : (unif (B 8)).map (fun d => (⟨le d, (le_lt d).trans_eq (by norm_num)⟩ : Fin (2 ^ 64))) = unif _ :=
  unif_map_bij ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => le_inj (congrArg Fin.val h), by
    simp only [Fintype.card_fun, Fintype.card_fin]; norm_num⟩)
end Score
open Score

theorem noiseLe : NoiseLe := by
  have hW : 369 + 4 * padTable.m.sum ≤ words (4 * 1) padTable := le_of_eq (by unfold words; ring)
  refine ⟨?_, fun ξ => ?_⟩
  · rw [← mean_ind_eq, noiseLaw, mean_map', mean_unif_prod]
    simpa only [uncurry, noise, Option.map_eq_none_iff, mean_const] using draw_none padTable rfl (by omega)
  · let v (ω : Fin (words (4 * 1) padTable) → Bool) := value 4 padTable (extB ω) 0
    rw [← mean_ind_eq, ← mean_ind_eq, noiseLaw, mean_map', mean_unif_prod, mean_comm, freeNoise, ← unif_word]
    simp only [mean_bind', mean_pure', mean_map, ← pad_law padTable hW]
    refine mean_mono _ fun d _ => ?_
    rw [← two_blocks fun x y => ind ((joined fun i => v (x i), joined fun i => v (y i), le d) = ξ), ← unif_strings, mean_map]
    refine mean_ind_mono _ fun b _ e => ?_
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold draw at hx
    split_ifs at hx
    obtain rfl := Option.some_injective _ hx
    rfl
end Ogive.Ints
