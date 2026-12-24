import Ml87.Glaze.Centred.Game.Statement.Fixed
import Ml87.Glaze.Centred.Game.Proof.Fixed.Lanes
import Ml87.Glaze.Rime.Mldsa87.Proof.Figures.Samp
-- A copy of `Glaze.Centred.Game.Proof.Fixed.One` at the constants of ML-DSA-87.
/-! # One try of Sample1 on uniform words -/
noncomputable section
namespace Glaze.Game.Fixed.Third
open Finset Classical Function Rime.Lemmas Rime.Lemmas.Sampler Rime.Constants
open scoped ENNReal
variable {B : Blk}

/-- The place, in a string of Rime's sampler, of bit `p` of a string of Sample1. -/
def spread (p : ℕ) : ℕ :=
  if p < 180 then 44 * (p / 4) + p % 4 else if p < 303 then p + 1800 else if p < 369 then p + 1840 else 2289 + 20 * ((p - 369) / 4) + (p - 369) % 4
theorem spread_inj : spread.Injective := fun a b h => by
  unfold spread at h
  split_ifs at h <;> omega
theorem lane_of {X X' : ℕ → Bool} (h : ∀ p < 369 + 4 * B.m.sum, X p = X' (spread p)) {g : ℕ} (hg : g < 4) :
    Spec.lane B X g = Sampler.value X' B B g := by
  have at' (p q : ℕ) (hp : p < 369) (e : spread p = q) : X p = X' q := by rw [h p (by omega), e]
  have bits (pos pos' : ℕ → ℕ) (n : ℕ) (e : ∀ t < n, pos t < 369 ∧ spread (pos t) = pos' t) : bitsNat X pos n = bitsNat X' pos' n :=
    congrArg List.sum (List.map_congr_left fun t ht => by
      have := e t (List.mem_range.1 ht); rw [at' _ _ this.1 this.2])
  have i : bitsNat X (g + 4 * ·) 8 = idxOf X' g := bits _ _ _ fun t ht => ⟨by omega, by unfold spread; split_ifs <;> omega⟩
  have u : bitsNat X (36 + g + 4 * ·) 36 = hiOf X' g := bits _ _ _ fun t ht => ⟨by omega, by unfold spread; split_ifs <;> omega⟩
  have l : bitsNat (fun r => (X (180 + r) ^^ X (240 + g + r)) ^^ X (303 + 2 * g + r)) id 60 = loOf X' g :=
    congrArg List.sum (List.map_congr_left fun t ht => by
      have := List.mem_range.1 ht
      simp only [id, at' (180 + t) (1980 + t) (by omega) (by unfold spread; split_ifs <;> omega),
        at' (240 + g + t) (2040 + g + t) (by omega) (by unfold spread; split_ifs <;> omega),
        at' (303 + 2 * g + t) (2143 + 2 * g + t) (by omega) (by unfold spread; split_ifs <;> omega)])
  have s : X (32 + g) = X' (352 + g) := at' _ _ (by omega) (by unfold spread; split_ifs <;> omega)
  have d : ladSum B.m (fun r => X (369 + g + 4 * r)) = ladSum B.m (ladBit X' B.m.sum g) := ladSum_congr _ fun r hr => by
    rw [h _ (by omega), ladBit, if_pos (by omega)]
    exact congrArg _ (by unfold spread; split_ifs <;> omega)
  simp only [Sampler.value, Spec.lane, ite_self, i, u, l, s, d]
  cases X' (352 + g) <;> rfl

def planes (W : ℕ) (w : Fin W → Word 64) (z : Fin 64 × Fin W) : Bool := (w z.2).val.testBit z.1
theorem planes_bij (W : ℕ) : Bijective (planes W) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x x' h => funext fun j => Fin.ext (Nat.eq_of_testBit_eq fun t => ?_), ?_⟩
  · by_cases ht : t < 64
    · exact congrFun h (⟨t, ht⟩, j)
    · have l (x : Word 64) : x.val < 2 ^ t := x.2.trans_le (Nat.pow_le_pow_right two_pos (by omega))
      rw [Nat.testBit_lt_two_pow (l _), Nat.testBit_lt_two_pow (l _)]
  · simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod, pow_mul]

def pick (a : ℕ → ℕ → ℤ × Bool) : Option (Fin 256 → ℤ) := if ∃ i < 64, ∀ g < 4, (a i g).2 then none else some fun c => (a (c % 64) (c / 64)).1
theorem pick_congr {a b : ℕ → ℕ → ℤ × Bool} (h : ∀ i < 64, ∀ g < 4, a i g = b i g) : pick a = pick b := by
  have e : (∃ i < 64, ∀ g < 4, (a i g).2) ↔ ∃ i < 64, ∀ g < 4, (b i g).2 :=
    exists_congr fun i => and_congr_right fun hi => forall₂_congr fun g hg => by rw [h i hi g hg]
  by_cases c : ∃ i < 64, ∀ g < 4, (b i g).2
  · rw [pick, pick, if_pos c, if_pos (e.2 c)]
  · rw [pick, pick, if_neg c, if_neg (mt e.1 c)]
    exact congrArg some (funext fun c => by rw [h _ (Nat.mod_lt _ (by norm_num)) _ (by omega)])
/-- One try on strings of Rime's sampler. -/
def one (B : Blk) (ω : Fin 64 → Fin (strBits B B) → Bool) : Option (Fin 256 → ℤ) := pick fun i => Sampler.value (strs ω i) B B
theorem one_law (v : ℕ × ℕ) : (Common.unif _).map (Spec.tryOne v) = (Common.unif _).map (one (blk v.1 v.2)) := by
  set B := blk v.1 v.2
  let W := 369 + 4 * (ladder v.1 v.2).sum
  have lt (p : Fin W) : spread p < strBits B B := by
    have : p.val < 369 + 4 * B.m.sum := p.isLt
    unfold spread strBits; split_ifs <;> omega
  let e (z : Fin 64 × Fin W) : Fin 64 × Fin (strBits B B) := (z.1, ⟨_, lt z.2⟩)
  have he : Injective e := fun a b h => Prod.ext (congrArg (·.1) h) (Fin.ext (spread_inj (congrArg (·.2.val) h)))
  let ext (ω : Fin 64 × Fin W → Bool) (i p : ℕ) : Bool := if h : i < 64 ∧ p < W then ω (⟨i, h.1⟩, ⟨p, h.2⟩) else false
  let f (ω : Fin 64 × Fin W → Bool) := pick fun i => Spec.lane B (ext ω i)
  have u : (Common.unif (Fin 64 → Fin (strBits B B) → Bool)).map (fun ω => uncurry ω ∘ e) = (Common.unif _).map (planes W) := by
    rw [unif_map_bij (planes_bij W), ← unif_restrict he, ← Common.unif_map_equiv (Equiv.curry _ _ _).symm, PMF.map_comp]; rfl
  have a : one B = f ∘ fun ω => uncurry ω ∘ e := funext fun ω => pick_congr fun i hi g hg => (lane_of (fun p hp => by
    simp only [strs, dif_pos hi, extB, dif_pos (lt ⟨p, hp⟩)]; exact dif_pos (And.intro hi hp)) hg).symm
  have b : Spec.tryOne v = f ∘ planes W := funext fun w => pick_congr fun i hi g _ => congrArg (Spec.lane B · g) (funext fun p => by
    simp only [ext, hi, true_and, planes]; rfl)
  rw [a, b, ← PMF.map_comp, ← PMF.map_comp, u]

variable (B)
theorem one_none : (Common.unif _).map (one B) none ≤ .ofReal Rime.Mldsa87.Constants.voidCap := by
  refine (map_le_count _ _ (fun ω => ∃ i : Fin 64, ∀ g < 4, (Sampler.value (extB (ω i)) B B g).2 = true) fun ω z => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨i, hi, t⟩ : ∃ i < 64, ∀ g < 4, (Sampler.value (strs ω i) B B g).2 := by_contra fun c => by rw [one, pick, if_neg c] at z; cases z
    exact ⟨⟨i, hi⟩, by simpa [strs, hi] using t⟩
  have c : #{ω : Fin 64 → Fin (strBits B B) → Bool | ∃ i : Fin 64, ∀ g < 4, (Sampler.value (extB (ω i)) B B g).2 = true} ≤ _ :=
    (card_le_card (t := univ.biUnion fun i : Fin 64 => univ.filter fun ω => ∀ g < 4, (Sampler.value (extB (ω i)) B B g).2 = true)
      fun ω hω => by simpa using hω).trans card_biUnion_le
  rw [sum_congr rfl fun i _ => card_one_coord B B i fun v => ∀ g < 4, (Sampler.value (extB v) B B g).2 = true, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at c
  have t := four_tie B
  rw [Hop.card_strings]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.2 c) (by positivity)).trans ?_
  generalize #{ω : Fin (strBits B B) → Bool | ∀ g < 4, (Sampler.value (extB ω) B B g).2 = true} = q at t
  calc _ = 64 * ((q : ℝ) / 2 ^ strBits B B) := by rw [mul_comm 64 (strBits B B), pow_mul]; push_cast; field_simp
    _ ≤ 64 * (1 / 2 ^ 144) := by gcongr
    _ ≤ _ := by unfold Rime.Mldsa87.Constants.voidCap; norm_num
theorem reindex (f : ℕ → ℝ) : ∏ c : Fin 256, f c = ∏ i : Fin 64, ∏ g ∈ range 4, f (64 * g + i) := by
  simp only [prod_range]
  rw [prod_comm, ← Fintype.prod_prod_type', ← (finProdFinEquiv (m := 4) (n := 64)).prod_comp]
  exact prod_congr rfl fun z _ => congrArg f (by rw [finProdFinEquiv_apply_val, add_comm])
def Good (x : ℕ → ℤ) (v : Fin (strBits B B) → Bool) : Prop :=
  (∀ g < 4, (Sampler.value (extB v) B B g).1 = x g) ∧ ∃ g < 4, (Sampler.value (extB v) B B g).2 = false
theorem good_le (x : ℕ → ℤ) : (#{v | Good B x v} : ℝ) / 2 ^ strBits B B ≤ ∏ g ∈ range 4, PV B (x g) :=
  le_trans (le_of_eq (congrArg (fun n : ℕ => (n : ℝ) / 2 ^ strBits B B) (congrArg card (Finset.ext fun v => by
    exact (@mem_filter _ _ (_) _ _).trans (@mem_filter _ _ (_) _ _).symm)))) (four_le B x)
theorem strings_le (x : ℕ → ℤ) : (#{ω : Fin 64 → Fin (strBits B B) → Bool | ω ∈ Fintype.piFinset fun i : Fin 64 =>
    ({v | Good B (fun g => x (64 * g + i)) v} : Finset _)} : ℝ) / Fintype.card (Fin 64 → Fin (strBits B B) → Bool) ≤ ∏ c : Fin 256, PV B (x c) := by
  rw [filter_mem_eq_inter, univ_inter, Fintype.card_piFinset, reindex fun c => PV B (x c), Hop.card_strings, Nat.cast_pow, mul_comm, pow_mul,
    ← Fin.prod_const, Nat.cast_prod, ← prod_div_distrib, Nat.cast_ofNat]
  exact prod_le_prod₀ (fun _ _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) fun i _ => good_le B _
theorem one_some (y : Fin 256 → ℤ) : (Common.unif _).map (one B) (some y) ≤ .ofReal (∏ c, PV B (y c)) := by
  refine (map_le_count _ _ _ fun ω z => Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, ?_⟩).trans
    (ENNReal.ofReal_le_ofReal ((strings_le B fun c => y (.ofNat _ c)).trans_eq (by simp)))
  have n : ¬ ∃ i < 64, ∀ g < 4, (Sampler.value (strs ω i) B B g).2 := fun c => by rw [one, pick, if_pos c] at z; cases z
  rw [one, pick, if_neg n, Option.some.injEq] at z
  have s : strs ω i = extB (ω i) := dif_pos i.isLt
  have := i.isLt
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [← z]
    dsimp only
    rw [Fin.val_ofNat, show (64 * g + i.val) % 256 % 64 = i by omega, show (64 * g + i.val) % 256 / 64 = g by omega, s]
  · by_contra c
    exact n ⟨i, i.isLt, fun g hg => by rw [s]; exact eq_true_of_ne_false fun z => c ⟨g, hg, z⟩⟩

end Glaze.Game.Fixed.Third
