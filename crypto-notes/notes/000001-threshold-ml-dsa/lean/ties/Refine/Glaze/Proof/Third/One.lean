import Refine.Glaze.Statement.GameThird
import Refine.Glaze.Proof.Third.Lanes
import Refine.Glaze.Proof.Game.Laws.Loops
import Rime.Proof.Figures.SampLaw
/-! # One try of Sample1 on uniform bytes -/
noncomputable section
namespace Refine.Glaze.Third
open Rust Finset Classical Function Play Rime.Lemmas.Sampler
open Common (Bytes unif)
open Fips204 (R)
open Rime.Constants (unif_map_bij unif_restrict map_le_count)
open scoped ENNReal
variable {B : Blk}

theorem spread_inj : spread.Injective := fun a b h => by
  unfold spread at h
  split_ifs at h <;> omega
theorem lane_of {X X' : ℕ → Bool} (h : ∀ p < 369 + 4 * B.m.sum, X p = X' (spread p)) {g : ℕ} (hg : g < 4) :
    value X' B B g = (Gauss.lane 4 X B g fun r => X (369 + 4 * r + g), Gauss.tied 4 X B g) := by
  have at' (p q : ℕ) (hp : p < 369) (e : spread p = q) : X p = X' q := by rw [h p (by omega), e]
  have bits (pos pos' : ℕ → ℕ) (n : ℕ) (e : ∀ t < n, pos t < 369 ∧ spread (pos t) = pos' t) : bitsNat X pos n = bitsNat X' pos' n :=
    congrArg List.sum (List.map_congr_left fun t ht => by
      have := e t (List.mem_range.1 ht); rw [at' _ _ this.1 this.2])
  have i : Gauss.index 4 X g = idxOf X' g := bits _ _ _ fun t ht => ⟨by omega, by unfold spread; split_ifs <;> omega⟩
  have u : Gauss.high 4 X g = hiOf X' g := bits _ _ _ fun t ht => ⟨by omega, by unfold spread; split_ifs <;> omega⟩
  have l : Gauss.low 4 X g = loOf X' g := congrArg List.sum (List.map_congr_left fun t ht => by
    have := List.mem_range.1 ht
    simp only [id, at' (45 * 4 + t) (1980 + t) (by omega) (by unfold spread; split_ifs <;> omega),
      at' (45 * 4 + 60 + g + t) (2040 + g + t) (by omega) (by unfold spread; split_ifs <;> omega),
      at' (46 * 4 + 119 + 2 * g + t) (2143 + 2 * g + t) (by omega) (by unfold spread; split_ifs <;> omega)])
  have s : X (8 * 4 + g) = X' (352 + g) := at' _ _ (by omega) (by unfold spread; split_ifs <;> omega)
  have d : ladSum B.m (fun r => X (369 + 4 * r + g)) = ladSum B.m (ladBit X' B.m.sum g) := ladSum_congr _ fun r hr => by
    rw [h _ (by omega), ladBit, if_pos (by omega)]
    exact congrArg _ (by unfold spread; split_ifs <;> omega)
  simp only [value, Gauss.lane, Gauss.tied, ite_self, i, u, l, s, d]
theorem lanes : Lanes := ⟨spread_inj, fun _ _ _ hg => lane_of (fun _ _ => rfl) hg⟩

/-- One try on the bits X. -/
def one (B : Blk) (X : ℕ → ℕ → Bool) : Option R :=
  if Gauss.fails 1 0 X B B then none else some (Vector.ofFn fun c => Gauss.first 1 0 X B 0 c)
theorem four (p : ℕ → Bool) : 4 ≤ ((List.range (4 * (1 + 0))).filter p).length ↔ ∀ g < 4, p g = true := by
  rw [show 4 ≤ ((List.range (4 * (1 + 0))).filter p).length ↔ ((List.range 4).filter p).length = (List.range 4).length from
    ⟨fun h => le_antisymm (List.length_filter_le ..) h, fun h => h.ge⟩, List.length_filter_eq_length_iff]
  simp
section
variable {X X' : ℕ → ℕ → Bool} (h : ∀ i < 64, ∀ p < 369 + 4 * B.m.sum, X i p = X' i (spread p))
include h
theorem fails_iff : Gauss.fails 1 0 X B B = true ↔ ∃ i < 64, ∀ g < 4, (value (X' i) B B g).2 = true := by
  simp only [Gauss.fails, List.any_eq_true, List.mem_range, decide_eq_true_eq, four, ite_self]
  exact exists_congr fun i => and_congr_right fun hi => forall₂_congr fun g hg => by rw [lane_of (h i hi) hg]
theorem first_eq {c : ℕ} (hc : c < 256) : Gauss.first 1 0 X B 0 c = (value (X' (c % 64)) B B (c / 64)).1 := by
  rw [lane_of (h _ (by omega)) (by omega), Gauss.first]
  simp only [mul_zero, zero_add]
end

theorem number_bit (x : Bytes) (i : ℕ) : (number x).testBit i = (x[i / 8]!).val.testBit (i % 8) := by
  induction x generalizing i with
  | nil => simp [number]
  | cons a x ih =>
    have e : number (a :: x) = 2 ^ 8 * number x + a.val := by simp [number, Nat.ofDigits_cons]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ a.isLt]
    split
    · rename_i c; rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show (i - 8) % 8 = i % 8 by omega]; rfl
theorem plane_eq {W : ℕ} (x : Fin (W * 8) → Fin 256) {i p : ℕ} (hi : i < 64) (hp : p < W) :
    Nonce.plane W (List.ofFn x) i p = (x ⟨8 * p + i / 8, by omega⟩).val.testBit (i % 8) := by
  rw [Nonce.plane, decide_eq_true hp, Bool.true_and, number_bit, getElem!_pos _ _ (by simp; omega)]
  simp
def planes (W : ℕ) (x : Fin (W * 8) → Fin 256) (z : Fin 64 × Fin W) : Bool := Nonce.plane W (List.ofFn x) z.1 z.2
theorem planes_bij (W : ℕ) : Bijective (planes W) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x x' h => funext fun j => Fin.ext (Nat.eq_of_testBit_eq fun t => ?_), ?_⟩
  · by_cases ht : t < 8
    · have := congrFun h (⟨8 * (j % 8) + t, by omega⟩, ⟨j / 8, by omega⟩)
      simp only [planes] at this
      rw [plane_eq _ (by omega) (by omega), plane_eq _ (by omega) (by omega)] at this
      have e : (⟨8 * (j / 8) + (8 * (j % 8) + t) / 8, by omega⟩ : Fin (W * 8)) = j := Fin.ext (by simp only; omega)
      rwa [e, show (8 * (j.val % 8) + t) % 8 = t by omega] at this
    · have l (x : Fin 256) : x.val < 2 ^ t := x.2.trans_le (Nat.pow_le_pow_right (n := 2) (i := 8) two_pos (by omega))
      rw [Nat.testBit_lt_two_pow (l _), Nat.testBit_lt_two_pow (l _)]
  · simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
    rw [show 64 * W = 8 * (W * 8) by ring, pow_mul 2 8]; rfl

/-- The try on uniform bytes is a try on the strings of the model. -/
theorem one_law (B : Blk) : ∃ X : (Fin 64 → Fin (strBits B B) → Bool) → ℕ → ℕ → Bool,
    (∀ ω, ∀ i < 64, ∀ p < 369 + 4 * B.m.sum, X ω i p = Rime.Lemmas.Sampler.strs ω i (spread p)) ∧
    (bytesLaw ((369 + 4 * B.m.sum) * 8)).map (fun b => one B (Nonce.plane (369 + 4 * B.m.sum) b)) = (unif _).map fun ω => one B (X ω) := by
  set W := 369 + 4 * B.m.sum
  have lt (p : Fin W) : spread p < strBits B B := by have := p.isLt; unfold spread strBits; split_ifs <;> omega
  let e (z : Fin 64 × Fin W) : Fin 64 × Fin (strBits B B) := (z.1, ⟨_, lt z.2⟩)
  have he : Injective e := fun a b h => Prod.ext (congrArg (·.1) h) (Fin.ext (spread_inj (congrArg (·.2.val) h)))
  let ext (ω : Fin 64 × Fin W → Bool) (i p : ℕ) : Bool := if h : i < 64 ∧ p < W then ω (⟨i, h.1⟩, ⟨p, h.2⟩) else false
  refine ⟨fun ω => ext (uncurry ω ∘ e), fun ω i hi p hp => ?_, ?_⟩
  · simp only [ext, dif_pos (And.intro hi hp), Rime.Lemmas.Sampler.strs, dif_pos hi, extB, dif_pos (lt ⟨p, hp⟩)]; rfl
  have u : (unif (Fin 64 → Fin (strBits B B) → Bool)).map (fun ω => uncurry ω ∘ e) = (unif _).map (planes W) := by
    rw [unif_map_bij (planes_bij W), ← unif_restrict he, ← Common.unif_map_equiv (Equiv.curry _ _ _).symm, PMF.map_comp]; rfl
  rw [show (fun ω => one B (ext (uncurry ω ∘ e))) = (fun ω => one B (ext ω)) ∘ fun ω => uncurry ω ∘ e from rfl, ← PMF.map_comp, u,
    bytesLaw, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun x => ?_)
  have same : ∀ i < 64, Nonce.plane W (List.ofFn x) i = ext (planes W x) i := fun i hi => funext fun p => by
    by_cases hp : p < W
    · simp only [ext, dif_pos (And.intro hi hp), planes]
    · simp [ext, hp, Nonce.plane]
  have f : Gauss.fails 1 0 (Nonce.plane W (List.ofFn x)) B B = Gauss.fails 1 0 (ext (planes W x)) B B := by
    simp only [Gauss.fails, List.any_eq]
    exact decide_eq_decide.2 (exists_congr fun i => and_congr_right fun hi => by rw [same i (List.mem_range.1 hi)])
  simp only [comp_apply, one, f, Gauss.first, same _ (Nat.mod_lt _ (by norm_num))]

variable (B)
theorem one_none : (bytesLaw ((369 + 4 * B.m.sum) * 8)).map (fun b => one B (Nonce.plane (369 + 4 * B.m.sum) b)) none ≤
    .ofReal (2⁻¹ ^ 138) := by
  obtain ⟨X, h, e⟩ := one_law B
  rw [e]
  refine (map_le_count _ _ (fun ω => ∃ i : Fin 64, ∀ g < 4, (value (extB (ω i)) B B g).2 = true) fun ω z => ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨i, hi, t⟩ := (fails_iff (h ω)).1 (by simpa [one] using z)
    exact ⟨⟨i, hi⟩, by simpa [Rime.Lemmas.Sampler.strs, hi] using t⟩
  have c : #{ω : Fin 64 → Fin (strBits B B) → Bool | ∃ i : Fin 64, ∀ g < 4, (value (extB (ω i)) B B g).2 = true} ≤ _ :=
    (card_le_card (t := univ.biUnion fun i : Fin 64 => univ.filter fun ω => ∀ g < 4, (value (extB (ω i)) B B g).2 = true)
      fun ω hω => by simpa using hω).trans card_biUnion_le
  rw [sum_congr rfl fun i _ => card_one_coord B B i fun v => ∀ g < 4, (value (extB v) B B g).2 = true, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at c
  have t := four_tie B
  rw [Hop.card_strings]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.2 c) (by positivity)).trans ?_
  generalize #{ω : Fin (strBits B B) → Bool | ∀ g < 4, (value (extB ω) B B g).2 = true} = q at t
  calc _ = 64 * ((q : ℝ) / 2 ^ strBits B B) := by rw [mul_comm 64 (strBits B B), pow_mul]; push_cast; field_simp
    _ ≤ 64 * (1 / 2 ^ 144) := by gcongr
    _ = _ := by norm_num
theorem reindex (f : ℕ → ℝ) : ∏ c : Fin 256, f c = ∏ i : Fin 64, ∏ g ∈ range 4, f (64 * g + i) := by
  simp only [prod_range]
  rw [prod_comm, ← Fintype.prod_prod_type', ← (finProdFinEquiv (m := 4) (n := 64)).prod_comp]
  exact prod_congr rfl fun z _ => congrArg f (by rw [finProdFinEquiv_apply_val, add_comm])
def Good (x : ℕ → ℤ) (v : Fin (strBits B B) → Bool) : Prop :=
  (∀ g < 4, (value (extB v) B B g).1 = x g) ∧ ∃ g < 4, (value (extB v) B B g).2 = false
theorem good_le (x : ℕ → ℤ) : (#{v | Good B x v} : ℝ) / 2 ^ strBits B B ≤ ∏ g ∈ range 4, PV B (x g) :=
  le_trans (le_of_eq (congrArg (fun n : ℕ => (n : ℝ) / 2 ^ strBits B B) (congrArg card (Finset.ext fun v => by
    exact (@mem_filter _ _ (_) _ _).trans (@mem_filter _ _ (_) _ _).symm)))) (four_le B x)
theorem strings_le (x : ℕ → ℤ) : (#{ω : Fin 64 → Fin (strBits B B) → Bool | ω ∈ Fintype.piFinset fun i : Fin 64 =>
    ({v | Good B (fun g => x (64 * g + i)) v} : Finset _)} : ℝ) / Fintype.card (Fin 64 → Fin (strBits B B) → Bool) ≤ ∏ c : Fin 256, PV B (x c) := by
  rw [filter_mem_eq_inter, univ_inter, Fintype.card_piFinset, reindex fun c => PV B (x c), Hop.card_strings, Nat.cast_pow, mul_comm, pow_mul,
    ← Fin.prod_const, Nat.cast_prod, ← prod_div_distrib, Nat.cast_ofNat]
  exact prod_le_prod₀ (fun _ _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) fun i _ => good_le B _
theorem one_some (y : R) : (bytesLaw ((369 + 4 * B.m.sum) * 8)).map (fun b => one B (Nonce.plane (369 + 4 * B.m.sum) b)) (some y) ≤
    .ofReal (∏ c : Fin 256, PV B y[c.val]!) := by
  obtain ⟨X, h, e⟩ := one_law B
  rw [e]
  refine (map_le_count _ _ _ fun ω z => Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, ?_⟩).trans
    (ENNReal.ofReal_le_ofReal (strings_le B fun c => y[c]!))
  have n : ¬ Gauss.fails 1 0 (X ω) B B = true := fun c => by rw [one, if_pos c] at z; cases z
  rw [one, if_neg n, Option.some.injEq] at z
  have v (c : ℕ) (hc : c < 256) : y[c]! = Gauss.first 1 0 (X ω) B 0 c := by rw [getElem!_pos y c hc, ← z, Vector.getElem_ofFn]
  have s : Rime.Lemmas.Sampler.strs ω i = extB (ω i) := dif_pos i.isLt
  have := i.isLt
  refine ⟨fun g hg => ?_, ?_⟩
  · dsimp only
    rw [v _ (by omega), first_eq (h ω) (by omega), show (64 * g + i.val) % 64 = i by omega, show (64 * g + i.val) / 64 = g by omega, s]
  · by_contra c
    exact n ((fails_iff (h ω)).2 ⟨i, i.isLt, fun g hg => by rw [s]; exact eq_true_of_ne_false fun z => c ⟨g, hg, z⟩⟩)

end Refine.Glaze.Third
