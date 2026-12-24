import Rime.Mldsa87.Witness.Game.Steer
/-! # Small vectors, a nonce that is not 0, and a matrix with one entry -/
open Common Rime.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Combine
open Classical Finset Function
open Shared.Games Shared.GamesRime
open Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler (Blk blk magOf ladSum half ladder)
open Rime.Live (Even)
open Rime.Mldsa87.Live (ofBits bit_ofBits zeroBits)
set_option maxRecDepth 100000

def oneBits (m₁ m₂ : List ℕ) (p : ℕ) : Bool := p = 3057 + 28 * (m₁.headD 0 - 1) + 24 || Live.zeroBits m₁ m₂ p
def nonce1 : Pair := (fun k => if 4 * (k.val / 256) + k.val % 256 / 64 = 24 then 1 else 0, 0)
def Raised (m₁ m₂ : List ℕ) : Prop := 3057 + 28 * (m₁.headD 0 - 1) + 24 < 7616 ∧ ∀ g < 60,
  idxOf (oneBits m₁ m₂) g = 0 ∧ hiOf (oneBits m₁ m₂) g = 1 ∧ ladSum (if g < 28 then m₁ else m₂) (ladBit (oneBits m₁ m₂) m₁.sum g) -
    half (if g < 28 then m₁ else m₂) = if g = 24 then 1 else 0
instance (m₁ m₂ : List ℕ) : Decidable (Raised m₁ m₂) := by unfold Raised; infer_instance
theorem value_of (b : ℕ → Bool) (B₁ B₂ : Blk) (g : ℕ) (x : ℤ) (a : idxOf b g = 0) (e : hiOf b g = 1)
    (t : (if g < 28 then B₁ else B₂).thr.getD 0 0 = 0) (l : (if g < 28 then B₁ else B₂).al.getD 0 0 = 0)
    (c : ladSum (if g < 28 then B₁ else B₂).m (ladBit b B₁.m.sum g) - half (if g < 28 then B₁ else B₂).m = x) :
    value b B₁ B₂ g = (x, false) := by
  unfold value magOf
  simp only [a, e, t, l, ite_self]
  refine Prod.ext (by simpa using c) (show decide (((1 : ℕ) : ℤ) = Int.fdiv 0 (2 ^ 60)) = false by decide)
theorem vec_of (X : ℕ → ℕ → Bool) (B₁ B₂ : Blk) (x : ℕ → ℤ) (h : ∀ i < 64, ∀ g < 60, value (X i) B₁ B₂ g = (x g, false)) :
    (sampleVec X B₁ B₂).2 = false ∧ ∀ k < 3840, (sampleVec X B₁ B₂).1.getD k 0 = x (4 * (k / 256) + k % 256 / 64) := by
  constructor
  · refine List.any_eq_false.2 fun i hi => ?_
    rw [ties, List.filter_eq_nil_iff.2 fun g hg => by rw [h i (List.mem_range.1 hi) g (List.mem_range.1 hg)]; simp]
    decide
  · intro k hk
    unfold sampleVec
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some,
      h _ (by omega) _ (by omega)]
attribute [local irreducible] sampleVec blk value Live.zeroBits Live.ofBits ladSum half
theorem samp_one (v₁ v₂ : ℕ × ℕ) (m₁ m₂ : List ℕ) (h₁ : Live.Even v₁ m₁) (h₂ : Live.Even v₂ m₂) (h : Raised m₁ m₂) :
    gaussianSample v₁ v₂ (Live.ofBits (oneBits m₁ m₂)) = some nonce1 := by
  obtain ⟨tie, get⟩ := vec_of (Live.ofBits (oneBits m₁ m₂)).bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) (fun g => if g = 24 then 1 else 0)
    fun i hi g hg => by
      rw [Live.bit_ofBits (oneBits m₁ m₂) (fun p hp => by
        have := h.1
        rw [oneBits, decide_eq_false (by omega), Bool.false_or]; unfold Live.zeroBits; exact if_pos hp) i hi]
      obtain ⟨a, b, c⟩ := h.2 g hg
      obtain ⟨e₁, t₁, a₁⟩ := h₁; obtain ⟨e₂, t₂, a₂⟩ := h₂
      by_cases k : g < 28
      · refine value_of _ _ _ _ _ a b ?_ ?_ ?_ <;> rw [if_pos k]
        exacts [t₁, a₁, by rw [if_pos k] at c; rw [e₁]; exact c]
      · refine value_of _ _ _ _ _ a b ?_ ?_ ?_ <;> rw [if_neg k]
        exacts [t₂, a₂, by rw [if_neg k] at c; rw [e₁, e₂]; exact c]
  unfold gaussianSample
  simp only [tie, Bool.false_eq_true, if_false]
  refine congrArg some (Prod.ext (funext fun k => get _ (by have := k.2; omega)) (funext fun k => ?_))
  have := k.2
  exact (get _ (by omega)).trans (if_neg (by omega))
def strings1 : Strings := Live.ofBits (oneBits (ladder (32 * 194400000) 1) (ladder 194400000 1))
theorem samp_strings1 : gaussianSample (32 * 194400000, 1) (194400000, 1) strings1 = some nonce1 :=
  samp_one _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

def Small {n : ℕ} (w : Fin n → Fq) (b : ℕ) : Prop := ∀ i, ∃ x : ℤ, |x| ≤ b ∧ w i = x
theorem Small.add {n : ℕ} {u w : Fin n → Fq} {a b} (h : Small u a) (h' : Small w b) : Small (u + w) (a + b) := fun i =>
  let ⟨x, p, e⟩ := h i; let ⟨y, r, f⟩ := h' i
  ⟨x + y, (abs_add_le x y).trans (by push_cast; exact add_le_add p r), by rw [Pi.add_apply, e, f, Int.cast_add]⟩
theorem small_modq {n : ℕ} {w : Vec n ℤ} {b : ℕ} (h : ∀ i, |w i| ≤ b) : Small (modq w) b := fun i => ⟨w i, h i, rfl⟩
theorem small_shift (κ) : Small (shiftOf κ) 1 := fun i => by
  have : shiftOf κ i = 0 ∨ shiftOf κ i = 1 ∨ shiftOf κ i = -1 := by unfold shiftOf; dsimp only; split_ifs <;> simp
  rcases this with e | e | e
  exacts [⟨0, by simp, by simp [e]⟩, ⟨1, by simp, by simp [e]⟩, ⟨-1, by simp, by simp [e]⟩]
theorem abs_scale {n : ℕ} {c : Challenge} (hc : ∀ k, |c k| ≤ 1) {w : Vec n ℤ} {b : ℤ} (h : ∀ i, |w i| ≤ b) (i) : |scale c w i| ≤ 256 * b := by
  unfold scale ringMul
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul univ _ b fun e _ => ?_).trans (by simp))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (h _)
  split_ifs
  · simpa using hc _
  · simpa using hc _
theorem Small.size {n : ℕ} {w : Vec n Fq} {b : ℕ} (h : Small w b) (hb : b ≤ 2000) : Common.size (centred w) ≤ b := by
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨x, p, e⟩ := h i
  have := abs_le.1 p
  have m : (w i).valMinAbs = x := (ZMod.valMinAbs_spec _ _).2 ⟨e, by simp only [q, Set.mem_Ioc]; omega⟩
  simp only [centred, m]; omega
theorem Small.high {n : ℕ} {w : Fin n → Fq} {b : ℕ} (h : Small w b) (hb : b ≤ 2000) (i) : useHint false (w i) = 0 := by
  obtain ⟨x, p, e⟩ := h i
  have := abs_le.1 p
  have m : ((w i).val : ℤ) = x % 8380417 := by rw [e]; exact ZMod.val_intCast x
  have : (decompose (w i)).1 = 0 := by
    have u : ((w i).val : ℤ) ≤ 2000 ∨ 8378416 ≤ ((w i).val : ℤ) ∧ ((w i).val : ℤ) < 8380417 := by omega
    simp only [decompose_form, modpm, q]
    generalize ((w i).val : ℤ) = r at m u
    have : 0 ≤ r := by omega
    split_ifs <;> dsimp only <;> omega
  simp [useHint_form, this]
theorem combine_small {A t ct c z} (ht : high t = 0) (hr : ∀ p, useHint false (A.app z p) = 0) (hz : size (centred z) ≤ 2000) :
    combine A t 0 ct c z = some ⟨ct, z, fun _ => false⟩ := by
  have e : (scale c fun i => ((high t i).val * 2 ^ 13 : Fq)) = (0 : Vec 8 Fq) := by funext i; simp [ht, scale, ringMul]
  simp only [combine, e, sub_zero, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, hr, Pi.zero_apply, ne_eq, not_true, decide_false]
  rw [if_pos ⟨by omega, fun _ => by simp, by simp⟩]
theorem accept_small {Z L : ℕ} {c : Challenge} {N x : Pair} (hc : ∀ k, |c k| ≤ 1) (n₁ : ∀ i, |N.1 i| ≤ 4) (n₂ : N.2 = 0)
    (hx : ∀ i, |x.1 i| ≤ 1) (hL : L ≤ 2 ^ 33) (pos : ∀ j : Fin 64, j.val < 35 → (0 : ℤ) < (powers Z 64 192).getD j 0) :
    accept Z 1 L c N x 0 = true := by
  have s := abs_scale hc n₁
  have z : scale c N.2 = 0 := by rw [n₂]; funext i; simp [scale, ringMul]
  have a : cross c N x ≤ 1792 * 1024 := by
    simp only [cross, z, dot, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
    refine (sum_le_card_nsmul _ _ 1024 fun i _ => (le_abs_self _).trans ?_).trans (by simp)
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans (s i)
  have b : energy c N ≤ 1792 * 1024 ^ 2 := by
    simp only [energy, z, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero, add_zero]
    refine (sum_le_card_nsmul _ _ (1024 ^ 2) fun i _ => ?_).trans (by simp)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (s i) 2
  have l : le (0 : B 8) = 0 := by simp [le]
  simp only [accept, Bool.or_eq_true, decide_eq_true_eq, Pi.zero_apply, l]
  refine .inr fun j t => by
    have lt : (2 * ((1 : ℕ) : ℤ) * cross c N x + energy c N + L).toNat < 2 ^ 35 := by
      have : (L : ℤ) ≤ 2 ^ 33 := by exact_mod_cast hL
      omega
    by_cases k : j.val < 35
    · simpa using pos j k
    · rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at t; cases t

theorem admissible_small {c : Challenge} (h : admissible c = true) (k) : |c k| ≤ 1 :=
  of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1 k

def A1 : Mat := fun r j k => if r = 0 ∧ j = (6 : Fin 7) ∧ k = 0 then 1 else 0
theorem app_A1 (w : Vec 7 Fq) (p) : A1.app w p = if p.divNat = 0 then w (finProdFinEquiv ((6 : Fin 7), p.modNat)) else 0 := by
  unfold Mat.app
  split_ifs with h
  · rw [sum_eq_single ((6 : Fin 7)) (fun j _ n => by simp [ringMul, A1, n]) (by simp), ringMul,
      sum_eq_single p.modNat (fun e _ n => by simp [A1, sub_eq_zero, n.symm]) (by simp)]
    simp [A1, h]
  · simp [ringMul, A1, h]
theorem Small.app {w : Vec 7 Fq} {b : ℕ} (h : Small w b) : Small (A1.app w) b := fun p => by
  rw [app_A1]; split_ifs
  exacts [h _, ⟨0, by simp, by simp⟩]
theorem cells_A1 (n W) : cells A1 n W = cells 0 n W := by
  have : phases A1 W = phases 0 W := by
    have a (r : Fin 8) (k : Fin 256) : A1 r 0 k = 0 ∧ A1 r 1 k = 0 := ⟨if_neg fun h => absurd h.2.1 (by decide), if_neg fun h => absurd h.2.1 (by decide)⟩
    simp only [phases, a, Pi.zero_apply]
  simp only [cells, this]
theorem choose_small {t : Vec 8 Fq} (h : ∀ p, (t p).val ≤ 4) (n C c) : choose n t C c = choose n 0 C c := by
  have e (p) : (modpm (t p).val 8192 * 2 ^ 19 + q / 2) / q = (modpm ((0 : Vec 8 Fq) p).val 8192 * 2 ^ 19 + q / 2) / q := by
    have := h p
    simp only [modpm, q, Pi.zero_apply, ZMod.val_zero]; split_ifs <;> omega
  simp only [choose, Common.Standard.power2Round_eq, e]
theorem high_small {t : Vec 8 Fq} (h : ∀ p, (t p).val ≤ 4) : high t = 0 := by
  funext p
  have := h p
  have e : (((t p).val - modpm (t p).val 8192) / 8192).toNat = 0 := by simp only [modpm]; split_ifs <;> omega
  simp only [high_form, e]; rfl
theorem least_const {n : ℕ} (f : Fin (n + 1) → ℤ) (e : ∀ κ, f 0 ≤ f κ) : (least (List.finRange (n + 1)) f).getD 0 = 0 := by
  rw [List.finRange_succ, least_first _ _ _ fun κ _ => e κ]; rfl
attribute [local irreducible] least List.finRange Phases.a Phases.b in
theorem best_const (P : Phases) (n : ℕ) (a : ∀ κ, P.a κ = P.a 0) (b : ∀ κ, P.b κ = P.b 0) : P.best n = 0 := by
  have a' : P.a = fun _ => P.a 0 := funext a
  have b' : P.b = fun _ => P.b 0 := funext b
  unfold Phases.best
  generalize P.a 0 = x at a'
  generalize P.b 0 = y at b'
  rw [a', b']
  refine least_const (n := 4095) _ fun κ => le_of_eq ?_
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
attribute [local irreducible] Phases.best in
theorem shift_zero (n W) : (cells 0 n W).shift = 0 := by
  refine best_const (phases 0 W) n (fun κ => ?_) fun κ => ?_ <;> funext p
  · simp only [Phases.a, phases, phase_zero, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, turn_zero]
  · simp only [Phases.b, phases, phase_zero, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply, turn_zero]
end Rime.Mldsa87.MaskedForm.Witness.Combine
