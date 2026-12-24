import Refine.Glaze.Proof.Third.Kept
import Refine.Glaze.Proof.Game.Laws.Nonce
import Refine.Rime87.Proof.Gauss
import JointTest.Proof.NonceMatrix
/-! # The draw at two variances, and the whole draw -/
noncomputable section
namespace Refine.Glaze.Third
open Rust Finset Classical Function Play Real Rime.Lemmas.Sampler Gauss
open Common (Bytes unif)
open Fips204 (R)
open Rime.Mldsa87.Constants (voidCap)
open _root_.JointTest.Proof (prod_split)
open scoped ENNReal

def flat (m : ℕ) (n : List R) (i : Fin (m * 256)) : ℤ := (n[i.val / 256]!)[i.val % 256]!
/-- One try at two variances, as coefficients. -/
def two (l k : ℕ) (B₁ B₂ : Blk) (X : ℕ → ℕ → Bool) : Option (Fin ((l + k) * 256) → ℤ) :=
  if fails l k X B₁ B₂ then none else some fun i =>
    if i.val / 256 < l then first l k X B₁ (i / 256) (i % 256) else second l k X B₁ B₂ (i / 256 - l) (i % 256)
theorem draw₂_flat (l k : ℕ) (t : Nonce.Rest) (f i) : (Nonce.draw₂ l k t f i).map (fun y => (flat (l + k) y.1, y.2)) =
    firstKept (64 * ((l + k) / 2) * 136) (fun b => two l k (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) (Nonce.bit ((l + k) / 2) b)) f i := by
  refine Tb.firstKept_map (fun b => ?_) f i
  rw [two]
  dsimp only
  split
  · rfl
  refine congrArg some (funext fun i => ?_)
  have := i.isLt
  rw [flat, getElem!_pos _ (i.val / 256) (by simp; omega), getElem!_pos _ (i.val % 256) (by omega)]
  simp
theorem draw₂_length {l k t f i y} (e : Nonce.draw₂ l k t f i = some y) : y.1.length = l + k := by
  obtain ⟨j, h, -⟩ := firstKept_mem e
  dsimp only at h
  split at h
  · cases h
  · rw [← Option.some.inj h]; simp

def split (l k : ℕ) (y : Fin ((l + k) * 256) → ℤ) : (Fin (l * 256) → ℤ) × (Fin (k * 256) → ℤ) :=
  (fun i => y ⟨i, by omega⟩, fun i => y ⟨l * 256 + i, by omega⟩)
theorem two65 (B₁ B₂ X) : (two 5 6 B₁ B₂ X).map (split 5 6) = let r := sampleVec X B₁ B₂
    if r.2 then none else some (fun k => r.1.getD k.val 0, fun k => r.1.getD (1280 + k.val) 0) := by
  have e : (sampleVec X B₁ B₂).2 = fails 5 6 X B₁ B₂ := by simp only [sampleVec, ties, value_lane, fails]
  have v (p : ℕ) (hp : p < 2816) : (sampleVec X B₁ B₂).1.getD p 0 = (value (X (p % 256 % 64)) B₁ B₂ (4 * (p / 256) + p % 256 / 64)).1 := by
    unfold sampleVec; rw [map_range_getD _ _ hp]
  generalize sampleVec X B₁ B₂ = r at e v ⊢
  dsimp only
  rw [e, two]
  cases fails 5 6 X B₁ B₂
  swap
  · rfl
  refine congrArg some (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> have := i.isLt <;> dsimp only [split]
  · rw [v _ (by omega), value_lane, if_pos (by omega), if_pos (by omega), first]
    exact congrArg (lane 44 _ _ _) (funext fun r => by rw [ladBit, if_pos (by omega)])
  · rw [v _ (by omega), value_lane, if_neg (by omega), if_neg (by omega), second, show 5 * 256 + i.val = 1280 + i.val from rfl,
      show 4 * ((1280 + i.val) / 256) + (1280 + i.val) % 256 / 64 = 4 * 5 + (4 * ((1280 + i.val) / 256 - 5) + (1280 + i.val) % 256 / 64) by omega]
    refine congrArg (lane 44 _ _ _) (funext fun r => ?_)
    rw [ladBit, if_neg (by omega)]
    exact congrArg (X _) (by omega)
open Rime.Mldsa87 in
theorem two87 (B₁ B₂ X) : (two 7 8 B₁ B₂ X).map (split 7 8) = let r := Samp.sampleVec X B₁ B₂
    if r.2 then none else some (fun k => r.1.getD k.val 0, fun k => r.1.getD (1792 + k.val) 0) := by
  have e : (Samp.sampleVec X B₁ B₂).2 = fails 7 8 X B₁ B₂ := by simp only [Samp.sampleVec, Samp.ties, MaskedForm.Tie.Gauss.value_lane, fails]
  have v (p : ℕ) (hp : p < 3840) : (Samp.sampleVec X B₁ B₂).1.getD p 0 =
      (Samp.value (X (p % 256 % 64)) B₁ B₂ (4 * (p / 256) + p % 256 / 64)).1 := by
    unfold Samp.sampleVec; rw [map_range_getD _ _ hp]
  generalize Samp.sampleVec X B₁ B₂ = r at e v ⊢
  dsimp only
  rw [e, two]
  cases fails 7 8 X B₁ B₂
  swap
  · rfl
  refine congrArg some (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> have := i.isLt <;> dsimp only [split]
  · rw [v _ (by omega), MaskedForm.Tie.Gauss.value_lane, if_pos (by omega), if_pos (by omega), first]
    exact congrArg (lane 60 _ _ _) (funext fun r => by rw [Samp.ladBit, if_pos (by omega)])
  · rw [v _ (by omega), MaskedForm.Tie.Gauss.value_lane, if_neg (by omega), if_neg (by omega), second, show 7 * 256 + i.val = 1792 + i.val from rfl,
      show 4 * ((1792 + i.val) / 256) + (1792 + i.val) % 256 / 64 = 4 * 7 + (4 * ((1792 + i.val) / 256 - 7) + (1792 + i.val) % 256 / 64) by omega]
    refine congrArg (lane 60 _ _ _) (funext fun r => ?_)
    rw [Samp.ladBit, if_neg (by omega)]
    exact congrArg (X _) (by omega)

/-- From bounds on a model's sampler G on the blocks to the law of the kept draw. -/
theorem two_kept {l k a : ℕ} {t : Nonce.Rest} (ha : 64 * ((l + k) / 2) * 136 = a * 136)
    (G : (Fin a → Fin 136 → Fin 256) → Option ((Fin (l * 256) → ℤ) × (Fin (k * 256) → ℤ)))
    (e : ∀ b, (two l k (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) (Nonce.bit ((l + k) / 2) b)).map (split l k) = G fun i => fix 136 (b.drop (136 * i)))
    (h0 : (unif _).map G none ≤ .ofReal voidCap)
    (h1 : ∀ x, (unif _).map G (some x) ≤ .ofReal ((∏ i, PV (blk t.v₁.1 t.v₁.2) (x.1 i)) * ∏ i, PV (blk t.v₂.1 t.v₂.2) (x.2 i))) :
    ∃ p, Law (fun f i => (Nonce.draw₂ l k t f i).map fun y => (flat (l + k) y.1, y.2)) p ∧ ∀ y, p y ≤ gain ^ 1 *
      ∏ i, let v := if i.val / 256 < l then t.v₁ else t.v₂; ENNReal.ofReal (PV (blk v.1 v.2) (y i)) := by
  have u : (bytesLaw (a * 136)).map (fun b => G fun i => fix 136 (b.drop (136 * i))) = (unif _).map G := by
    rw [bytes_word (fun x : Fin a → Fin 136 → Fin 256 => List.ofFn fun m : Fin (a * 136) => x m.divNat m.modNat)
      (fun b i => fix 136 (b.drop (136 * i))) (fun x => funext (block_get x)) (fun _ => List.length_ofFn) (by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun x => congrArg G (funext (block_get x)))
  rw [← u, ← ha] at h0 h1
  obtain ⟨p, L, b⟩ := kept (k := fun b => two l k (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) (Nonce.bit ((l + k) / 2) b)) 0
    ((map_le_map _ fun b z => by rw [← e, z]; rfl).trans h0)
  refine ⟨p, L.congr (draw₂_flat l k t) rfl, fun y => (b y).trans ?_⟩
  rw [pow_one]
  refine mul_le_mul_right (((map_le_map _ fun b z => by rw [← e, z]; rfl).trans (h1 (split l k y))).trans (le_of_eq ?_)) _
  have o {n : ℕ} (B : Blk) (x : Fin n → ℤ) : ENNReal.ofReal (∏ i, PV B (x i)) = ∏ i, ENNReal.ofReal (PV B (x i)) :=
    ENNReal.ofReal_prod_of_nonneg fun _ _ => Hop.PV_nonneg _ _
  refine (ENNReal.ofReal_mul (prod_nonneg fun _ _ => Hop.PV_nonneg _ _)).trans (Eq.trans (congrArg₂ (· * ·)
    ((o _ _).trans (prod_congr rfl fun i _ => ?_)) ((o _ _).trans (prod_congr rfl fun i _ => ?_))) (prod_split (Nat.add_mul l k 256).symm _).symm)
  · have := i.isLt; dsimp only; rw [if_pos (by omega)]; rfl
  · dsimp only; rw [if_neg (by omega)]; rfl
theorem two_law {l k : ℕ} {t : Nonce.Rest} (h : (l, k) = (5, 6) ∨ (l, k) = (7, 8)) (fit : Fits t.v₁ t.v₂ l k) :
    ∃ p, Law (fun f i => (Nonce.draw₂ l k t f i).map fun y => (flat (l + k) y.1, y.2)) p ∧ ∀ y, p y ≤ gain ^ 1 *
      ∏ i, let v := if i.val / 256 < l then t.v₁ else t.v₂; ENNReal.ofReal (PV (blk v.1 v.2) (y i)) := by
  have M := fit.2.2.2.2.2
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · have M : strBits (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) ≤ 5440 := by
      show 2289 + 20 * (ladder t.v₁.1 t.v₁.2).sum + 24 * (ladder t.v₂.1 t.v₂.2).sum ≤ _; omega
    refine two_kept (a := 320) rfl (Rime.gaussianSample t.v₁ t.v₂) (fun b => ?_)
      ((Rime.Constants.samp_none M).trans (ENNReal.ofReal_le_ofReal (by unfold Rime.Constants.void voidCap; norm_num))) (Rime.Constants.samp_some M)
    rw [two65, show (5 + 6) / 2 = 5 from rfl, ← Tb.bit_blocks]; rfl
  · have M : Rime.Mldsa87.Samp.strBits (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) ≤ 7616 := by
      show 3057 + 28 * (ladder t.v₁.1 t.v₁.2).sum + 32 * (ladder t.v₂.1 t.v₂.2).sum ≤ _; omega
    refine two_kept (a := 448) rfl (Rime.Mldsa87.gaussianSample t.v₁ t.v₂) (fun b => ?_) (Rime.Mldsa87.Constants.none_le M)
      (Rime.Mldsa87.Constants.some_le M)
    have : Rime.Mldsa87.Strings.bit (fun i => fix 136 (b.drop (136 * i))) = Nonce.bit 7 b := by
      funext i p
      unfold Rime.Mldsa87.Strings.bit Nonce.bit
      split
      · rw [decide_eq_true (by omega), Bool.true_and]
        simp only [fix, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem!_eq_getElem?_getD]
        rw [show 136 * (7 * i + p / 8 / 136) + p / 8 % 136 = 136 * 7 * i + p / 8 by omega]; rfl
      · rw [decide_eq_false (by omega), Bool.false_and]
    rw [two87, show (7 + 8) / 2 = 7 from rfl, ← this]; rfl

/-- The whole draw: polynomial l of the first draw is dropped. -/
theorem draw_law {l k : ℕ} {t : Nonce.Rest} (h : (l, k) = (5, 6) ∨ (l, k) = (7, 8)) (fit : Fits t.v₁ t.v₂ l k) :
    ∃ p, HasLaw (Nonce.draw l k t) (flat (l + k)) p ∧ ∀ y, p y ≤ gain ^ 2 *
      ∏ i, ENNReal.ofReal (PV (blk (t.var l (i.val / 256)).1 (t.var l (i.val / 256)).2) (y i)) := by
  obtain ⟨p, L, b⟩ := two_law h fit
  have g1 : 1 ≤ gain := ENNReal.one_le_ofReal.2 (by unfold voidCap; norm_num)
  by_cases s : t.v₀ = t.v₂
  · rw [Nonce.draw_plain s]
    refine ⟨p, hasLaw_of (.kept _ _) L, fun y => (b y).trans (mul_le_mul' (pow_le_pow_right' g1 one_le_two) (le_of_eq (prod_congr rfl fun i _ => ?_)))⟩
    simp only [Nonce.Rest.var, s, ite_self]
  obtain ⟨q, L₁, b₁⟩ := one_kept t.v₀
  have k0 : 0 < k := by rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> decide
  let put (n : Fin ((l + k) * 256) → ℤ) (y : Fin 256 → ℤ) (i : Fin ((l + k) * 256)) : ℤ :=
    if i.val / 256 = l then y ⟨i % 256, Nat.mod_lt _ (by norm_num)⟩ else n i
  have e (f i) : (Nonce.draw l k t f i) = (Nonce.draw₂ l k t f i).bind fun n => (Nonce.sample1 t.v₀ f n.2).map fun y => (n.1.set l y.1, y.2) := by
    rw [Nonce.draw]
    cases Nonce.draw₂ l k t f i <;> simp [s]
  refine ⟨p.bind fun n => q.map (put n), hasLaw_of ?_ ((L.bind (fun n => (L₁.map (put n)).near) fun n _ => L₁.map (put n)).congr
    (fun f i => ?_) rfl), fun z => ?_⟩
  · rw [show Nonce.draw l k t = _ from funext fun f => funext (e f)]
    exact (Local.kept _ _).bind fun (n : List R) => (Local.kept _ _).map (n.set l)
  · rw [e]
    cases c : Nonce.draw₂ l k t f i with
    | none => rfl
    | some n =>
      have := draw₂_length c
      simp only [Option.bind_some, Option.map_some, Option.map_map]
      refine congrArg (Option.map · _) (funext fun y => Prod.ext (funext fun j => ?_) rfl)
      have := j.isLt
      simp only [comp_apply, flat, put]
      rw [getElem!_pos _ (j.val / 256) (by simp; omega), List.getElem_set]
      split_ifs with a b b
      · rw [getElem!_pos _ (j.val % 256) (by omega)]; rfl
      · exact (b a.symm).elim
      · exact (a b.symm).elim
      · rw [getElem!_pos n.1 (j.val / 256) (by omega)]
  let at' (c : Fin 256) : Fin ((l + k) * 256) := ⟨l * 256 + c, by have := c.isLt; nlinarith⟩
  let w (i : Fin ((l + k) * 256)) (x : ℤ) : ℝ≥0∞ := let v := if i.val / 256 < l then t.v₁ else t.v₂
    if i.val / 256 = l ∨ x = z i then .ofReal (PV (blk v.1 v.2) x) else 0
  have step (n) : p n * q.map (put n) z ≤ gain ^ 1 * q (z ∘ at') * ∏ i, w i (n i) := by
    by_cases c : ∀ i, i.val / 256 = l ∨ n i = z i
    · rw [mul_right_comm]
      refine mul_le_mul' ((b n).trans_eq (congrArg _ (prod_congr rfl fun i _ => (if_pos (c i)).symm))) ?_
      conv_rhs => rw [← PMF.map_id q]
      refine map_le_map q fun y e => funext fun c => ?_
      have := c.isLt
      rw [← e, comp_apply]
      simp only [put, at', id]
      rw [if_pos (by omega)]
      exact congrArg y (Fin.ext (by simp only; omega))
    · rw [show q.map (put n) z = 0 from by_contra fun u => c fun i => by
        obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 u
        by_cases a : i.val / 256 = l
        exacts [.inl a, .inr (if_neg a).symm], mul_zero]
      exact zero_le
  rw [PMF.bind_apply]
  refine (ENNReal.tsum_le_tsum step).trans ?_
  rw [ENNReal.tsum_mul_left, Pingo.Scores.Proof.tsum_pi_prod w, pow_two, pow_one, mul_assoc, mul_assoc]
  refine mul_le_mul_right ((mul_le_mul_left (b₁ _) _).trans ?_) _
  rw [pow_one, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin ((l + k) * 256) => i.val / 256 = l) fun i => ∑' x, w i x,
    ← prod_filter_mul_prod_filter_not univ fun i : Fin ((l + k) * 256) => i.val / 256 = l, ← mul_assoc]
  refine mul_le_mul' (mul_le_of_le_of_le_one (le_of_eq ?_) (prod_le_one' fun i hi => ?_)) (prod_le_prod' fun i hi => le_of_eq ?_)
  · refine prod_bij (fun c _ => at' c) (fun c _ => ?_) (fun a _ b _ e => Fin.ext (by simpa [at'] using e)) (fun i hi => ?_) fun c _ => ?_
    · have := c.isLt; simp only [at', mem_filter, mem_univ, true_and]; omega
    · have := (mem_filter.1 hi).2
      exact ⟨⟨i % 256, Nat.mod_lt _ (by norm_num)⟩, mem_univ _, Fin.ext (by simp only [at']; omega)⟩
    · have := c.isLt
      rw [Nonce.Rest.var, if_neg (by simp only [at']; omega), if_pos (by simp only [at']; omega)]; rfl
  · simp only [w, (mem_filter.1 hi).2, true_or, if_true]
    exact mass_le _
  · have a := (mem_filter.1 hi).2
    simp only [w, a, false_or, Nonce.Rest.var, if_false]
    rw [tsum_eq_single (z i) fun x hx => if_neg hx, if_pos rfl]

end Refine.Glaze.Third
