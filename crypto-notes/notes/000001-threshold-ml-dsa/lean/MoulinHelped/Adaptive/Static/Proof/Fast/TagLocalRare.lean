-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagLocalRare`.
import Moulin.Proof.Majority.Alg.Field
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgRoots
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalKey
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
attribute [local irreducible] instFintypeF4 instFintypeF8

def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0
theorem ite_ind (p : Prop) {_ : Decidable p} : (if p then 1 else 0) = ind p := by unfold ind; congr
def Few {A : Type} (n : ℕ) (p : A → Prop) : Prop := ∃ Z : Finset A, #Z ≤ n ∧ ∀ a, p a → a ∈ Z
theorem Few.of {A : Type} [Fintype A] {n : ℕ} {p : A → Prop} {_ : DecidablePred p} (h : #{a | p a} ≤ n) : Few n p :=
  ⟨_, h, fun _ ha => mem_filter.2 ⟨mem_univ _, ha⟩⟩
theorem Few.mono {A : Type} {n : ℕ} {p p' : A → Prop} (h : Few n p) (sub : ∀ a, p' a → p a) : Few n p' :=
  let ⟨Z, h1, h2⟩ := h; ⟨Z, h1, fun a ha => h2 a (sub a ha)⟩
section
variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {x y : ℝ≥0∞}
theorem chance {p : A → Prop} {n : ℕ} (h : Few n p) : avg (unif A) (fun a => ind (p a)) ≤ n / Fintype.card A := by
  obtain ⟨Z, h1, h2⟩ := h
  refine le_trans (Up.mean_mono _ (g' := fun a => if a ∈ Z then 1 else 0) fun a _ => ?_) ?_
  · unfold ind; split_ifs with c c'
    exacts [le_rfl, absurd (h2 a c) c', zero_le, le_rfl]
  · rw [Up.mean_unif, sum_boole, mul_comm, ← div_eq_mul_inv, filter_mem_eq_inter, univ_inter]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 h1) _
theorem chance_or {q : A → Prop} (p p' : A → Prop) (sub : ∀ a, q a → p a ∨ p' a) (h : avg (unif A) (fun a => ind (p a)) ≤ x)
    (h' : avg (unif A) (fun a => ind (p' a)) ≤ y) : avg (unif A) (fun a => ind (q a)) ≤ x + y := by
  refine le_trans (Up.mean_mono _ fun a _ => ?_) ((Up.mean_add ..).trans_le (add_le_add h h'))
  have := sub a
  by_cases c : p a <;> by_cases c' : p' a <;> by_cases c'' : q a <;> simp_all [ind]
theorem chance_fst {φ : A × B → ℝ≥0∞} (h : ∀ b, avg (unif A) (fun a => φ (a, b)) ≤ x) : avg (unif (A × B)) φ ≤ x := by
  rw [Up.mean_unif_prod, Up.mean_comm]; exact Up.mean_le _ fun b _ => h b
theorem chance_snd {φ : A × B → ℝ≥0∞} (h : ∀ a, avg (unif B) (fun b => φ (a, b)) ≤ x) : avg (unif (A × B)) φ ≤ x := by
  rw [Up.mean_unif_prod]; exact Up.mean_le _ fun a _ => h a
theorem chance_none {p : A → Prop} (h : ∀ a, ¬ p a) : avg (unif A) (fun a => ind (p a)) ≤ x :=
  Up.mean_le _ fun a _ => by rw [ind, if_neg (h a)]; exact zero_le
end
theorem few_line {K : Type} [_root_.Field K] [Fintype K] (α : K) {β : K} (hβ : β ≠ 0) : Few 1 fun a => α + a * β = 0 :=
  .of (card_le_one.2 fun _ ha _ hb => mul_right_cancel₀ hβ (add_left_cancel ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)))
theorem frac {n d x k : ℕ} (hd : d ≠ 0) (h : n * 2 ^ k ≤ x * d) : (n : ℝ≥0∞) / d ≤ x / 2 ^ k := by
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.2 hd) (ENNReal.natCast_ne_top d), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
  exact_mod_cast h
theorem chance4 {p : Kp → Prop} {n : ℕ} (x k : ℕ) (h : Few n p) (hn : n * 2 ^ k ≤ x * Moulin.P ^ 8) :
    avg (unif Kp) (fun a => ind (p a)) ≤ x / 2 ^ k :=
  (chance h).trans (by rw [card_F4]; exact frac (by norm_num) hn)
theorem chance8 {p : Kq → Prop} {n : ℕ} (x k : ℕ) (h : Few n p) (hn : n * 2 ^ k ≤ x * q ^ 16) :
    avg (unif Kq) (fun a => ind (p a)) ≤ x / 2 ^ k :=
  (chance h).trans (by rw [card_F8]; exact frac (by norm_num [q]) hn)
theorem parts (x y k j : ℕ) (h : (x + y) * 2 ^ j ≤ 1 * 2 ^ k) : ((x : ℕ) : ℝ≥0∞) / 2 ^ k + (y : ℕ) / 2 ^ k ≤ 1 / 2 ^ j := by
  rw [← ENNReal.add_div, ← Nat.cast_add]
  exact_mod_cast frac (d := 2 ^ k) (by positivity) h
theorem few_root {K : Type} [_root_.Field K] {n : ℕ} {B c : K → K} {d : K}
    (h : d ≠ 0 ∨ Few n (B · = 0) ∨ Few n (c · = 0)) : Few (n + 1) fun r => r = 0 ∨ B r = 0 ∧ d = 0 ∧ c r = 0 := by
  have key (h : Few n fun r => B r = 0 ∧ d = 0 ∧ c r = 0) : Few (n + 1) fun r => r = 0 ∨ B r = 0 ∧ d = 0 ∧ c r = 0 :=
    let ⟨Z, h1, h2⟩ := h
    ⟨insert 0 Z, (card_insert_le 0 Z).trans (by omega), fun r hr => mem_insert.2 (hr.imp_right (h2 r))⟩
  rcases h with h | h | h
  exacts [key ⟨∅, Nat.zero_le _, fun r x => absurd x.2.1 h⟩, key (h.mono fun r x => x.1), key (h.mono fun r x => x.2.2)]

variable (r : Elt) (v : Vals)
theorem less_eq (ε r : Elt) (y : ℕ → Elt) : ε - combineBy r y = ε + combineBy r fun b => -1 * y b := by rw [weighedBy_mul]; ring
theorem cat_narrow (n : ℕ × ℕ) (x : Vals) (ε : Elt) (g : ℕ) : (¬ g < n.1 → ε.1 = 0 → (cat n x (narrow ε) g).1 = 0) ∧
    (¬ g < n.2 → ε.2 = 0 → (cat n x (narrow ε) g).2 = 0) := by
  refine ⟨fun c h => ?_, fun c h => ?_⟩ <;>
    simp only [cat, if_neg c, narrow, h, map_zero, nth_eq, Pi.zero_apply, dite_eq_ite, ite_self]
theorem root_rare (x v : Vals) (ε r₀ : Elt) : avg (unif Elt) (fun δ => if Root (errors x v ε) (r₀ + δ) then 1 else 0) ≤ 1 / 2 ^ 341 := by
  generalize he : errors x v ε = e
  have hε : wide (skip (5912, 2608) e) = ε := by rw [← he, errors, skip_cat, wide_narrow]
  simp only [ite_ind]
  refine (Up.mean_unif_add' r₀ fun r => ind (Root e r)).trans_le (le_trans (chance_or _ _ (fun _ => id) (chance_fst fun b => ?_)
    (chance_snd fun a => ?_)) (parts 31 1 346 341 (by decide +kernel)))
  · by_cases d : Dirty4 e
    swap
    · exact chance_none fun a h => d h.1
    refine chance4 31 346 ((few_root (n := 369) (B := fun a => (combineBy (a, b) (shareBlock e)).1) (d := (tagKey e).1)
      (c := fun a => (wide (skip (5912, 2608) e) - combineBy (a, b) (tagAt e)).1) ?_).mono fun a h => h.2) (by norm_num)
    by_contra no
    obtain ⟨n1, n2, n3⟩ := not_or.1 no |>.imp id not_or.1
    have h2 : ∀ k < 369, (shareBlock e k).1 = 0 := by
      by_contra c; push Not at c
      exact n2 ((Few.of (coin_roots_fst 0 (shareBlock e) b (.inr c))).mono fun a h => by rwa [zero_add])
    have h3 : ε.1 = 0 ∧ ∀ k < 369, (tagAt e k).1 = 0 := by
      by_contra c
      refine n3 ((Few.of (coin_roots_fst ε (fun k => -1 * tagAt e k) b (by_contra fun z => c ?_))).mono fun a h => by
        rwa [hε, less_eq] at h)
      push Not at z
      exact ⟨z.1, fun k hk => by simpa using z.2 k hk⟩
    obtain ⟨g, hg⟩ := d
    refine hg (if c : g < 5912 then (record_zero_fst e).2 ⟨h2, not_not.1 n1, h3.2⟩ g c else ?_)
    rw [← he]; exact (cat_narrow (5912, 2608) _ ε g).1 c h3.1
  · by_cases d : Dirty8 e
    swap
    · exact chance_none fun a h => d h.1
    refine chance8 1 346 ((few_root (n := 81) (B := fun b => (combineBy (a, b) (shareBlock e)).2) (d := (tagKey e).2)
      (c := fun b => (wide (skip (5912, 2608) e) - combineBy (a, b) (tagAt e)).2) ?_).mono fun a h => h.2) (by norm_num [q])
    by_contra no
    obtain ⟨n1, n2, n3⟩ := not_or.1 no |>.imp id not_or.1
    have h2 : ∀ k < 81, (shareBlock e k).2 = 0 := by
      by_contra c; push Not at c
      exact n2 ((Few.of (coin_roots_snd 0 (shareBlock e) a (.inr c))).mono fun a h => by rwa [zero_add])
    have h3 : ε.2 = 0 ∧ ∀ k < 81, (tagAt e k).2 = 0 := by
      by_contra c
      refine n3 ((Few.of (coin_roots_snd ε (fun k => -1 * tagAt e k) a (by_contra fun z => c ?_))).mono fun a h => by
        rwa [hε, less_eq] at h)
      push Not at z
      exact ⟨z.1, fun k hk => by simpa using z.2 k hk⟩
    obtain ⟨g, hg⟩ := d
    refine hg (if c : g < 2608 then (record_zero_snd e).2 ⟨h2, not_not.1 n1, h3.2⟩ g c else ?_)
    rw [← he]; exact (cat_narrow (5912, 2608) _ ε g).2 c h3.1
theorem x_rare (hv : cut (2944, 1280) v = v) (e : Vals) (h : ¬ Root e r) : avg (unif (Elt × Elt)) (fun κ =>
    if Dirty4 e ∧ (xOf κ.1 κ.2 v e r).1 = 0 ∨ Dirty8 e ∧ (xOf κ.1 κ.2 v e r).2 = 0 then 1 else 0) ≤ 1 / 2 ^ 346 := by
  obtain ⟨n4, n8⟩ := not_or.1 h
  simp only [ite_ind, xOf_affine _ _ r v hv]
  generalize wide (skip (5912, 2608) e) - combineBy r (tagAt e) = c at n4 n8 ⊢
  generalize combineBy r (shareBlock e) = B at n4 n8 ⊢
  generalize combineBy r (shareBlock v) = V
  generalize tagKey e = k at n4 n8 ⊢
  refine le_trans (chance_or _ _ (fun _ => id) ?_ ?_) (parts 1 1 347 346 (by decide +kernel))
  · by_cases d : Dirty4 e
    swap
    · exact chance_none fun a h => d h.1
    obtain ⟨r0, no⟩ := not_or.1 fun c => n4 ⟨d, c⟩
    by_cases hB : B.1 = 0
    · by_cases hk : k.1 = 0
      · exact chance_none fun a h => no ⟨hB, hk, by simpa [hB, hk] using h.2⟩
      · exact chance_snd fun tk => chance_fst fun b => chance4 1 347 ((few_line (c + k * (V + B) + tk * B).1 (mul_ne_zero hk r0)).mono
          fun a ha => ha.2) (by norm_num)
    · exact chance_fst fun v₀ => chance_fst fun b => chance4 1 347 ((few_line (c + k * (V + B) + v₀ * (k * r)).1 hB).mono
        fun a ha => (add_right_comm ..).trans ha.2) (by norm_num)
  · by_cases d : Dirty8 e
    swap
    · exact chance_none fun a h => d h.1
    obtain ⟨r0, no⟩ := not_or.1 fun c => n8 ⟨d, c⟩
    by_cases hB : B.2 = 0
    · by_cases hk : k.2 = 0
      · exact chance_none fun a h => no ⟨hB, hk, by simpa [hB, hk] using h.2⟩
      · exact chance_snd fun tk => chance_snd fun b => chance8 1 347 ((few_line (c + k * (V + B) + tk * B).2 (mul_ne_zero hk r0)).mono
          fun a ha => ha.2) (by norm_num [q])
    · exact chance_fst fun v₀ => chance_snd fun b => chance8 1 347 ((few_line (c + k * (V + B) + v₀ * (k * r)).2 hB).mono
        fun a ha => (add_right_comm ..).trans ha.2) (by norm_num [q])
def elements : (Fin 128 → Twin) →+ (Fin 8 → Elt) := .mk' (fun u k => element (nth u) k) fun u w => funext fun k => by
  rw [Pi.add_apply, ← element_add]
  refine congrArg (element · _) (funext fun i => ?_)
  simp only [nth_eq, Pi.add_apply]; split_ifs <;> simp
theorem mean_elements (φ : (Fin 8 → Elt) → ℝ≥0∞) :
    avg (unif (Fin 128 → Twin)) (fun u => φ fun k => element (nth u) k) = avg (unif (Fin 8 → Elt)) φ := by
  refine Up.mean_unif_onto elements (fun y => ⟨fun i => row (nth y) i, funext fun k => ?_⟩) φ
  have e : nth (fun i : Fin 128 => row (nth y) i) = row (nth y) := funext fun i => by
    rw [nth_eq]; split_ifs with c
    · rfl
    · exact Prod.ext ((row_fst ..).trans (if_neg (by omega))).symm ((row_snd ..).trans (if_neg c)).symm
  show element (nth fun i : Fin 128 => row (nth y) i) k = y k
  rw [e, element_row _ k.2, nth_fin]
theorem test_rare (hand : Prop) (e : Vals) (c : Elt) : avg (unif (Fin 128 → Twin)) (fun u => let z := c + element (picked hand 5 e (nth u)) 5
    if Dirty4 e ∧ z.1 = 0 ∨ Dirty8 e ∧ z.2 = 0 then 1 else 0) ≤ 1 / 2 ^ 346 := by
  let φ (y : Elt) : ℝ≥0∞ := ind (c.1 + y.1 * 1 = 0 ∨ c.2 + y.2 * 1 = 0)
  have h1 := mean_elements fun y => φ (y 5)
  have h2 := Up.mean_unif_onto (Pi.evalAddMonoidHom (fun _ : Fin 8 => Elt) 5) (Function.surjective_eval 5) φ
  refine le_trans (Up.mean_mono _ fun u _ => ?_) ((h1.trans h2).trans_le (le_trans (chance_or _ _ (fun _ => id)
    (chance_fst fun b => chance4 1 347 (few_line c.1 one_ne_zero) (by norm_num))
    (chance_snd fun a => chance8 1 347 (few_line c.2 one_ne_zero) (by norm_num [q]))) (parts 1 1 347 346 (by decide +kernel))))
  simp only [φ, ind, picked, only_eq, element_row _ (show 5 < 8 by decide), mul_one]
  split_ifs with h h' <;> first | exact le_rfl | exact zero_le | skip
  all_goals simp_all

section
open Polynomial
variable {ι V : Type} [AddCommGroup V] [Module Twin V] {x : ι → ℕ} {s : Finset ι}
theorem basis_eval {K : Type} [_root_.Field K] {v : ι → K} (hv : Set.InjOn v s) {f : ℕ} (hf : #s = f + 1) {a : ι} (ha : a ∈ s)
    (e : K) : (Lagrange.basis s v a).eval e = ∑ k ∈ range (f + 1), e ^ k * (Lagrange.basis s v a).coeff k := by
  rw [eval_eq_sum_range' (n := f + 1) (by rw [Lagrange.natDegree_basis hv ha]; omega)]
  exact sum_congr rfl fun k _ => mul_comm ..
theorem through_curve' (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : #s = f + 1) (v : ι → V) (e : ℕ) :
    MoulinMajority.through x s v e = curve f (fun k => ∑ a ∈ s, coefW x s k a • v a) e := by
  have hw (a) (ha : a ∈ s) : MoulinMajority.weight x s a e = ∑ k ∈ range (f + 1), (e : Twin) ^ k * coefW x s k a := by
    refine Prod.ext ?_ ?_
    · rw [weight_fst, basis_eval (injOn_P hx h128) hf ha, Prod.fst_sum]; rfl
    · rw [weight_snd, basis_eval (injOn_q hx h128) hf ha, Prod.snd_sum]; rfl
  rw [MoulinMajority.through, curve, sum_congr rfl fun a ha => by rw [hw a ha, sum_smul], sum_comm]
  exact sum_congr rfl fun k _ => by rw [smul_sum]; exact sum_congr rfl fun a _ => mul_smul ..
theorem misfit (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : f + 1 ≤ #s) {m : ι → Vals} (n : ℕ × ℕ)
    (h : ¬ ∃ c, ∀ j ∈ s, cut n (m j) = curve f c (x j)) :
    ∃ e : Vals, cut n e ≠ 0 ∧ ∀ r, (∃ y, ∀ j ∈ s, fitSum n r (m j) = curve f y (x j)) → wide (fitSum n r e) = 0 := by
  obtain ⟨K, hK, hc⟩ := exists_subset_card_eq hf
  have hxK : Set.InjOn x K := hx.mono hK
  have hK8 : ∀ a ∈ K, x a ≤ 128 := fun a ha => h128 a (hK ha)
  let c (k : ℕ) : Vals := ∑ a ∈ K, coefW x K k a • m a
  have rows (r y) (hy : ∀ j ∈ s, fitSum n r (m j) = curve f y (x j)) (e : ℕ) : fitSum n r (curve f c e) = curve f y e := by
    rw [← through_curve' hxK hK8 hc, ← through_curve hxK hK8 hc.ge y e, ← fitSumL_apply, MoulinMajority.through, MoulinMajority.through, map_sum]
    exact sum_congr rfl fun a ha => by rw [map_smul, fitSumL_apply, hy a (hK ha)]
  have : ∃ j ∈ s, cut n (m j) ≠ cut n (curve f c (x j)) := by
    by_contra on; push Not at on
    exact h ⟨fun k => cut n (c k), fun j hj => by rw [on j hj, ← cutL_apply]; simp only [curve, map_sum, map_smul, cutL_apply]⟩
  obtain ⟨j, hj, ne⟩ := this
  refine ⟨m j - curve f c (x j), fun he => ne ?_, fun r ⟨y, hy⟩ => ?_⟩
  · rwa [← cutL_apply, map_sub, sub_eq_zero] at he
  · rw [← fitSumL_apply, map_sub, fitSumL_apply, fitSumL_apply, hy j hj, rows r y hy, sub_self, wide_zero]
end
theorem hidden_rare {ι : Type} {x : ι → ℕ} {s : Finset ι} (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) {f : ℕ} (hf : f + 1 ≤ #s)
    (m : ι → Vals) (r₀ : Elt) : avg (unif Elt) (fun δ => if Hidden x s f m (r₀ + δ) then 1 else 0) ≤ 5 / 2 ^ 341 := by
  simp only [ite_ind]
  by_cases h : Fitted x s f m
  · exact chance_none fun δ y => y.1 h
  obtain ⟨e, he, root⟩ := misfit hx h128 hf (5960, 2704) h
  refine (Up.mean_unif_add' r₀ fun r => ind (Hidden x s f m r)).trans_le (show _ ≤ ((5 : ℕ) : ℝ≥0∞) / 2 ^ 341 from ?_)
  by_cases c : ∃ k < 5960, (e k).1 ≠ 0
  · exact chance_fst fun b => chance4 5 341 ((Few.of (fitSum_roots4 (5960, 2704) b e (.inl c))).mono fun a ha =>
      congrArg Prod.fst (root _ ha.2)) (by norm_num)
  · have c' : ∃ k < 2704, (e k).2 ≠ 0 := by
      by_contra c'
      push Not at c c'
      refine he (funext fun k => Prod.ext ?_ ?_)
      · show (if k < 5960 then _ else _) = (0 : Fp); split_ifs with h; exacts [c k h, rfl]
      · show (if k < 2704 then _ else _) = (0 : Fq); split_ifs with h; exacts [c' k h, rfl]
    exact chance_snd fun a => chance8 5 341 ((Few.of (fitSum_roots8 (5960, 2704) a e (.inl c'))).mono fun b hb =>
      congrArg Prod.snd (root _ hb.2)) (by norm_num [q])
end MoulinHelped.Adaptive.Tags
