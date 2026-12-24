import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Statement.Constraints
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop
namespace Front

variable {E : Type} [Field E]

structure AffOn (s : Set ℕ) (f : (ℕ → E) → E) : Prop where
  aff : ∀ p b, ∃ a c : E, ∀ r, f (Function.update p b r) = a + c * r
  reads : ∀ p p', (∀ b ∈ s, p b = p' b) → f p = f p'

namespace AffOn
variable {s t : Set ℕ} {f g : (ℕ → E) → E}

theorem const (s : Set ℕ) (c : E) : AffOn s (fun _ => c) :=
  ⟨fun _ _ => ⟨c, 0, fun r => by ring⟩, fun _ _ _ => rfl⟩

theorem coord (k : ℕ) : AffOn {k} (fun p : ℕ → E => p k) := by
  refine ⟨fun p b => ?_, fun p p' h => h k rfl⟩
  by_cases h : k = b
  · subst h; exact ⟨0, 1, fun r => by simp⟩
  · exact ⟨p k, 0, fun r => by simp [Function.update_of_ne h]⟩

theorem mono (h : AffOn s f) (hst : s ⊆ t) : AffOn t f :=
  ⟨h.aff, fun p p' hp => h.reads p p' fun b hb => hp b (hst hb)⟩

theorem add (hf : AffOn s f) (hg : AffOn s g) : AffOn s (fun p => f p + g p) := by
  refine ⟨fun p b => ?_, fun p p' h => by rw [hf.reads p p' h, hg.reads p p' h]⟩
  obtain ⟨a, c, h⟩ := hf.aff p b
  obtain ⟨a', c', h'⟩ := hg.aff p b
  exact ⟨a + a', c + c', fun r => by rw [h, h']; ring⟩

theorem update_of_notMem (hf : AffOn s f) {b : ℕ} (hb : b ∉ s) (p : ℕ → E) (r : E) :
    f (Function.update p b r) = f p :=
  hf.reads _ _ fun k hk => Function.update_of_ne (fun e : k = b => hb (e ▸ hk)) _ _

theorem mul (hf : AffOn s f) (hg : AffOn t g) (hd : Disjoint s t) :
    AffOn (s ∪ t) (fun p => f p * g p) := by
  refine ⟨fun p b => ?_, fun p p' h => by
    rw [hf.reads p p' fun b hb => h b (Or.inl hb), hg.reads p p' fun b hb => h b (Or.inr hb)]⟩
  by_cases hb : b ∈ s
  · have hb' : b ∉ t := Set.disjoint_left.1 hd hb
    obtain ⟨a, c, h⟩ := hf.aff p b
    exact ⟨a * g p, c * g p, fun r => by rw [h, hg.update_of_notMem hb']; ring⟩
  · obtain ⟨a, c, h⟩ := hg.aff p b
    exact ⟨f p * a, f p * c, fun r => by rw [h, hf.update_of_notMem hb]; ring⟩

theorem const_mul (hf : AffOn s f) (c : E) : AffOn s (fun p => c * f p) :=
  ((const ∅ c).mul hf (by simp)).mono (by simp)

theorem mul_const (hf : AffOn s f) (c : E) : AffOn s (fun p => f p * c) :=
  (hf.mul (const ∅ c) (by simp)).mono (by simp)

theorem sum {ι : Type} (I : Finset ι) {F : ι → (ℕ → E) → E} (h : ∀ i ∈ I, AffOn s (F i)) :
    AffOn s (fun p => ∑ i ∈ I, F i p) := by
  induction I using Finset.induction_on with
  | empty => simpa using const s (0 : E)
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem comp (hf : AffOn s f) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    AffOn (σ '' s) (fun p => f (fun k => p (σ k))) := by
  refine ⟨fun p b => ?_, fun p p' h => hf.reads _ _ fun b hb => h _ ⟨b, hb, rfl⟩⟩
  by_cases hb : ∃ k, σ k = b
  · obtain ⟨k, rfl⟩ := hb
    obtain ⟨a, c, h⟩ := hf.aff (fun k => p (σ k)) k
    refine ⟨a, c, fun r => ?_⟩
    rw [← h]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (hσ.ne hj)]
  · refine ⟨f (fun k => p (σ k)), 0, fun r => ?_⟩
    rw [zero_mul, add_zero]
    congr 1
    funext j
    exact Function.update_of_ne (fun e => hb ⟨j, e⟩) _ _

theorem drop {n : ℕ} (hf : AffOn (Set.Iio n) f) (m : ℕ) :
    AffOn (Set.Ico m (m + n)) (fun p => f (Iop.drop m p)) :=
  (hf.comp (σ := fun k => m + k) (add_right_injective m)).mono (by
    rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_Iio] at hk
    simp only [Set.mem_Ico]; omega)

theorem prod_range (n : ℕ) {F : ℕ → (ℕ → E) → E} (h : ∀ k, AffOn {k} (F k)) :
    AffOn (Set.Iio n) (fun p => ∏ k ∈ range n, F k p) := by
  induction n with
  | zero => simpa using const (Set.Iio 0) (1 : E)
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    refine (ih.mul (h n) (by simp)).mono ?_
    rintro k (hk | hk)
    · simp only [Set.mem_Iio] at hk ⊢; omega
    · simp only [Set.mem_singleton_iff] at hk; simp [hk]

theorem eqv (n j : ℕ) : AffOn (Set.Iio n) (fun p : ℕ → E => Iop.eqv n p j) := by
  unfold Iop.eqv
  refine prod_range n fun k => ?_
  by_cases h : j.testBit k
  · simpa [h] using coord (E := E) k
  · simpa [h] using (const {k} (1 : E)).add (coord k)

theorem eqPt_right (n : ℕ) (a : ℕ → E) : AffOn (Set.Iio n) (fun p : ℕ → E => eqPt n a p) :=
  prod_range n fun k => (const {k} (1 + a k)).add (coord k)

theorem eqPt_left (n : ℕ) (a : ℕ → E) : AffOn (Set.Iio n) (fun p : ℕ → E => eqPt n p a) :=
  prod_range n fun k => ((const {k} 1).add (coord k)).add (const {k} (a k))

theorem interp [CharP E 2] (hf : AffOn s f) (p : ℕ → E) (b : ℕ) (r : E) :
    f (Function.update p b r) =
      (1 + r) * f (Function.update p b 0) + r * f (Function.update p b 1) := by
  obtain ⟨a, c, h⟩ := hf.aff p b
  rw [h, h, h]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (-(r * a)) * h2

end AffOn

section Count
variable [Fintype E]

theorem card_pos : (0 : ℚ) < Fintype.card E := by exact_mod_cast Fintype.card_pos

theorem chance_of_ncard (U : Set E) {a : ℕ} (hU : U.ncard ≤ a) :
    chance U ≤ (a : ℚ) / Fintype.card E := by
  unfold chance
  exact div_le_div_of_nonneg_right (by exact_mod_cast hU) card_pos.le

theorem chance_roots (p : E[X]) (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) :
    chance {r : E | p.eval r = 0} ≤ (d : ℚ) / Fintype.card E := by
  refine chance_of_ncard _ ?_
  have e : {r : E | p.eval r = 0} = (p.roots.toFinset : Set E) := by
    ext r; simp [hp]
  rw [e, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd)

def ptB {n : ℕ} (d : Fin n → E) (base : ℕ → E) : ℕ → E :=
  fun k => if h : k < n then d ⟨k, h⟩ else base k

omit [Field E] [Fintype E] in
theorem ptB_snoc {n : ℕ} (d : Fin n → E) (r : E) (base : ℕ → E) :
    ptB (Fin.snoc d r : Fin (n + 1) → E) base = Function.update (ptB d base) n r := by
  funext k
  by_cases hk : k = n
  · subst hk
    simp only [ptB, Nat.lt_succ_self, dif_pos, Function.update_self]
    exact Fin.snoc_last (α := fun _ => E) r d
  · rw [Function.update_of_ne hk]
    by_cases h : k < n
    · simp only [ptB, dif_pos h, dif_pos (Nat.lt_succ_of_lt h)]
      exact Fin.snoc_castSucc (α := fun _ => E) r d ⟨k, h⟩
    · simp only [ptB, dif_neg h, dif_neg (show ¬ k < n + 1 by omega)]

omit [Field E] [Fintype E] in
theorem ptB_update {n : ℕ} (d : Fin n → E) (r : E) (base : ℕ → E) :
    ptB d (Function.update base n r) = Function.update (ptB d base) n r := by
  funext k
  by_cases hk : k = n
  · subst hk; simp [ptB]
  · simp only [ptB, Function.update_of_ne hk]

theorem chance_zero_ptB {s : Set ℕ} {f : (ℕ → E) → E} (hf : AffOn s f) :
    ∀ (n : ℕ) (base : ℕ → E), (∃ d : Fin n → E, f (ptB d base) ≠ 0) →
      chance {d : Fin n → E | f (ptB d base) = 0} ≤ (n : ℚ) / Fintype.card E
  | 0, base, ⟨d, hd⟩ => by
    have e : {d : Fin 0 → E | f (ptB d base) = 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun d' h => hd (by rwa [Subsingleton.elim d d'])
    simp [e, chance]
  | n + 1, base, ⟨d, hd⟩ => by
    have hd' : f (ptB (Fin.init d) (Function.update base n (d (Fin.last n)))) ≠ 0 := by
      rw [ptB_update, ← ptB_snoc, Fin.snoc_init_self]; exact hd
    have ih := chance_zero_ptB hf n _ ⟨_, hd'⟩
    have hq := card_pos (E := E)
    have h2 := chance_fst_or_snd_le
      {d' : Fin n → E | f (ptB d' (Function.update base n (d (Fin.last n)))) = 0}
      (fun d' => {r : E | f (Function.update (ptB d' base) n r) = 0}) ih
      (y := (1 : ℕ) / Fintype.card E) (by positivity) (by
        intro d' hd'
        obtain ⟨a, c, h⟩ := hf.aff (ptB d' base) n
        refine chance_of_ncard _ (Set.ncard_le_one_iff_subsingleton.2 ?_)
        intro r hr r' hr'
        simp only [Set.mem_ofPred_eq, h] at hr hr'
        by_contra hne
        have hc : c = 0 := by
          have : c * (r - r') = 0 := by linear_combination hr - hr'
          exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
        apply hd'
        simp only [Set.mem_ofPred_eq, ptB_update, h]
        rw [hc] at hr ⊢
        simpa using hr)
    refine le_trans (OpFrame.chance_le_of_injOn
      (fun d' : Fin (n + 1) → E => ((Fin.init d' : Fin n → E), d' (Fin.last n))) ?_ ?_ ?_)
      (h2.trans (le_of_eq ?_))
    · intro d' h
      refine Or.inr ?_
      simp only [Set.mem_ofPred_eq] at h ⊢
      rw [← ptB_snoc, Fin.snoc_init_self]; exact h
    · intro d₁ _ d₂ _ h
      simp only [Prod.mk.injEq] at h
      rw [← Fin.snoc_init_self d₁, ← Fin.snoc_init_self d₂, h.1, h.2]
    · simp [pow_succ]
    · push_cast; ring

theorem chance_zero {n : ℕ} {f : (ℕ → E) → E} (hf : AffOn (Set.Iio n) f) (h : ∃ p, f p ≠ 0) :
    chance {d : Fin n → E | f (pt0 d) = 0} ≤ (n : ℚ) / Fintype.card E := by
  obtain ⟨p, hp⟩ := h
  refine chance_zero_ptB hf n 0 ⟨fun k => p k, ?_⟩
  rwa [hf.reads _ p fun b hb => by simp only [Set.mem_Iio] at hb; simp [ptB, hb]]

end Count

theorem sum_pow_succ {V : Type} [AddCommMonoid V] (k : ℕ) (F : ℕ → V) :
    ∑ u ∈ range (2 ^ (k + 1)), F u = ∑ u ∈ range (2 ^ k), (F u + F (2 ^ k + u)) := by
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_add_distrib]

theorem sum_mul_range {V : Type} [AddCommMonoid V] (a b : ℕ) (F : ℕ → V) :
    ∑ x ∈ range (a * b), F x = ∑ h ∈ range b, ∑ l ∈ range a, F (a * h + l) := by
  induction b with
  | zero => simp
  | succ b ih => rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem testBit_low {k u : ℕ} (hu : u < 2 ^ k) : u.testBit k = false :=
  Nat.testBit_lt_two_pow hu

theorem testBit_high {k u : ℕ} (hu : u < 2 ^ k) : (2 ^ k + u).testBit k = true := by
  rw [Nat.testBit_two_pow_add_eq, testBit_low hu]; rfl

theorem testBit_add_lt {k b : ℕ} (u : ℕ) (hb : b < k) : (2 ^ k + u).testBit b = u.testBit b :=
  Nat.testBit_two_pow_add_gt hb u

theorem eqv_congr {n : ℕ} {p p' : ℕ → E} (h : ∀ b < n, p b = p' b) (j : ℕ) :
    eqv n p j = eqv n p' j := (AffOn.eqv n j).reads p p' h

theorem eqv_low {k u : ℕ} (hu : u < 2 ^ k) (p : ℕ → E) :
    eqv (k + 1) p u = eqv k p u * (1 + p k) := by
  simp [eqv, Finset.prod_range_succ, testBit_low hu]

theorem eqv_high {k u : ℕ} (hu : u < 2 ^ k) (p : ℕ → E) :
    eqv (k + 1) p (2 ^ k + u) = eqv k p u * p k := by
  simp only [eqv, Finset.prod_range_succ, testBit_high hu, if_true]
  congr 1
  exact Finset.prod_congr rfl fun b hb => by rw [testBit_add_lt u (Finset.mem_range.1 hb)]

theorem sum_eqv_pad {m n : ℕ} (hmn : m ≤ n) {P y : ℕ → E} (h1 : ∀ b < m, P b = y b)
    (h0 : ∀ b, m ≤ b → b < n → P b = 0) (F : ℕ → E) :
    ∑ u ∈ range (2 ^ n), eqv n P u * F u = ∑ u ∈ range (2 ^ m), eqv m y u * F u := by
  induction n, hmn using Nat.le_induction with
  | base => exact Finset.sum_congr rfl fun u _ => by rw [eqv_congr h1]
  | succ n hmn ih =>
    rw [sum_pow_succ, ← ih fun b hb hb' => h0 b hb (by omega)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [eqv_low (Finset.mem_range.1 hu), eqv_high (Finset.mem_range.1 hu), h0 n hmn (by omega)]
    ring

section Two
variable [CharP E 2]

theorem one_add_one : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1

theorem eqPt_bits (n : ℕ) (a : ℕ → E) (y : ℕ) : eqPt n a (bitsOf y) = eqv n a y := by
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases h : y.testBit b
  · simp only [bitsOf, h, if_true]; linear_combination one_add_one (E := E)
  · simp [bitsOf, h]

theorem eqv_bits {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    eqv n (bitsOf x : ℕ → E) y = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun b _ => ?_
    by_cases h : x.testBit b <;> simp [bitsOf, h]
  · obtain ⟨b, hb⟩ := Nat.exists_testBit_ne_of_ne h
    have hbn : b < n := by
      by_contra hc
      have h2 : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact hb (by rw [testBit_low (hx.trans_le h2), testBit_low (hy.trans_le h2)])
    refine Finset.prod_eq_zero (Finset.mem_range.2 hbn) ?_
    by_cases h1 : x.testBit b <;> by_cases h2 : y.testBit b <;> simp_all [bitsOf, one_add_one]

theorem sum_eqv_bits {n x : ℕ} (hx : x < 2 ^ n) (F : ℕ → E) :
    ∑ y ∈ range (2 ^ n), eqv n (bitsOf x) y * F y = F x := by
  rw [Finset.sum_eq_single x]
  · simp [eqv_bits hx hx]
  · intro y hy hne
    simp [eqv_bits hx (Finset.mem_range.1 hy), hne.symm]
  · intro h; exact absurd (Finset.mem_range.2 hx) h

end Two

theorem mixPt_zero (u : ℕ) (p : ℕ → E) : Sys.mixPt 0 u p = p := by
  funext b; simp [Sys.mixPt]

theorem mixPt_update (k u : ℕ) (p : ℕ → E) (r : E) :
    Sys.mixPt k u (Function.update p k r) = Function.update (Sys.mixPt k u p) k r := by
  funext b
  by_cases h : b = k
  · subst h; simp [Sys.mixPt]
  · simp [Sys.mixPt, Function.update_of_ne h]

theorem mixPt_low {k u : ℕ} (hu : u < 2 ^ k) (p : ℕ → E) :
    Sys.mixPt (k + 1) u p = Function.update (Sys.mixPt k u p) k 0 := by
  funext b
  by_cases h : b = k
  · subst h; simp [Sys.mixPt, bitsOf, testBit_low hu]
  · simp only [Sys.mixPt, Function.update_of_ne h, show b < k + 1 ↔ b < k by omega]

theorem mixPt_high {k u : ℕ} (hu : u < 2 ^ k) (p : ℕ → E) :
    Sys.mixPt (k + 1) (2 ^ k + u) p = Function.update (Sys.mixPt k u p) k 1 := by
  funext b
  by_cases h : b = k
  · subst h; simp [Sys.mixPt, bitsOf, testBit_high hu]
  · simp only [Sys.mixPt, Function.update_of_ne h, show b < k + 1 ↔ b < k by omega]
    split_ifs with hb
    · simp only [bitsOf, testBit_add_lt u hb]
    · rfl

theorem AffOn.extends [CharP E 2] {n : ℕ} {f : (ℕ → E) → E} (hf : AffOn (Set.Iio n) f)
    (p : ℕ → E) : f p = ∑ y ∈ range (2 ^ n), Iop.eqv n p y * f (bitsOf y) := by
  have key : ∀ k, f p = ∑ u ∈ range (2 ^ k), Iop.eqv k p u * f (Sys.mixPt k u p) := by
    intro k
    induction k with
    | zero => simp [Iop.eqv, mixPt_zero]
    | succ k ih =>
      rw [ih, sum_pow_succ]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu := Finset.mem_range.1 hu
      have e : Sys.mixPt k u p = Function.update (Sys.mixPt k u p) k (p k) := by
        rw [← mixPt_update, Function.update_eq_self]
      rw [eqv_low hu, eqv_high hu, mixPt_low hu, mixPt_high hu]
      conv_lhs => rw [e, hf.interp]
      ring
  rw [key n]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hf.reads (Sys.mixPt n u p) (bitsOf u) fun b hb => by
    simp only [Set.mem_Iio] at hb; simp [Sys.mixPt, hb]]

end Front
end Aggregate.Iop
