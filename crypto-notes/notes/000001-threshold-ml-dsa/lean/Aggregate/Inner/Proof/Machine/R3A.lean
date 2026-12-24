import Aggregate.Inner.Proof.Verifier.Sum
import Aggregate.Inner.Statement.Machine
open Aggregate.Iop.Front

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.R3

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum

section Frame
variable {S T : Type} {κ : ENNReal}

theorem all_bind {R : T → Prop} (p : Prot S) {q : S → Prot T} (h : ∀ s, Doomed κ R (q s)) :
    Doomed κ R (p.bind q) :=
  Doomed.bind (R := fun _ => False) (fun s _ => h s) (doomed_of_false κ p)

theorem all_draw {R : S → Prop} {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S}
    (h : ∀ c, Doomed κ R (k c)) : Doomed κ R (draw C k) :=
  doomed_chal_of_bad ∅ (by simp [Pr]) fun c _ => h c

theorem nd_all_draw {δ : ℚ} {R : S → Prop} {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S}
    (h0 : 0 ≤ δ) (h1 : δ < 1) (h : ∀ c, ¬ Doomed (ENNReal.ofReal δ) R (k c)) :
    ¬ Doomed (ENNReal.ofReal δ) R (draw C k) :=
  nd_draw Set.univ h0 (by rw [chance_univ]; exact h1) fun c _ => h c

end Frame

variable {E : Type} [Field E]

def ext (n : ℕ) (T : ℕ → E) (p : ℕ → E) : E := ∑ x ∈ range (2 ^ n), eqv n p x * T x

theorem aff_ext' (n : ℕ) (T : ℕ → E) : AffOn (Set.Iio n) (ext n T) := aff_ext1 n T

theorem ext_congr {n : ℕ} {T T' : ℕ → E} {p p' : ℕ → E} (hp : ∀ b < n, p b = p' b)
    (hT : ∀ x < 2 ^ n, T x = T' x) : ext n T p = ext n T' p' :=
  sum_congr rfl fun x hx => by rw [eqv_congr hp, hT x (mem_range.1 hx)]

theorem ext_add (a b : ℕ) (T p : ℕ → E) : ext (a + b) T p =
    ∑ h ∈ range (2 ^ b), eqv b (drop a p) h * ext a (fun l => T (2 ^ a * h + l)) p := by
  unfold ext
  rw [sum_eqv_add]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by unfold drop; ring

def half (m y : ℕ) : Fin 2 := if y < 2 ^ m then 0 else 1

theorem extHalves_flat (m : ℕ) (p : ℕ → E) (T : Fin 2 → ℕ → E) :
    extHalves m p (p m) T = ext (m + 1) (fun y => T (half m y) (y % 2 ^ m)) p := by
  unfold extHalves ext
  rw [sum_pow_succ]
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_range.1 hu
  rw [eqv_low hu, eqv_high hu]
  have h1 : half m u = 0 := if_pos hu
  have h2 : half m (2 ^ m + u) = 1 := if_neg (by omega)
  simp only [h1, h2, Nat.add_mod_left, Nat.mod_eq_of_lt hu]
  ring

theorem prod_mul_range (a b : ℕ) (F : ℕ → E) :
    ∏ x ∈ range (a * b), F x = ∏ h ∈ range b, ∏ l ∈ range a, F (a * h + l) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ]

def lift (m la : ℕ) (B : ℕ → E) : ℕ → E := fun x => ∏ j ∈ range (2 ^ la), B (2 ^ m * j + x)

theorem lift_lift (m a b : ℕ) (B : ℕ → E) : lift m a (lift (m + a) b B) = lift m (a + b) B := by
  funext x
  unfold lift
  rw [pow_add 2 a b, prod_mul_range, prod_comm]
  exact prod_congr rfl fun h _ => prod_congr rfl fun l _ => by congr 1; rw [pow_add]; ring

variable [CharP E 2]

theorem ext_bits {n x : ℕ} (hx : x < 2 ^ n) {P : ℕ → E} (h : ∀ k < n, P k = bitsOf x k)
    (T : ℕ → E) : ext n T P = T x := sum_eqv_of_bits hx h T

theorem add_eq_zero' {a b : E} : a + b = 0 ↔ a = b := CharTwo.add_eq_zero

theorem add_frob (a b : E) (i : ℕ) : (a + b) ^ 2 ^ i = a ^ 2 ^ i + b ^ 2 ^ i :=
  add_pow_char_pow a b 2 i

theorem sum_frob {α : Type} (s : Finset α) (f : α → E) (i : ℕ) :
    (∑ x ∈ s, f x) ^ 2 ^ i = ∑ x ∈ s, f x ^ 2 ^ i := sum_pow_char_pow 2 i s f

theorem eqv_frob (n : ℕ) (p : ℕ → E) (x i : ℕ) :
    eqv n p x ^ 2 ^ i = eqv n (fun k => p k ^ 2 ^ i) x := by
  unfold eqv
  rw [← prod_pow]
  refine prod_congr rfl fun b _ => ?_
  split
  · rfl
  · rw [add_frob, one_pow]

theorem ext_frob (n : ℕ) (T p : ℕ → E) (i : ℕ) :
    ext n T p ^ 2 ^ i = ext n (fun x => T x ^ 2 ^ i) fun k => p k ^ 2 ^ i := by
  unfold ext
  rw [sum_frob]
  exact sum_congr rfl fun x _ => by rw [mul_pow, eqv_frob]

theorem hor_range (g : E) : ∀ (m : ℕ) (f : ℕ → E),
    hor g ((List.range m).map f) = ∑ i ∈ range m, g ^ (2 ^ i - 1) * f i ^ 2 ^ i
  | 0, f => by simp [hor]
  | m + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hor, hor_range g m, sum_range_succ']
    have h := sum_frob (range m) (fun i => g ^ (2 ^ i - 1) * (f ∘ Nat.succ) i ^ 2 ^ i) 1
    rw [pow_one] at h
    rw [h, mul_sum, add_comm]
    simp only [pow_zero, Nat.sub_self, pow_one, one_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have e : 2 ^ (i + 1) - 1 = (2 ^ i - 1) * 2 + 1 := by
      have := Nat.one_le_two_pow (n := i)
      rw [pow_succ]; omega
    rw [e, mul_pow, ← pow_mul, ← pow_mul, pow_succ g, pow_succ 2 i]
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring

variable [Fintype E]

theorem root2_sq (x : E) : root2 x ^ 2 = x := by
  unfold root2
  obtain ⟨n, -, hn⟩ := FiniteField.card E 2
  rw [← pow_mul]
  have : Fintype.card E / 2 * 2 = Fintype.card E := by
    refine Nat.div_mul_cancel ?_
    rw [hn]; exact dvd_pow_self 2 n.ne_zero
  rw [this, FiniteField.pow_card]

theorem root2_iter (i : ℕ) : ∀ x : E, (root2^[i] x) ^ 2 ^ i = x := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro x
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, root2_sq, ih]

omit [CharP E 2] in
theorem small {d : ℕ} (hd : d ≤ 2 ^ 22) {κ : ℚ} (h : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ) :
    (d : ℚ) / Fintype.card E ≤ κ :=
  le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) (Front.card_pos (E := E)).le) h

omit [CharP E 2] in
theorem lt_one {δ : ℚ} (h : δ < 1 - 1 / (Fintype.card E : ℚ)) : δ < 1 := by
  have : (0 : ℚ) < 1 / (Fintype.card E : ℚ) := one_div_pos.2 (Front.card_pos (E := E))
  linarith

omit [CharP E 2] in
theorem chance_monomials (m : ℕ) (e : ℕ → ℕ) (c : ℕ → E) (d : ℕ) (he : ∀ i < m, e i ≤ d)
    (hinj : ∀ i < m, ∀ j < m, e i = e j → i = j) {i₀ : ℕ} (h0 : i₀ < m) (hc : c i₀ ≠ 0) :
    Compressed.chance {g : E | ∑ i ∈ range m, g ^ e i * c i = 0} ≤ (d : ℚ) / Fintype.card E := by
  have h := Front.chance_roots (∑ i ∈ range m, C (c i) * X ^ e i : E[X]) (d := d) ?_ ?_
  · refine le_trans (le_of_eq ?_) h
    congr 1
    ext g
    simp only [Set.mem_setOf_eq, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  · intro hz
    have := congrArg (fun q => q.coeff (e i₀)) hz
    simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [sum_eq_single i₀] at this
    · simp [hc] at this
    · intro j hj hne
      rw [if_neg fun h => hne (hinj j (mem_range.1 hj) i₀ h0 h.symm), mul_zero]
    · intro h; exact absurd (mem_range.2 h0) h
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (he i (mem_range.1 hi))

omit [Fintype E] in
theorem layer_start (m la : ℕ) (B P : ℕ → E) :
    wSum wtEq (fun p => ∏ j ∈ range (2 ^ la), ext m (fun l => B (2 ^ m * j + l)) p)
      (List.range m).reverse P = ext m (lift m la B) P := by
  rw [wSum_eq (List.reverse_perm _)
    fun p p' h => prod_congr rfl fun j _ => ext_congr h fun _ _ => rfl]
  refine sum_congr rfl fun x hx => ?_
  congr 1
  exact prod_congr rfl fun j _ => ext_bits (mem_range.1 hx) (fun _ _ => rfl) _

omit [Fintype E] [CharP E 2] in
theorem layer_deg (m la : ℕ) (B : ℕ → E) :
    MDeg (2 ^ la) fun p => ∏ j ∈ range (2 ^ la), ext m (fun l => B (2 ^ m * j + l)) p := by
  have := MDeg.prod (range (2 ^ la)) (Q := fun j => ext m fun l => B (2 ^ m * j + l))
    fun j _ => mdeg_of_aff (aff_ext' m _)
  rwa [card_range] at this

omit [Fintype E] [CharP E 2] in
theorem layer_end (m la : ℕ) (B P y : ℕ → E) :
    ext (m + la) B (fun k => if k < m then P k else y (k - m)) =
      ∑ j ∈ range (2 ^ la), eqv la y j * ext m (fun l => B (2 ^ m * j + l)) P := by
  rw [ext_add]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  · exact eqv_congr (fun b _ => by simp [drop]) j
  · exact ext_congr (fun b hb => if_pos hb) fun _ _ => rfl

theorem layer_sound (nr np la : ℕ) (hla : la ≤ 2) (B : ℕ → E) {κ : ℚ}
    (hκ : (2 ^ 22 : ℚ) / Fintype.card E ≤ κ) (st : E × (ℕ → E))
    (h : st.1 ≠ ext (nr + np) (lift (nr + np) la B) st.2) :
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = ext (nr + np + la) B o.2) (cellLayer nr np la st) := by
  have h4 : 2 ^ la ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Doomed.bind (fun o ho => ?_) (over_sound (eq_sound (2 ^ la)) (layer_deg (nr + np) la B)
    (small h4 hκ) (List.nodup_reverse.2 List.nodup_range) st (by rwa [layer_start]))
  intro mm
  rw [doomed_check]
  intro hm
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 ^ la),
      mm j ≠ ext (nr + np) (fun l => B (2 ^ (nr + np) * j + l)) o.2 := by
    by_contra hn
    push Not at hn
    apply ho
    rw [← hm, ← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl fun j _ => hn j
  let D : ℕ → E := fun j => point mm j + ext (nr + np) (fun l => B (2 ^ (nr + np) * j + l)) o.2
  refine doomed_draw_of {y | ext la D (pt0 y) = 0}
    ((chance_zero (aff_ext' la D) ⟨bitsOf j, ?_⟩).trans (small (by omega) hκ)) fun y hy => ?_
  · rw [ext_bits j.2 fun _ _ => rfl]
    simpa [D, point, add_eq_zero'] using hj
  · rw [doomed_ret]
    intro he
    apply hy
    dsimp only at he
    rw [layer_end] at he
    show ext la D (point y) = 0
    unfold ext
    simp only [D, mul_add, sum_add_distrib]
    rw [add_eq_zero', ← he, ← Fin.sum_univ_eq_sum_range (fun j => eqv la (point y) j * point mm j)]
    exact sum_congr rfl fun j _ => by simp [point]

theorem layer_live (nr np la : ℕ) (B : ℕ → E) {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (st : E × (ℕ → E)) (h : st.1 = ext (nr + np) (lift (nr + np) la B) st.2) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = ext (nr + np + la) B o.2)
      (cellLayer nr np la st) := by
  refine nd_bind (fun o ho => ?_) (over_live' (eq_live (2 ^ la)) (layer_deg (nr + np) la B) h0 h1
    (List.nodup_reverse.2 List.nodup_range) st (by rwa [layer_start]))
  refine nd_send (fun j : Fin (2 ^ la) => ext (nr + np) (fun l => B (2 ^ (nr + np) * j + l)) o.2) ?_
  refine nd_check ?_ (nd_all_draw h0 h1 fun y => ?_)
  · rw [ho, ← Fin.prod_univ_eq_prod_range]
  · rw [doomed_ret, not_not]
    dsimp only
    rw [layer_end, ← Fin.sum_univ_eq_sum_range]

end Aggregate.Iop.Inner.R3

namespace Aggregate.Iop.Inner.R3

theorem testBit_sum (f : ℕ → ℕ) (hf : ∀ z, f z < 2) : ∀ (n l : ℕ), l < n →
    (∑ z ∈ range n, 2 ^ z * f z < 2 ^ n) ∧
      ((∑ z ∈ range n, 2 ^ z * f z).testBit l = decide (f l = 1)) := by
  have lt : ∀ n, ∑ z ∈ range n, 2 ^ z * f z < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      have h2 : f n ≤ 1 := by have := hf n; omega
      have := Nat.mul_le_mul_left (2 ^ n) h2
      omega
  intro n
  induction n with
  | zero => intro l hl; omega
  | succ n ih =>
    intro l hl
    refine ⟨lt _, ?_⟩
    rw [sum_range_succ, add_comm, Nat.testBit_two_pow_mul_add _ (lt n)]
    split
    · exact (ih l ‹_›).2
    · have e : l = n := by omega
      subst e
      have := hf l
      rw [Nat.sub_self]
      interval_cases f l <;> simp

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem wordNat_testBit (w : K) (l : Fin 64) :
    (wordNat β w).testBit l = true ↔ bit β w l = 1 := by
  have h := (testBit_sum (fun z => if h : z < 64 then (bit β w ⟨z, h⟩).val else 0)
    (fun z => by split; exacts [ZMod.val_lt _, by norm_num]) 64 l l.2).2
  have e : wordNat β w = ∑ z ∈ range 64, 2 ^ z * if h : z < 64 then (bit β w ⟨z, h⟩).val else 0 := by
    unfold wordNat
    rw [← Fin.sum_univ_eq_sum_range (fun z => 2 ^ z * if h : z < 64 then (bit β w ⟨z, h⟩).val else 0)]
    exact sum_congr rfl fun z _ => by rw [dif_pos z.2]
  rw [e, h, dif_pos l.2, decide_eq_true_iff]
  exact ZMod.val_eq_one (by norm_num) _

theorem limb_lt (w : K) (h : ℕ) : limb β w h < 2 ^ 23 := Nat.mod_lt _ (by norm_num)

theorem limb_testBit (w : K) (h : ℕ) {k : ℕ} (hk : k < 23) :
    (limb β w h).testBit k = (wordNat β w).testBit (k + 32 * h) := by
  unfold limb
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hk]

end Aggregate.Iop.Inner.R3
