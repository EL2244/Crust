import Refine.Graupel.Proof.Fips
import Graupel.Proof.Literals.Cosine
/-! # The filters on a challenge -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset


theorem N_eq : pick.N = 256#usize := by unfold pick.N; rfl
abbrev Half := Std.Array I64 128#usize
abbrev Full := Std.Array I64 256#usize
/-- Coefficient i of an array. -/
abbrev co {N : Usize} (c : Std.Array I64 N) (i : ℕ) : ℤ := c.val[i]!.val
/-- Each coefficient is -1, 0 or 1. -/
def Signs (c : Full) : Prop := ∀ i < 256, -1 ≤ co c i ∧ co c i ≤ 1
/-- What coefficient j adds to the autocorrelation at k. -/
def term (c : Full) (j k : ℕ) : ℤ := if j + k < 256 then co c j * co c (j + k) else -(co c j * co c (j + k - 256))
theorem mul_sign {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) : -1 ≤ a * b ∧ a * b ≤ 1 := by
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
theorem term_small {c : Full} (hc : Signs c) {j k : ℕ} (hj : j < 256) (hk : k < 128) : -1 ≤ term c j k ∧ term c j k ≤ 1 := by
  unfold term; split_ifs with h
  · exact mul_sign (hc j hj) (hc _ h)
  · have := mul_sign (hc j hj) (hc (j + k - 256) (by omega)); omega

@[step] theorem add_products_spec (c : Full) (j : Usize) (e : Half) (hc : Signs c) (hj : j.val < 256)
    (he : ∀ k < 128, -256 ≤ co e k ∧ co e k ≤ 256) :
    pick.add_products c j e ⦃ r => ∀ k < 128, co r k = co e k + term c j.val k ⦄ := by
  unfold pick.add_products
  rw [N_eq]
  step as ⟨n, hn⟩
  unfold pick.add_products_loop
  refine spec_mono (fill_loop _ (fun k (v : I64) => v.val = co e k + term c j.val k) _ _ e (by scalar_tac) (by scalar_tac) ?_ ?_)
    fun r h k hk => h.1 k (by simp) (by scalar_tac)
  · rintro k it it' x - hk en - hx
    have hk : k.val < 128 := by scalar_tac
    have e0 := hx k.val (.inr le_rfl)
    have b0 := he k.val hk
    have bj := hc j.val hj
    simp only [pick.add_products_loop.body, en, bind_tc_ok, N_eq]
    step as ⟨i, hi⟩
    split_ifs with h
    · have bk := hc (j.val + k.val) (by scalar_tac)
      have bm := mul_sign bj bk
      step as ⟨a, ha⟩; step as ⟨i2, hi2⟩; step as ⟨b, hb⟩
      rw [get_bang] at ha hb; rw [hi2] at hb
      step as ⟨p, hp⟩
      step as ⟨y, hy⟩
      rw [get_bang, e0] at hy
      have hp' : p.val = term c j.val k.val := by rw [term, if_pos (by scalar_tac), hp, ha, hb]
      have hy' : y.val = co e k.val := by rw [hy]
      have : -1 ≤ p.val ∧ p.val ≤ 1 := by rw [hp, ha, hb]; exact bm
      step as ⟨z, hz⟩
      step as ⟨u, hu⟩
      exact ⟨z, by rw [hz, hy', hp'], by rw [hu]⟩
    · have bk := hc (j.val + k.val - 256) (by omega)
      have bm := mul_sign bj bk
      step as ⟨a, ha⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨b, hb⟩
      rw [get_bang] at ha hb; rw [hi3, hi2] at hb
      step as ⟨p, hp⟩
      step as ⟨y, hy⟩
      rw [get_bang, e0] at hy
      have hp' : -p.val = term c j.val k.val := by rw [term, if_neg (by scalar_tac), hp, ha, hb]
      have hy' : y.val = co e k.val := by rw [hy]
      have : -1 ≤ p.val ∧ p.val ≤ 1 := by rw [hp, ha, hb]; exact bm
      step as ⟨z, hz⟩
      step as ⟨u, hu⟩
      exact ⟨z, by rw [hz, hy', ← hp']; ring, by rw [hu]⟩
  · rintro it it' x en
    simp only [pick.add_products_loop.body, en, bind_tc_ok]
    step*

theorem co_repeat (N : Usize) (k : ℕ) (hk : k < N.val) : co (Array.repeat N 0#i64) k = 0 := by
  simp only [co, Array.repeat_val]; rw [getElem!_pos _ _ (by simpa using hk)]; simp

theorem autocorrelation_loop (c : Full) (hc : Signs c) :
    pick.autocorrelation_loop ⟨0#usize, 256#usize⟩ c (Array.repeat 128#usize 0#i64) ⦃ r =>
      ∀ k < 128, co r k = ∑ j ∈ range 256, term c j k ⦄ := by
  unfold pick.autocorrelation_loop
  refine index_loop _ (fun n (e : Half) => ∀ k < 128, co e k = ∑ j ∈ range n, term c j k ∧ -(n : ℤ) ≤ co e k ∧ co e k ≤ n)
    _ _ _ _ (by decide) (fun k hk => by simp [co_repeat 128#usize k hk]) ?_ ?_
  · rintro j it it' e hj en h
    have hj : j.val < 256 := hj
    simp only [pick.autocorrelation_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    split_ifs with h0
    · step with add_products_spec c j e hc hj (fun k hk => by have := h k hk; omega) as ⟨e1, he1⟩
      refine ⟨e1, rfl, fun k hk => ?_⟩
      have := h k hk; have := term_small hc hj hk
      rw [sum_range_succ, he1 k hk]; push_cast; omega
    · refine ⟨e, rfl, fun k hk => ?_⟩
      have z : co c j.val = 0 := by rw [co, ← get_bang _ _ (by scalar_tac), ← ha]; scalar_tac
      have := h k hk
      rw [sum_range_succ, term, z]; simp only [zero_mul, neg_zero, ite_self, add_zero]; push_cast; omega
  · rintro it it' e en h
    simp only [pick.autocorrelation_loop.body, en, bind_tc_ok]
    exact ⟨e, rfl, fun k hk => (h k hk).1⟩

theorem co_of {c : Full} {γ : Challenge} (hc : IntsAre c.val γ) (i : Fin 256) : co c i = γ i := by
  rw [co, ← get_bang _ _ (by scalar_tac), ints_get hc i i.isLt]
theorem signs_of {c : Full} {γ : Challenge} (hc : IntsAre c.val γ) (h : ∀ i, |γ i| ≤ 1) : Signs c := fun i hi => by
  rw [co_of hc ⟨i, hi⟩]; exact abs_le.1 (h _)

theorem sum_term {c : Full} {γ : Challenge} (hc : IntsAre c.val γ) (k : Fin 256) (hk : k.val < 128) :
    ∑ j ∈ range 256, term c j k = polyMul γ (polyConj γ) k := by
  rw [polyMul, ← Equiv.sum_comp (Equiv.neg (Fin 256)), sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  simp only [Equiv.neg_apply, sub_neg_eq_add, polyConj, neg_neg, neg_eq_zero, Fin.le_def, Fin.val_neg', term]
  have ej := co_of hc j
  have ek := co_of hc (k + j)
  rw [Fin.val_add] at ek
  by_cases h0 : j = 0
  · subst h0
    simp only [Fin.val_zero, add_zero, zero_add] at ej ek ⊢
    rw [Nat.mod_eq_of_lt k.isLt] at ek
    rw [if_pos k.isLt, if_pos (by omega), if_pos trivial, ej, ek, mul_comm]
  · have : j.val ≠ 0 := fun e => h0 (Fin.ext e)
    rw [if_neg h0]
    split_ifs with h1 h2 h2
    · omega
    · rw [Nat.mod_eq_of_lt (by omega), add_comm] at ek; rw [ej, ek]; ring
    · rw [show (k.val + j.val) % 256 = j.val + k.val - 256 by omega] at ek; rw [ej, ek]; ring
    · omega

theorem autocorrelation_holds (c : Full) (γ : Challenge) (hc : IntsAre c.val γ) (h : ∀ i, |γ i| ≤ 1) :
    pick.autocorrelation c ⦃ e => IntsAre e.val (autocorrelation γ) ∧ ∀ k < 128, -256 ≤ co e k ∧ co e k ≤ 256 ⦄ := by
  unfold pick.autocorrelation
  rw [N_eq]
  step with autocorrelation_loop c (signs_of hc h) as ⟨e, he⟩
  step as ⟨r, hr⟩
  have key : ∀ k < 128, co r k = if k = 0 then 1 else ∑ j ∈ range 256, term c j k := fun k hk => by
    rw [hr, co, Array.set_val_eq]
    split_ifs with h0
    · subst h0; exact congrArg _ (get_set_eq _ _ _ (by scalar_tac))
    · rw [get_set_ne _ _ (by simpa using h0)]; exact he k hk
  refine ⟨ints_of_get (by scalar_tac) fun k hk => ?_, fun k hk => ?_⟩
  · refine (key k hk).trans ?_
    simp only [autocorrelation, Fin.ext_iff, Fin.val_zero]
    split_ifs
    · rfl
    · exact sum_term hc ⟨k, by omega⟩ hk
  · rw [key k hk]
    split_ifs
    · omega
    · have h1 := sum_le_card_nsmul (range 256) (fun j => term c j k) 1 fun j hj => (term_small (signs_of hc h) (mem_range.1 hj) hk).2
      have h2 := card_nsmul_le_sum (range 256) (fun j => term c j k) (-1) fun j hj => (term_small (signs_of hc h) (mem_range.1 hj) hk).1
      simp only [card_range, nsmul_eq_mul] at h1 h2
      constructor <;> [exact le_trans (by norm_num) h2; exact h1.trans (by norm_num)]

/-- The count of coefficients other than 0. -/
def count (c : Full) (n : ℕ) : ℕ := ∑ i ∈ range n, if co c i ≠ 0 then 1 else 0
@[step] theorem pick_weight_spec (c : Full) : pick.weight c ⦃ r => r.val = count c 256 ⦄ := by
  unfold pick.weight pick.weight_loop
  rw [N_eq]
  refine index_loop _ (fun n (w : Usize) => w.val = count c n ∧ w.val ≤ n) _ _ _ _ (by decide) ⟨rfl, le_rfl⟩ ?_ ?_
  · rintro k it it' w hk en ⟨h1, h2⟩
    have hk : k.val < 256 := hk
    simp only [pick.weight_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [get_bang] at ha
    split_ifs with h0
    · step as ⟨w1, hw1⟩
      refine ⟨w1, rfl, ?_, by omega⟩
      rw [count, sum_range_succ, if_pos (by rw [co, ← ha]; scalar_tac), hw1, h1, count]
    · refine ⟨w, rfl, ?_, by omega⟩
      rw [count, sum_range_succ, if_neg (by rw [co, ← ha]; scalar_tac), h1, count, add_zero]
  · rintro it it' w en h
    simp only [pick.weight_loop.body, en, bind_tc_ok]
    exact ⟨w, rfl, h.1⟩
theorem count_eq {c : Full} {γ : Challenge} (hc : IntsAre c.val γ) : count c 256 = #{k | γ k ≠ 0} := by
  rw [count, card_filter, sum_range]
  exact sum_congr rfl fun i _ => by rw [co_of hc]

@[step] theorem small_spec (e : Half) : pick.small e ⦃ b => (b ↔ ∀ k < 128, |co e k| ≤ 12) ⦄ := by
  unfold pick.small
  rw [N_eq]
  step as ⟨n, hn⟩
  unfold pick.small_loop
  have hL : pick.LARGEST = 12#i64 := by unfold pick.LARGEST; rfl
  refine spec_mono (all_loop _ (fun k => |co e k| ≤ 12) _ _ true (by scalar_tac) ?_ ?_) fun b h => ?_
  · rintro k it it' x - hk en
    have hk : k.val < 128 := by scalar_tac
    simp only [pick.small_loop.body, en, bind_tc_ok, hL]
    split_ifs with h0
    · step as ⟨m, hm⟩
      step as ⟨a, ha⟩
      rw [get_bang] at ha
      split_ifs with h1
      · step as ⟨a', ha'⟩
        rw [get_bang] at ha'
        refine ⟨_, rfl, ?_⟩
        rw [abs_le, co, ← ha, ha', ← ha]; simp only [h0, decide_eq_true_eq, true_and]; scalar_tac
      · refine ⟨_, rfl, ?_⟩
        rw [abs_le, co, ← ha]; simp only [h0, true_and, Bool.false_eq_true, false_iff]; scalar_tac
    · exact ⟨_, rfl, by simp [h0]⟩
  · rintro it it' x en
    simp only [pick.small_loop.body, en, bind_tc_ok]
    step*
  · rw [h, show n.val = 128 by scalar_tac]; simp

@[step] theorem energy_spec (e : Half) (he : ∀ k < 128, -256 ≤ co e k ∧ co e k ≤ 256) :
    pick.energy e ⦃ r => r.val = ∑ k ∈ Ico 1 128, co e k ^ 2 ⦄ := by
  unfold pick.energy
  rw [N_eq]
  step as ⟨n, hn⟩
  unfold pick.energy_loop
  refine index_loop _ (fun n (s : I64) => 1 ≤ n ∧ s.val = ∑ k ∈ Ico 1 n, co e k ^ 2 ∧ 0 ≤ s.val ∧ s.val ≤ 65536 * n) _ _ _ _
    (by scalar_tac) (by simp) ?_ ?_
  · rintro k it it' s hk en ⟨h0, h1, h2, h3⟩
    have hk : k.val < 128 := by scalar_tac
    simp only [pick.energy_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [get_bang] at ha hb
    have hb' := he k.val hk
    have hsq : 0 ≤ a.val * b.val ∧ a.val * b.val ≤ 65536 := by
      rw [ha, hb]; constructor <;> nlinarith [hb'.1, hb'.2]
    step as ⟨p, hp⟩
    step as ⟨s1, hs1⟩
    refine ⟨s1, rfl, by omega, ?_, by omega, by push_cast; omega⟩
    rw [sum_Ico_succ_top h0, hs1, h1, hp, ha, hb, sq]
  · rintro it it' s en h
    simp only [pick.energy_loop.body, en, bind_tc_ok]
    exact ⟨s, rfl, by rw [h.2.1, show n.val = 128 by scalar_tac]⟩

open _root_.Graupel.Literals.Cosine in
theorem cosines_eq : ints pick.cosines.COSINES.val = (List.range 512).map COS := by
  unfold pick.cosines.COSINES
  decide +kernel
open _root_.Graupel.Literals.Cosine in
theorem cos_small : ∀ k < 512, -16777216 ≤ COS k ∧ COS k ≤ 16777216 := by decide +kernel
/-- The cosine that coefficient i meets at root j. -/
def cosAt (b j i : ℕ) : ℤ := _root_.Graupel.Literals.Cosine.COS (((2 * j + 1) * i + b) % 512)
theorem cosAt_small (b j i : ℕ) : -16777216 ≤ cosAt b j i ∧ cosAt b j i ≤ 16777216 := cos_small _ (Nat.mod_lt _ (by norm_num))

@[step] theorem add_cosines_spec (a : I64) (i b : Usize) (s : Half) (ha : -1 ≤ a.val ∧ a.val ≤ 1) (hi : i.val < 256)
    (hb : b.val ≤ 384) (hs : ∀ j < 128, -2 ^ 40 ≤ co s j ∧ co s j ≤ 2 ^ 40) :
    pick.add_cosines a i b s ⦃ r => ∀ j < 128, co r j = co s j + a.val * cosAt b.val j i.val ⦄ := by
  unfold pick.add_cosines
  rw [N_eq]
  step as ⟨n, hn⟩
  unfold pick.add_cosines_loop
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = co s j + a.val * cosAt b.val j i.val) _ _ s (by scalar_tac)
    (by scalar_tac) ?_ ?_) fun r h k hk => h.1 k (by simp) (by scalar_tac)
  · rintro j it it' x - hj en - hx
    have hj : j.val < 128 := by scalar_tac
    have e0 := hx j.val (.inr le_rfl)
    have b0 := hs j.val hj
    simp only [pick.add_cosines_loop.body, en, bind_tc_ok, N_eq]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have : i2.val * i.val ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨t, ht⟩
    have et : t.val = cosAt b.val j.val i.val := by
      have h7 : i6.val < 512 := by rw [h6, h5]; omega
      have := congrArg (·[i6.val]?) cosines_eq
      simp only [ints, List.getElem?_map, List.getElem?_range h7] at this
      rw [List.getElem?_eq_getElem (by scalar_tac), ← ht] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [this, cosAt, h6, h5, h4, h3, h2, h1]
    have bt := cosAt_small b.val j.val i.val
    have bp : -16777216 ≤ a.val * t.val ∧ a.val * t.val ≤ 16777216 := by
      rw [et]; constructor <;> nlinarith [ha.1, ha.2, bt.1, bt.2]
    step as ⟨p, hp⟩
    step as ⟨y, hy⟩
    rw [get_bang, e0] at hy
    have hy' : y.val = co s j.val := by rw [hy]
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    exact ⟨z, by rw [hz, hy', hp, et], by rw [hu]⟩
  · rintro it it' x en
    simp only [pick.add_cosines_loop.body, en, bind_tc_ok]
    step*

/-- The value of c at root j, in one coordinate. -/
def atRoot (c : Full) (b j n : ℕ) : ℤ := ∑ i ∈ range n, co c i * cosAt b j i
theorem atRoot_small {c : Full} (hc : Signs c) (b j : ℕ) {n : ℕ} (hn : n ≤ 256) :
    -(16777216 * (count c n : ℤ)) ≤ atRoot c b j n ∧ atRoot c b j n ≤ 16777216 * (count c n : ℤ) := by
  induction n with
  | zero => simp [atRoot, count]
  | succ n ih =>
    have h := ih (by omega)
    have s := hc n (by omega)
    have t := cosAt_small b j n
    simp only [atRoot, count, sum_range_succ] at h ⊢
    split_ifs with h0
    · push_cast at h ⊢; constructor <;> nlinarith [h.1, h.2, s.1, s.2, t.1, t.2]
    · rw [not_not.1 h0]; simpa using h
theorem count_le (c : Full) (n : ℕ) : count c n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [count, sum_range_succ] at ih ⊢; split_ifs <;> omega

@[step] theorem embedded_spec (c : Full) (b : Usize) (hc : Signs c) (hb : b.val ≤ 384) :
    pick.embedded c b ⦃ r => ∀ j < 128, co r j = atRoot c b.val j 256 ⦄ := by
  unfold pick.embedded pick.embedded_loop
  rw [N_eq]
  refine index_loop _ (fun n (s : Half) => ∀ j < 128, co s j = atRoot c b.val j n) _ _ _ _ (by decide)
    (fun k hk => by simp [co_repeat 128#usize k hk, atRoot]) ?_ ?_
  · rintro i it it' s hi en h
    have hi : i.val < 256 := hi
    simp only [pick.embedded_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [get_bang] at ha
    split_ifs with h0
    · step as ⟨a', ha'⟩
      rw [get_bang] at ha'
      have hs : ∀ j < 128, -2 ^ 40 ≤ co s j ∧ co s j ≤ 2 ^ 40 := fun j hj => by
        have := atRoot_small hc b.val j hi.le; have := count_le c i.val; rw [h j hj]; omega
      step with add_cosines_spec a' i b s (ha' ▸ hc i.val hi) hi hb hs as ⟨s1, hs1⟩
      exact ⟨s1, rfl, fun j hj => by rw [hs1 j hj, h j hj, ha', atRoot, atRoot, sum_range_succ]⟩
    · refine ⟨s, rfl, fun j hj => ?_⟩
      have z : co c i.val = 0 := by rw [co, ← ha]; scalar_tac
      rw [h j hj, atRoot, atRoot, sum_range_succ, z, zero_mul, add_zero]
  · rintro it it' s en h
    simp only [pick.embedded_loop.body, en, bind_tc_ok]
    exact ⟨s, rfl, h⟩

@[step] theorem peak_spec (c : Full) (hc : Signs c) (h49 : count c 256 = 49) :
    pick.peak c ⦃ r => ∀ B : ℤ, 0 ≤ B → (r.val ≤ B ↔ ∀ j < 128, atRoot c 0 j 256 ^ 2 + atRoot c 384 j 256 ^ 2 ≤ B) ⦄ := by
  unfold pick.peak
  rw [N_eq]
  step as ⟨re, hre⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨im, him⟩
  step as ⟨n, hn⟩
  rw [show i1.val = 384 by scalar_tac] at him
  unfold pick.peak_loop
  refine index_loop _ (fun n (p : I64) => ∀ B : ℤ, 0 ≤ B → (p.val ≤ B ↔ ∀ j < n, atRoot c 0 j 256 ^ 2 + atRoot c 384 j 256 ^ 2 ≤ B))
    _ _ _ _ (by scalar_tac) (fun B hB => by simpa using hB) ?_ ?_
  · rintro j it it' p hj en h
    have hj : j.val < 128 := by scalar_tac
    simp only [pick.peak_loop.body, en, bind_tc_ok]
    have b1 := atRoot_small hc 0 j.val le_rfl
    have b2 := atRoot_small hc 384 j.val le_rfl
    rw [h49] at b1 b2
    step as ⟨x, hx⟩
    step as ⟨x', hx'⟩
    rw [get_bang] at hx hx'
    have ex : x.val * x'.val = atRoot c 0 j.val 256 ^ 2 := by rw [hx, hx', sq, ← hre j.val hj]
    have bx : 0 ≤ x.val * x'.val ∧ x.val * x'.val ≤ 2 ^ 60 := by rw [ex]; push_cast at b1; constructor <;> nlinarith [b1.1, b1.2]
    step as ⟨xx, hxx⟩
    step as ⟨y, hy⟩
    step as ⟨y', hy'⟩
    rw [get_bang] at hy hy'
    have ey : y.val * y'.val = atRoot c 384 j.val 256 ^ 2 := by rw [hy, hy', sq, ← him j.val hj]
    have hb : 0 ≤ y.val * y'.val ∧ y.val * y'.val ≤ 2 ^ 60 := by rw [ey]; push_cast at b2; constructor <;> nlinarith [b2.1, b2.2]
    step as ⟨yy, hyy⟩
    step as ⟨z, hz⟩
    rw [hxx, hyy, ex, ey] at hz
    split_ifs with h0
    · refine ⟨z, rfl, fun B hB => ?_⟩
      have : p.val < z.val := by scalar_tac
      rw [Nat.forall_lt_succ_right, ← h B hB, ← hz]; omega
    · refine ⟨p, rfl, fun B hB => ?_⟩
      have : z.val ≤ p.val := by scalar_tac
      rw [Nat.forall_lt_succ_right, ← h B hB, ← hz]; omega
  · rintro it it' p en h
    simp only [pick.peak_loop.body, en, bind_tc_ok]
    exact ⟨p, rfl, by rwa [show n.val = 128 by scalar_tac] at h⟩

theorem ball_small (o : Out) (i : Fin 256) : |sampleInBall o i| ≤ 1 := by
  rw [sampleInBall_eq]
  have : ∀ (l : List ℕ) (s : (ℕ → ℤ) × ℕ), (∀ k, |s.1 k| ≤ 1) →
      ∀ k, |(l.foldl (fun s n => ballStep o s (o (.ofNat _ n))) s).1 k| ≤ 1 := by
    intro l
    induction l with
    | nil => exact fun s h => h
    | cons a l ih =>
      refine fun s h => ih _ fun k => ?_
      simp only [ballStep]
      split_ifs <;> (try simp only [Function.update_apply]) <;> (try split_ifs) <;> first | exact h _ | simp
  exact this _ _ (fun _ => by simp) _

theorem squareAtRoot_of {c : Full} {γ : Challenge} (hc : IntsAre c.val γ) (j : Fin 128) :
    (squareAtRoot j γ : ℤ) = atRoot c 0 j 256 ^ 2 + atRoot c 384 j 256 ^ 2 := by
  rw [_root_.Graupel.Literals.Cosine.squareAtRoot_eq, Common.square, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs, atRoot,
    sum_range, co_of hc, cosAt, add_zero, mul_comm (2 * j.val + 1)]

theorem peak_shift : (pick.PEAK <<< 48#i32 : Result I64) ⦃ r => r.val = 392 * 2 ^ 48 ⦄ := by
  unfold pick.PEAK
  step*

theorem admissible_holds (c : Full) (o : Out) (hc : IntsAre c.val (sampleInBall o)) :
    pick.admissible c ⦃ b => (b ↔ GoodChallenge (sampleInBall o)) ⦄ := by
  have hs := signs_of hc (ball_small o)
  unfold pick.admissible
  step with autocorrelation_holds c _ hc (ball_small o) as ⟨e, he, hb⟩
  have he' : ∀ k : Fin 128, co e k = autocorrelation (sampleInBall o) k := fun k => by
    rw [co, ← get_bang _ _ (by scalar_tac), ints_get he k k.isLt]
  have e1 : SumFilter (sampleInBall o) ↔ ∑ k ∈ Ico 1 128, co e k ^ 2 ≤ 1250 := by
    rw [SumFilter, sideSum]
    refine Eq.to_iff (congrArg (· ≤ (1250 : ℤ)) ?_)
    refine sum_bij (fun k _ => k.val) (fun k hk => by have := (mem_filter.1 hk).2; rw [mem_Ico]; omega)
      (fun a _ b _ h => Fin.ext h) (fun k hk => ?_) fun k hk => ?_
    · rw [mem_Ico] at hk
      exact ⟨⟨k, by omega⟩, mem_filter.2 ⟨mem_univ _, by simp only; omega⟩, rfl⟩
    have hk : 1 ≤ k.val ∧ k.val ≤ 127 := (mem_filter.1 hk).2
    rw [he' ⟨k, by omega⟩, autocorrelation, if_neg (fun h => by have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega)]
    rfl
  have e2 : (∀ k, k ≠ 0 → |autocorrelation (sampleInBall o) k| ≤ 12) ↔ ∀ k < 128, |co e k| ≤ 12 := by
    refine ⟨fun h k hk => ?_, fun h k _ => he' k ▸ h k k.isLt⟩
    rw [he' ⟨k, hk⟩]
    by_cases h0 : (⟨k, hk⟩ : Fin 128) = 0
    · rw [autocorrelation, if_pos h0]; norm_num
    · exact h _ h0
  have e3 : (∀ j, squareAtRoot j (sampleInBall o) ≤ 392 * 2 ^ 48) ↔
      ∀ j < 128, atRoot c 0 j 256 ^ 2 + atRoot c 384 j 256 ^ 2 ≤ 392 * 2 ^ 48 := by
    refine ⟨fun h j hj => ?_, fun h j => ?_⟩
    · rw [← squareAtRoot_of hc ⟨j, hj⟩]; exact_mod_cast h _
    · have := h j j.isLt; rw [← squareAtRoot_of hc] at this; exact_mod_cast this
  rw [GoodChallenge, e1, e2, e3, ← count_eq hc]
  have hE : pick.ENERGY = 1250#i64 := by unfold pick.ENERGY; rfl
  step as ⟨w, hw⟩
  split_ifs with h1
  · have h49 : count c 256 = 49 := by rw [← hw, h1]; rfl
    step as ⟨s, hs'⟩
    rw [← hs', hE]
    split_ifs with h2
    · step as ⟨b, hb'⟩
      rw [← hb']
      split_ifs with h3
      · step as ⟨p, hp⟩
        step with peak_shift as ⟨u, hu⟩
        have := hp (392 * 2 ^ 48) (by norm_num)
        simp only [decide_eq_true_eq]
        rw [← this]
        have : s.val ≤ 1250 := by scalar_tac
        refine ⟨fun h => ⟨⟨o, rfl⟩, this, h3, by scalar_tac, h49⟩, fun h => by have := h.2.2.2.1; scalar_tac⟩
      · simp [h3]
    · have : ¬ s.val ≤ 1250 := by scalar_tac
      simp [this]
  · have : ¬ count c 256 = 49 := by rw [← hw]; scalar_tac
    simp [this]

end Refine.Graupel
