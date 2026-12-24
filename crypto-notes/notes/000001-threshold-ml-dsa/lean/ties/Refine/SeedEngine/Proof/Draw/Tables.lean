import Refine.SeedEngine.Proof.Draw.Base
/-! # Products over all subsets -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The product of f over the bits of S under n. -/
def bitsProd {R : Type} [CommMonoid R] (n : ℕ) (f : ℕ → R) (S : ℕ) : R := ∏ u ∈ Finset.range n, if S.testBit u then f u else 1
theorem bitsProd_zero {R : Type} [CommMonoid R] (n : ℕ) (f : ℕ → R) : bitsProd n f 0 = 1 := by simp [bitsProd]
theorem bitsProd_split {R : Type} [CommMonoid R] (a b : ℕ) (f : ℕ → R) (S : ℕ) :
    bitsProd (a + b) f S = bitsProd a f (S % 2 ^ a) * bitsProd b (fun u => f (a + u)) (S / 2 ^ a) := by
  rw [bitsProd, Finset.prod_range_add, bitsProd, bitsProd]
  congr 1
  · exact Finset.prod_congr rfl fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [Finset.mem_range.1 hu]
  · exact Finset.prod_congr rfl fun u _ => by rw [Nat.testBit_div_two_pow, Nat.add_comm]
theorem phi_bitsProd {R : Type} [CommRing R] (x : ℕ → R) (a : R) {n U : ℕ} (j : ℕ) (hn : n ≤ 32) (hU : U < 2 ^ n) :
    phi x a U j = bitsProd n (fun u => phi x a (2 ^ u) j) U := by
  rw [bitsProd, ← Finset.prod_filter, phi]
  have e : members U = (Finset.range n).filter fun u => U.testBit u := by
    ext u
    simp only [mem_members, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    by_contra c
    have := Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt c)))
    simp [this] at h
  rw [e]
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [phi, members_two_pow (by have := (Finset.mem_filter.1 hu).1; simp at this; omega), Finset.prod_singleton]
/-- t is the lowest bit of S. -/
def Lowest (S t : ℕ) : Prop := S.testBit t = true ∧ ∀ j < t, S.testBit j = false
theorem Lowest.clear {S t : ℕ} (h : Lowest S t) (j : ℕ) : (S &&& (S - 1)).testBit j = (S.testBit j && decide (j ≠ t)) := by
  have e : S % 2 ^ (t + 1) = 2 ^ t := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i t with c | rfl | c
    · simp [h.2 i c, c.ne']
    · simp [h.1]
    · simp [show ¬ i < t + 1 by omega, c.ne]
  have p : 0 < 2 ^ t := Nat.two_pow_pos t
  have e1 : S - 1 = 2 ^ (t + 1) * (S / 2 ^ (t + 1)) + (2 ^ t - 1) := by have := Nat.div_add_mod S (2 ^ (t + 1)); omega
  rw [Nat.testBit_and, e1, Nat.testBit_two_pow_mul_add _ (by rw [pow_succ]; omega)]
  rcases lt_trichotomy j t with c | rfl | c
  · simp [h.2 j c]
  · simp
  · rw [if_neg (by omega), Nat.testBit_div_two_pow, show j - (t + 1) + (t + 1) = j by omega]; simp [c.ne']
theorem Lowest.prod {R : Type} [CommMonoid R] {S t n : ℕ} (h : Lowest S t) (ht : t < n) (f : ℕ → R) :
    bitsProd n f S = bitsProd n f (S &&& (S - 1)) * f t := by
  have m := Finset.mem_range.2 ht
  rw [bitsProd, bitsProd, ← Finset.mul_prod_erase _ _ m, ← Finset.mul_prod_erase _ _ m, h.clear, h.1]
  simp only [ne_eq, not_true, decide_false, Bool.and_false, Bool.false_eq_true, if_false, if_true, one_mul]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun u hu => by rw [h.clear]; simp [Finset.ne_of_mem_erase hu]
theorem lowest_spec (x : Usize) {n : ℕ} (h0 : 0 < x.val) (hx : x.val < 2 ^ n) (hn : n ≤ 32) :
    core.num.Usize.trailing_zeros x ⦃ r => Lowest x.val r.val ∧ r.val < n ⦄ := by
  have hb : 32 ≤ System.Platform.numBits ∧ System.Platform.numBits ≤ 64 := by rcases System.Platform.numBits_eq with e | e <;> omega
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0.ne'
  have up : ∀ j, x.val.testBit j = true → j < n := fun j hj => by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt c)))] at hj
    exact absurd hj (by simp)
  have hl : (List.range System.Platform.numBits).findIdx x.val.testBit < (List.range System.Platform.numBits).length :=
    List.findIdx_lt_length_of_exists ⟨i, List.mem_range.2 (by have := up i hi; omega), hi⟩
  have h1 := List.findIdx_getElem (w := hl)
  rw [List.getElem_range] at h1
  rw [core.num.Usize.trailing_zeros, spec_ok, u32_mk_val _ (by simp at hl; omega)]
  refine ⟨⟨h1, fun j hj => ?_⟩, up _ h1⟩
  simpa using List.not_of_lt_findIdx hj

theorem table_shl (i : Usize) (h : i.val < 32) : (1#usize <<< i : Result Usize) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
  rw [Usize.size, Usize.numBits]
  exact Nat.pow_lt_pow_right (by norm_num) (by simp only [UScalarTy.numBits]; omega)
theorem table_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (v : α) (h : i < l.length) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split
  · subst j; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]

theorem table_q_spec (factors : Slice U32) (f : ℕ → Fq) (hn : factors.val.length ≤ 16)
    (hf : ∀ u < factors.val.length, IsQ factors.val[u]! (f u)) :
    draw.short.table_q factors ⦃ v => v.val.length = 2 ^ factors.val.length ∧
      ∀ S < 2 ^ factors.val.length, IsQ v.val[S]! (bitsProd factors.val.length f S) ⦄ := by
  have big : 2 ^ factors.val.length ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hn
  unfold draw.short.table_q
  refine spec_bind (table_shl _ (by simp; omega)) fun i1 h1 => ?_
  have h1 : i1.val = 2 ^ factors.val.length := by simpa using h1
  refine spec_bind (fromElem_spec _ _ rfl i1) fun out ho => ?_
  unfold draw.short.table_q_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => 1 ≤ k ∧ v.val.length = 2 ^ factors.val.length ∧
    ∀ S < k, IsQ v.val[S]! (bitsProd factors.val.length f S)) _ _ _ _ (by simp [ho, h1]) ?_ ?_ ?_
  · refine ⟨by simp, by simp [ho, h1], fun S hS => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    rw [bitsProd_zero, ho, getElem!_pos _ _ (by simp [h1])]
    simpa using Residue.isQ_one
  · rintro set it it' v hs e ⟨p1, l, p⟩
    have hs : set.val < 2 ^ factors.val.length := by simpa [ho, h1] using hs
    simp only [draw.short.table_q_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb : b.val = set.val &&& (set.val - 1) := by rw [hb, UScalar.val_and, ha]
    have bl : b.val < set.val := by rw [hb]; exact Nat.and_le_right.trans_lt (by omega)
    refine spec_bind (cell_spec v b (by omega)) fun c hc => ?_
    refine spec_bind (lowest_spec set (by omega) hs (by omega)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨t', ht'⟩
    have ht' : t'.val = t.val := by rw [ht']; scalar_tac
    refine spec_bind (Residue.slice_at_spec factors t' (by omega)) fun g hg => ?_
    refine spec_bind (mulQ_spec c g (hc ▸ p _ bl) (hg ▸ hf _ (by omega))) fun r hr => ?_
    step as ⟨o, back, _, hback⟩
    refine ⟨_, rfl, by omega, by simp [hback, l], fun S hS => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · subst S; rwa [t1.prod t2, ← hb, ← ht']
    · exact p S (by omega)
  · rintro it it' v e ⟨-, l, p⟩
    simp only [draw.short.table_q_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun S hS => p S (by simpa [ho, h1] using hS)⟩

/-- The table of all products in E. -/
def Products (m : ℕ) (product : List (Array U8 256#usize)) : Prop := product.length = 2 ^ m ∧
  ∀ a < 2 ^ m, ∀ b < 2 ^ m, IsE m (product[a]!).val[b]! (inE m a * inE m b)
theorem table_e_spec {m : ℕ} (hm : Degree m) (product : Slice (Array U8 256#usize)) (hp : Products m product.val) (factors : Slice U8)
    (f : ℕ → K) (hn : factors.val.length ≤ 16) (hf : ∀ u < factors.val.length, IsE m factors.val[u]! (f u)) :
    draw.short.table_e product factors ⦃ v => v.val.length = 2 ^ factors.val.length ∧
      ∀ S < 2 ^ factors.val.length, IsE m v.val[S]! (bitsProd factors.val.length f S) ⦄ := by
  have big : 2 ^ factors.val.length ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hn
  have m8 : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm.bounds.2.1
  unfold draw.short.table_e
  refine spec_bind (table_shl _ (by simp; omega)) fun i1 h1 => ?_
  have h1 : i1.val = 2 ^ factors.val.length := by simpa using h1
  refine spec_bind (fromElem_spec _ _ rfl i1) fun out ho => ?_
  unfold draw.short.table_e_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => 1 ≤ k ∧ v.val.length = 2 ^ factors.val.length ∧
    ∀ S < k, IsE m v.val[S]! (bitsProd factors.val.length f S)) _ _ _ _ (by simp [ho, h1]) ?_ ?_ ?_
  · refine ⟨by simp, by simp [ho, h1], fun S hS => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    rw [bitsProd_zero, ho, getElem!_pos _ _ (by simp [h1])]
    simpa using isE_one hm
  · rintro set it it' v hs e ⟨p1, l, p⟩
    have hs : set.val < 2 ^ factors.val.length := by simpa [ho, h1] using hs
    simp only [draw.short.table_e_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb : b.val = set.val &&& (set.val - 1) := by rw [hb, UScalar.val_and, ha]
    have bl : b.val < set.val := by rw [hb]; exact Nat.and_le_right.trans_lt (by omega)
    refine spec_bind (cell_spec v b (by omega)) fun c hc => ?_
    have pc : IsE m c _ := hc ▸ p _ bl
    step as ⟨c', hc'⟩
    have hc' : c'.val = c.val := by rw [hc']; scalar_tac
    refine spec_bind (lowest_spec set (by omega) hs (by omega)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨t', ht'⟩
    have ht' : t'.val = t.val := by rw [ht']; scalar_tac
    refine spec_bind (Residue.slice_at_spec factors t' (by omega)) fun g hg => ?_
    have pg : IsE m g _ := hg ▸ hf _ (show t'.val < _ by omega)
    step as ⟨g', hg'⟩
    have hg' : g'.val = g.val := by rw [hg']; scalar_tac
    refine spec_bind (Residue.slice_at_spec product c' (by have := pc.1; have := hp.1; omega)) fun row hrow => ?_
    refine spec_bind (Residue.at_spec row g' (by have := pg.1; simp; omega)) fun r hr => ?_
    have pr := hp.2 _ pc.1 _ pg.1
    rw [pc.2, pg.2, ← hc', ← hg', ← hrow, ← hr] at pr
    step as ⟨o, back, _, hback⟩
    refine ⟨_, rfl, by omega, by simp [hback, l], fun S hS => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · subst S; rwa [t1.prod t2, ← hb, ← ht']
    · exact p S (by omega)
  · rintro it it' v e ⟨-, l, p⟩
    simp only [draw.short.table_e_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun S hS => p S (by simpa [ho, h1] using hS)⟩

end Refine.SeedEngine.Batch.Proof.Draw
