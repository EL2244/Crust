import Refine.Frazil.Proof.Sources.Planes
import Refine.SeedEngine.Proof.Lanes.Sponge
/-! # From the rows to points and sums over K -/
noncomputable section
namespace Refine.Frazil.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.sources (Want Expanded)
open Refine.SeedEngine.Large (P room IsP pointP RedSix elsSix elSix Fp inSix sixFrom)
open Refine.Mldsa (read)

/-- Word j of the pieces of set number b. -/
def word (σ : Source) (w : List Want) (j b : ℕ) : ℕ := number (read (σ.tape b) (16 * (w[j / 4]!).block.val + 8 * (j % 4)) 8)
/-- The rows after the first a sets. -/
def Summed (σ : Source) (w : List Want) (a : ℕ) (x : sources.Rows) : Prop := ∀ r < 16 * halvesOf σ.keys, ∀ j < 4 * w.length,
  cell x r j = ∑ b ∈ Finset.range a, if Feeds σ.keys w (σ.set b) (σ.signed b) r j then D (word σ w j b) else 0

theorem number_join (a b : Common.Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  simp [Rust.number, Nat.ofDigits_append]
theorem kOf_read (t : Tape) (i : ℕ) : kOf (read t i 32) = whole fun c => D (number (read t (i + 8 * c) 8)) := by
  have lt : ∀ j, number (read t j 8) < 2 ^ 64 := fun j => by have := number_lt (read t j 8); rw [read_length] at this; exact this
  rw [kOf, show 32 = 8 + (8 + (8 + 8)) from rfl, read_add, read_add, read_add, number_join, number_join, number_join]
  simp only [read_length, show 256 ^ 8 = 2 ^ 64 by norm_num]
  rw [digits_add _ (lt _), digits_add _ (lt _), digits_add _ (lt _)]
  simp [whole, Nat.add_assoc]
theorem ite_sum (s : Finset ℕ) (c : Bool) (f : ℕ → K) : (if c then ∑ b ∈ s, f b else 0) = ∑ b ∈ s, if c then f b else 0 := by
  cases c <;> simp
theorem whole_sum (s : Finset ℕ) (p : ℕ → Prop) [∀ b, Decidable (p b)] (f : ℕ → ℕ → K) :
    (whole fun t => ∑ b ∈ s, if p b then f b t else 0) = ∑ b ∈ s, if p b then whole (f b) else 0 := by
  simp only [whole, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by split <;> simp
theorem count_rows : ∀ h ∈ [1, 2], ∀ v < if h = 1 then 16 else 256, ∀ c < 9,
    ((List.range (16 * h)).filter fun r => (bitsOf r).testBit c && if r < 16 then v % 16 = r else v / 16 = r - 16).length =
      if c = 8 then 1 else (v.testBit c).toNat := by decide +kernel
theorem sum_rows {h v c : ℕ} (hh : h = 1 ∨ h = 2) (hv : v < if h = 1 then 16 else 256) (hc : c < 9) (y : K) :
    (∑ r ∈ Finset.range (16 * h), if (bitsOf r).testBit c then (if InRow v r then y else 0) else 0) =
      ((if c = 8 then 1 else (v.testBit c).toNat : ℕ) : K) * y := by
  rw [← count_rows h (by simpa using hh) v hv c hc, ← nsmul_eq_mul, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← Finset.sum_const, List.toFinset_filter, List.toFinset_range, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold InRow
  by_cases a : (bitsOf r).testBit c <;> by_cases b : r < 16 <;> simp [a, b]
theorem wt_facts {k : seed_engine.keys.Keys} (hk : Seeded k) (s : Usize) (hs : s.val < k.terms.slots.val) {V : ℕ} (hV : V < 2 ^ k.terms.n.val) :
    wt k s.val V < 2 ^ degreeOf k.terms ∧ inE (degreeOf k.terms) (wt k s.val V) = phiE k s.val V := by
  have : V < 2 ^ 32 := hV.trans_le (Nat.pow_le_pow_right two_pos (by have := hk.valid.2.2.1; omega))
  have e : (⟨BitVec.ofNat 32 V⟩ : U32).val = V := u32_mk_val _ this
  obtain ⟨o, -, ho⟩ := spec_imp_exists (overE_spec hk s hs)
  obtain ⟨z, -, hz⟩ := spec_imp_exists (ho ⟨BitVec.ofNat 32 V⟩ (e.symm ▸ hV))
  rw [e] at hz
  rw [wt, ← IsE.coords (degree_of hk.valid).1 hz]
  exact hz

section
variable {σ : Source} (hk : Seeded σ.keys) {w : List Want} (hs : ∀ a ∈ w, a.slot.val < σ.keys.terms.slots.val) {x : sources.Rows}
  (h : Summed σ w σ.keys.sets.val.length x) {i : ℕ} (hi : i < w.length)
include hk hs h hi
theorem plane_eq {c : ℕ} (hc : c < 9) :
    (∑ a ∈ Finset.range (16 * halvesOf σ.keys), if (bitsOf a).testBit c then whole fun t => cell x a (4 * i + t) else 0) =
      ∑ b ∈ σ.giving (w[i]!).owner.val, ((if c = 8 then 1 else ((wt σ.keys (w[i]!).slot.val (σ.signed b)).testBit c).toNat : ℕ) : K) *
        σ.pieceK (w[i]!).block.val b := by
  obtain ⟨hh, hd⟩ := halves_cases hk
  have hm : w[i]! ∈ w := by rw [getElem!_pos w i hi]; exact List.getElem_mem _
  have e : ∀ a < 16 * halvesOf σ.keys, (whole fun t => cell x a (4 * i + t)) = ∑ b ∈ Finset.range σ.keys.sets.val.length,
      if σ.set b &&& (w[i]!).owner.val = 0 ∧ InRow (wt σ.keys (w[i]!).slot.val (σ.signed b)) a then σ.pieceK (w[i]!).block.val b else 0 := by
    intro a ha
    have d : ∀ t < 4, cell x a (4 * i + t) = ∑ b ∈ Finset.range σ.keys.sets.val.length,
        if σ.set b &&& (w[i]!).owner.val = 0 ∧ InRow (wt σ.keys (w[i]!).slot.val (σ.signed b)) a then
          D (number (read (σ.tape b) (16 * (w[i]!).block.val + 8 * t) 8)) else 0 := fun t ht => by
      rw [h a ha _ (by omega)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [word, show (4 * i + t) % 4 = t by omega, show (4 * i + t) / 4 = i by omega]
      exact ite_iff (by rw [Feeds, show (4 * i + t) / 4 = i by omega])
    have := whole_sum (Finset.range σ.keys.sets.val.length)
      (fun b => σ.set b &&& (w[i]!).owner.val = 0 ∧ InRow (wt σ.keys (w[i]!).slot.val (σ.signed b)) a)
      fun b t => D (number (read (σ.tape b) (16 * (w[i]!).block.val + 8 * t) 8))
    simp only [← kOf_read] at this
    rw [whole, d 0 (by omega), d 1 (by omega), d 2 (by omega), d 3 (by omega)]
    exact this
  rw [Source.giving, Finset.sum_filter, Finset.sum_congr rfl fun a ha => by rw [e a (Finset.mem_range.1 ha), ite_sum],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  split
  · rename_i c0
    rw [← sum_rows hh (v := wt σ.keys _ (σ.signed b)) ((wt_facts hk _ (hs _ hm) (signed_lt hk (Finset.mem_range.1 hb))).1.trans_le hd) hc]
    exact Finset.sum_congr rfl fun a _ => by simp only [c0, true_and]
  · rename_i c0
    exact Finset.sum_eq_zero fun a _ => by simp only [c0, false_and, if_false, ite_self]
theorem own_eq : (∑ a ∈ Finset.range (16 * halvesOf σ.keys), if (bitsOf a).testBit 8 then whole fun t => cell x a (4 * i + t) else 0) =
    σ.ownK (w[i]!).block.val (w[i]!).owner.val := by
  rw [plane_eq hk hs h hi (by omega)]; simp [Source.ownK, Source.total]
theorem point_eq : (∑ c ∈ Finset.range (degreeOf σ.keys.terms), zeta (degreeOf σ.keys.terms) ^ c *
    ∑ a ∈ Finset.range (16 * halvesOf σ.keys), if (bitsOf a).testBit c then whole fun t => cell x a (4 * i + t) else 0) =
      σ.pointK (w[i]!).block.val (w[i]!).slot.val (w[i]!).owner.val := by
  have m8 := (degree_of hk.valid).1.bounds.2.1
  have hm : w[i]! ∈ w := by rw [getElem!_pos w i hi]; exact List.getElem_mem _
  rw [Finset.sum_congr rfl fun c hc => by rw [plane_eq hk hs h hi (by have := Finset.mem_range.1 hc; omega), Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨lt, e⟩ := wt_facts hk _ (hs _ hm) (signed_lt hk (Finset.mem_range.1 (Finset.mem_filter.1 hb).1))
  change _ = _ * phiE σ.keys _ (σ.signed b)
  rw [← e, inE, digits_eq _ lt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [if_neg (by have := Finset.mem_range.1 hc; omega)]
  ring
end

theorem points_spec (W : Words64) {σ : Source} (hk : Seeded σ.keys) (w : Slice Want) (hw : w.val.length < 2 ^ 40)
    (hs : ∀ a ∈ w.val, a.slot.val < σ.keys.terms.slots.val) (x : sources.Rows) (hx : Fixed σ.keys w.val x)
    (h : Summed σ w.val σ.keys.sets.val.length x) (e : seed_engine.small.Small) (he : IsSmall e (degreeOf σ.keys.terms))
    (z : Array seed_engine.k.K 8#usize) (hz : ArePowers (degreeOf σ.keys.terms) z) (u v : alloc.vec.Vec seed_engine.k.K)
    (hu : u.val.length = w.val.length) (hv : v.val.length = w.val.length) :
    sources.expand_under_loop0 ⟨0#usize, w.len⟩ x e z u v ⦃ u' v' =>
      elsK u'.val = w.val.map (fun a => σ.pointK a.block.val a.slot.val a.owner.val) ∧
      elsK v'.val = w.val.map fun a => σ.ownK a.block.val a.owner.val ⦄ := by
  have m8 := he.1.bounds.2.1
  have em := he.2.1
  unfold sources.expand_under_loop0
  refine index_loop _ (fun j (s : alloc.vec.Vec seed_engine.k.K × alloc.vec.Vec seed_engine.k.K) => s.1.val.length = w.val.length ∧
    s.2.val.length = w.val.length ∧ ∀ i < j, elK s.1.val[i]! = σ.pointK (w.val[i]!).block.val (w.val[i]!).slot.val (w.val[i]!).owner.val ∧
      elK s.2.val[i]! = σ.ownK (w.val[i]!).block.val (w.val[i]!).owner.val) _ _ _ _ (by simp) ⟨hu, hv, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi ee ⟨la, lb, q⟩
    have hi : i.val < w.val.length := by simpa using hi
    dsimp only at la lb q
    simp only [sources.expand_under_loop0.body, ee, bind_tc_ok]
    refine spec_bind (planes_spec W hk hw x hx i hi) fun pl hpl => ?_
    step as ⟨s, hs1, ls⟩
    step as ⟨t, ht1, lt⟩
    have ls : s.val.length = e.m.val := ls
    have lt : t.val.length = e.m.val := lt
    refine spec_bind (dotK_spec s t (by omega)) fun y hy => ?_
    step as ⟨_, back, _, hback⟩
    step as ⟨o, ho⟩
    step as ⟨_, back', _, hback'⟩
    refine ⟨_, rfl, by simp [hback, la], by simp [hback', lb], fun j hj => ?_⟩
    dsimp only
    rw [hback, hback', alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), get_set _ _ _ _ (by omega)]
    split
    · subst j
      refine ⟨?_, by rw [ho, ← getElem!_pos, ← own_eq hk hs h hi]; exact hpl 8 (by omega)⟩
      rw [hy, Gaps.dot_sum (by omega), ← point_eq hk hs h hi, ls, em]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc := Finset.mem_range.1 hc
      rw [hs1, ht1, List.getElem!_slice _ _ _ _ (by simp; omega), List.getElem!_slice _ _ _ _ (by simp; omega), Nat.zero_add, to_slice_val, to_slice_val, hpl c (by omega),
        ← Gaps.elsK_getD _ (by simp; omega), hz]
      simp [List.getD_eq_getElem?_getD, show c < 8 by omega, hc]
    · exact q j (by omega)
  · rintro it it' ⟨a, b⟩ ee ⟨la, lb, q⟩
    dsimp only at la lb q
    simp only [sources.expand_under_loop0.body, ee, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Gaps.elsK_ext (by simp [la]) fun j hj => ?_, Gaps.elsK_ext (by simp [lb]) fun j hj => ?_⟩
    · rw [(q j (by simp; omega)).1, getElem!_pos w.val j (by omega)]; simp [List.getD_eq_getElem?_getD, show j < w.val.length by omega]
    · rw [(q j (by simp; omega)).2, getElem!_pos w.val j (by omega)]; simp [List.getD_eq_getElem?_getD, show j < w.val.length by omega]

end Refine.Frazil.Sources
