import Refine.SeedEngine.Proof.K.Basic
import Refine.SeedEngine.Proof.ListsK
/-! # The image of E in K -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine

theorem elsK_getD (l : List k.K) {c : ℕ} (h : c < l.length) : (elsK l).getD c 0 = elK l[c]! := by
  simp [elsK, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, getElem!_pos l c h]
theorem power_at {m : ℕ} {z : Array k.K 8#usize} (hz : ArePowers m z) {c : ℕ} (h : c < 8) :
    elK z.val[c]! = if c < m then zeta m ^ c else 0 := by
  rw [← elsK_getD _ (by simpa using h), hz]
  simp [List.getD_eq_getElem?_getD, h]
theorem arePowers_of {m : ℕ} {z : Array k.K 8#usize} (h : ∀ c < 8, elK z.val[c]! = if c < m then zeta m ^ c else 0) :
    ArePowers m z := by
  refine List.ext_getElem (by simp [elsK]) fun c h1 h2 => ?_
  have hc : c < 8 := by simpa using h2
  have hl : c < z.val.length := by simpa using hc
  have := h c hc
  rw [getElem!_pos z.val c hl] at this
  simpa [elsK] using this

theorem dot_range {R : Type} [CommRing R] (a b : List R) (h : a.length = b.length) :
    dot a b = ∑ c ∈ Finset.range a.length, a.getD c 0 * b.getD c 0 := by
  induction a generalizing b with
  | nil => simp [dot]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have := ih b (by simpa using h)
      simp only [dot] at this
      simp only [dot, List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', this, List.getD_cons_succ,
        List.getD_cons_zero, add_comm]
theorem elK_bits (p : k.K) : elK p = ∑ a ∈ Finset.range 256, (((p.val[a / 64]!).val.testBit (a % 64)).toNat : K) * gen ^ a := by
  have h : wide p.val < 2 ^ 256 := by simpa using wide_lt p.val
  rw [elK, digits_eq gen h]
  exact Finset.sum_congr rfl fun a _ => by rw [← bit_eq]; rfl
/-- Word j of part c. -/
def cell (p : Array k.K 8#usize) (c j : ℕ) : U64 := (p.val[c]!).val[j]!
theorem cell_set (x : Array k.K 8#usize) (c t : Usize) (v : U64) (hc : c.val < 8) (ht : t.val < 4) (d j : ℕ) :
    cell (x.set c (Std.Array.set (x.val[c.val]!) t v)) d j = if d = c.val ∧ j = t.val then v else cell x d j := by
  unfold cell
  by_cases h : d = c.val
  · subst h
    by_cases h' : j = t.val
    · subst h'; rw [if_pos ⟨rfl, rfl⟩]; simp_lists
    · rw [if_neg (by omega)]; simp_lists
  · rw [if_neg (by omega)]; simp_lists

theorem pack_inner (planes : Slice U64) (w i c : Usize) (p : Array k.K 8#usize) (hc : c.val < 8)
    (hl : (c.val + 1) * w.val ≤ planes.val.length) (hi : i.val + 4 ≤ Usize.max) :
    k.pack_loop0_loop0 ⟨0#usize, 4#usize⟩ planes w i p c ⦃ r => ∀ d < 8, ∀ j < 4, cell r d j =
      if d = c.val ∧ i.val + j < w.val then planes.val[c.val * w.val + i.val + j]! else cell p d j ⦄ := by
  unfold k.pack_loop0_loop0
  refine index_loop _ (fun t r => ∀ d < 8, ∀ j < 4, cell r d j =
      if d = c.val ∧ j < t ∧ i.val + j < w.val then planes.val[c.val * w.val + i.val + j]! else cell p d j) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro t it it' x ht e I
    have ht : t.val < 4 := ht
    have hp := planes.property
    have hw : (c.val + 1) * w.val = c.val * w.val + w.val := by ring
    simp only [k.pack_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    split
    · rename_i hlt
      have hlt : i1.val < w.val := hlt
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨k1, back, h6, h7⟩
      step as ⟨a, h8⟩
      refine ⟨_, rfl, fun d hd j hj => ?_⟩
      have e1 : k1 = x.val[c.val]! := by rw [h6]; simp_lists
      have e2 : i5 = planes.val[c.val * w.val + i.val + t.val]! := by rw [h5, ← h2, ← h3, ← h4]; simp_lists
      rw [h7, h8, e1, cell_set x c t i5 hc ht, I d hd j hj]
      by_cases c' : d = c.val ∧ j = t.val
      · rw [if_pos c', if_pos (by omega), e2, c'.2]
      · rw [if_neg c']; exact if_congr (by omega) rfl rfl
    · rename_i hlt
      have hlt : ¬ i1.val < w.val := hlt
      refine (spec_ok _).2 ⟨_, rfl, fun d hd j hj => ?_⟩
      rw [I d hd j hj]
      exact if_congr (by omega) rfl rfl
  · intro it it' x e I
    simp only [k.pack_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun d hd j hj => ?_⟩
    rw [I d hd j hj]
    exact if_congr (by simp; omega) rfl rfl

theorem pack_outer (planes : Slice U64) (n w i : Usize) (hn : n.val ≤ 8)
    (hl : n.val * w.val ≤ planes.val.length) (hi : i.val + 4 ≤ Usize.max) :
    k.pack_loop0 ⟨0#usize, n⟩ planes w i (Array.repeat 8#usize k.K.ZERO) ⦃ r => ∀ d < n.val, ∀ j < 4, cell r d j =
      if i.val + j < w.val then planes.val[d * w.val + i.val + j]! else 0#u64 ⦄ := by
  unfold k.pack_loop0
  refine index_loop _ (fun t r => ∀ d < 8, ∀ j < 4, cell r d j =
      if d < t ∧ i.val + j < w.val then planes.val[d * w.val + i.val + j]! else 0#u64) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro d hd j hj
    rw [if_neg (by simp), cell]
    interval_cases d <;> interval_cases j <;> simp [k.K.ZERO, Array.repeat]
  · intro t it it' x ht e I
    simp only [k.pack_loop0.body, e, bind_tc_ok]
    refine spec_bind (pack_inner planes w i t x (by omega) ((Nat.mul_le_mul_right _ ht).trans hl) hi) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun d hd j hj => ?_⟩
    rw [hr d hd j hj, I d hd j hj]
    by_cases c : d = t.val
    · subst c; by_cases c' : i.val + j < w.val <;> simp [c']
    · rw [if_neg (by omega)]; exact if_congr (by omega) rfl rfl
  · intro it it' x e I
    simp only [k.pack_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun d hd j hj => ?_⟩
    rw [I d (by omega) j hj]
    exact if_congr (by omega) rfl rfl

theorem pack_within {m} (z : Array k.K 8#usize) (n : Usize) (planes : Slice U64) (w i : Usize) (hm : Degree m) (hz : ArePowers m z)
    (h1 : 1 ≤ n.val) (hn : n.val ≤ m) (hl : n.val * w.val ≤ planes.val.length) (hi : i.val + 4 ≤ Usize.max) :
    k.pack z n planes w i ⦃ r => elK r = ∑ a ∈ Finset.range 256 with 64 * i.val + a < 64 * w.val,
      gen ^ a * ∑ c ∈ Finset.range n.val, ((bit planes.val (64 * (c * w.val) + (64 * i.val + a))).toNat : K) * zeta m ^ c ⦄ := by
  have h8 : n.val ≤ 8 := by rcases hm with h | h | h <;> omega
  unfold k.pack
  refine spec_bind (pack_outer planes n w i h8 hl hi) fun p hp => ?_
  step as ⟨s, hs, ls⟩
  step as ⟨s1, hs1, ls1⟩
  have ls : s.val.length = n.val := ls
  have ls1 : s1.val.length = n.val := ls1
  refine spec_mono (dotK_spec s s1 (by omega)) fun r hr => ?_
  rw [hr, dot_range _ _ (by simp [elsK, ls, ls1]), show (elsK s.val).length = n.val by simp [elsK, ls], Finset.sum_filter]
  have : ∀ c ∈ Finset.range n.val, (elsK s.val).getD c 0 * (elsK s1.val).getD c 0 = ∑ a ∈ Finset.range 256,
      if 64 * i.val + a < 64 * w.val then
        gen ^ a * (((bit planes.val (64 * (c * w.val) + (64 * i.val + a))).toNat : K) * zeta m ^ c) else 0 := by
    intro c hc
    have hc : c < n.val := by simpa using hc
    have e1 : (elsK s.val).getD c 0 = zeta m ^ c := by
      have := power_at hz (show c < 8 by omega)
      rw [if_pos (by omega)] at this
      rw [← this, elsK_getD _ (by omega), hs]; congr 1; simp_lists
    have e2 : (elsK s1.val).getD c 0 = elK p.val[c]! := by
      rw [elsK_getD _ (by omega), hs1]; congr 1; simp_lists
    rw [e1, e2, elK_bits, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha : a < 256 := by simpa using ha
    have := hp c hc (a / 64) (by omega)
    rw [cell] at this
    rw [this, bit_eq, show (64 * (c * w.val) + (64 * i.val + a)) / 64 = c * w.val + i.val + a / 64 by omega,
      show (64 * (c * w.val) + (64 * i.val + a)) % 64 = a % 64 by omega]
    by_cases h : i.val + a / 64 < w.val
    · rw [if_pos h, if_pos (by omega)]; ring
    · rw [if_neg h, if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · rw [Finset.mul_sum]
  · simp
@[step] theorem pack_spec {m} (z : Array k.K 8#usize) (n : Usize) (planes : Slice U64) (w i : Usize) (hm : Degree m) (hz : ArePowers m z)
    (h1 : 1 ≤ n.val) (hn : n.val ≤ m) (hl : planes.val.length = n.val * w.val) (hi : i.val + 4 ≤ Usize.max) :
    k.pack z n planes w i ⦃ r => elK r = ∑ a ∈ Finset.range 256 with 64 * i.val + a < 64 * w.val,
      gen ^ a * ∑ c ∈ Finset.range n.val, ((bit planes.val (64 * (c * w.val) + (64 * i.val + a))).toNat : K) * zeta m ^ c ⦄ :=
  pack_within z n planes w i hm hz h1 hn hl.ge hi

theorem root_at {m : ℕ} (h : Degree m) : elK k.ROOTS.val[(if m = 2 then 0 else if m = 4 then 1 else 2 : ℕ)]! = zeta m := by
  obtain ⟨h2, h4, h8⟩ := zeta_eq
  rcases h with rfl | rfl | rfl
  · rw [h2, elK]; congr 1; simp [k.ROOTS, Array.make, wide_cons]
  · rw [h4, elK]; congr 1; simp [k.ROOTS, Array.make, wide_cons]
  · rw [h8, elK]; congr 1; simp [k.ROOTS, Array.make, wide_cons]
theorem zeros_spec (x : Usize) (h : Degree x.val) : core.num.Usize.trailing_zeros x
    ⦃ r => r.val = (if x.val = 2 then 0 else if x.val = 4 then 1 else 2) + 1 ⦄ := by
  rw [core.num.Usize.trailing_zeros, spec_ok]
  show (BitVec.ofNat 32 _).toNat = _
  rcases System.Platform.numBits_eq with e | e <;> rcases h with h | h | h <;> rw [e, h] <;> decide +kernel

@[step] theorem powers_spec {m} (e : small.Small) (h : IsSmall e m) : k.K.powers e ⦃ ArePowers m ⦄ := by
  obtain ⟨hd, rfl, -⟩ := h
  have hm : 2 ≤ e.m.val ∧ e.m.val ≤ 8 := by rcases hd with h | h | h <;> omega
  unfold k.K.powers
  refine spec_bind (zeros_spec e.m hd) fun i hi => ?_
  have h3 : 1 ≤ i.val ∧ i.val ≤ 3 := by rw [hi]; split_ifs <;> omega
  step as ⟨i1, h1⟩
  have h1 : i1.val = i.val := by rw [h1]; scalar_tac
  step as ⟨i2, h2⟩
  step as ⟨z, hz⟩
  have hz : elK z = zeta e.m.val := by
    rw [← root_at hd, show (if e.m.val = 2 then 0 else if e.m.val = 4 then 1 else 2 : ℕ) = i2.val by omega, hz]
    congr 1; simp_lists
  step as ⟨a, ha⟩
  have a0 : ∀ c < 8, elK a.val[c]! = if c = 0 then 1 else 0 := by
    intro c hc
    rw [ha]
    interval_cases c <;> simp [Array.repeat]
  unfold k.K.powers_loop
  refine spec_mono (fill_loop _ (fun c v => elK v = zeta e.m.val ^ c) _ _ a (by simp; omega) (by simp; omega) ?_ ?_) ?_
  · intro c it it' x c1 c2 ee done rest
    have c1 : 1 ≤ c.val := c1
    simp only [k.K.powers_loop.body, ee, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    have hu : elK u = zeta e.m.val ^ j.val := by
      have : u = x.val[j.val]! := by rw [hu]; simp_lists
      rw [this]
      by_cases c0 : j.val = 0
      · rw [rest _ (.inl (by simp; omega)), a0 _ (by omega), if_pos c0, c0, pow_zero]
      · exact done _ (by simp; omega) (by omega)
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    exact ⟨v, by rw [hv, hu, hz, ← pow_succ]; congr 1; omega, by rw [hy]⟩
  · intro it it' x ee
    simp [k.K.powers_loop.body, ee]
  · rintro r ⟨p1, p2⟩
    refine arePowers_of fun c hc => ?_
    by_cases c0 : c = 0
    · rw [p2 _ (.inl (by simp; omega)), a0 _ hc, if_pos c0, if_pos (by omega), c0, pow_zero]
    · split
      · exact p1 _ (by simp; omega) ‹_›
      · rw [p2 _ (.inr (by omega)), a0 _ hc, if_neg c0]

@[step] theorem embedK_spec {m x} (e : small.Small) (a : U8) (h : IsSmall e m) (ha : IsE m a x) : k.K.embed e a ⦃ r => elK r = x ⦄ := by
  unfold k.K.embed
  refine spec_bind (powers_spec e h) fun z hz => ?_
  obtain ⟨hd, rfl, -⟩ := h
  have hm : e.m.val ≤ 8 := by rcases hd with h | h | h <;> omega
  unfold k.K.embed_loop
  refine index_loop _ (fun t r => elK r = ∑ c ∈ Finset.range t, ((a.val.testBit c).toNat : K) * zeta e.m.val ^ c) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro c it it' y hc ee I
    simp only [k.K.embed_loop.body, ee, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have hv : v.val = (a.val.testBit c.val).toNat := by
      rw [hv, UScalar.val_and, hu, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    split
    · rename_i one
      have one : (a.val.testBit c.val).toNat = 1 := by rw [← hv, one]; rfl
      step as ⟨p, hp⟩
      step as ⟨o, ho⟩
      have hp : elK p = zeta e.m.val ^ c.val := by
        have := power_at hz (show c.val < 8 by omega)
        rw [if_pos hc] at this
        rw [← this, hp]; congr 1; simp_lists
      exact ⟨_, rfl, by rw [ho, I, hp, Finset.sum_range_succ, one]; simp⟩
    · rename_i one
      have zero : (a.val.testBit c.val).toNat = 0 := by
        have : ¬ v.val = 1 := fun q => one (UScalar.eq_of_val_eq q)
        have := Bool.toNat_le (a.val.testBit c.val)
        omega
      exact (spec_ok _).2 ⟨_, rfl, by rw [I, Finset.sum_range_succ, zero]; simp⟩
  · intro it it' y ee I
    simp only [k.K.embed_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I, ← ha.2, inE, digits_eq _ ha.1]⟩

end Refine.SeedEngine.Proof
