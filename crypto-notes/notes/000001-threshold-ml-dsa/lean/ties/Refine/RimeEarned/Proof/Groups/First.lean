import Refine.RimeEarned.Proof.Groups.Sets
import Refine.RimeEarned.Proof.Groups.First.Math
/-! # The first set with a window that holds two parties -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
omit [rime_earned.Ext] in section
/-- One turn of lowest. -/
def lowStep (x : ℕ × ℕ) : ℕ × ℕ := (x.1 ||| (x.2 &&& ((2 ^ 32 - x.2) % 2 ^ 32)), x.2 &&& ((x.2 + (2 ^ 32 - 1)) % 2 ^ 32))
theorem low_run : ∀ s ≤ 25, ∀ n ≤ 25 - s, ∀ k ≤ 8, (lowStep^[k] (0, all (s + n) ^^^ all s)).1 = all (s + min k n) ^^^ all s := by decide +kernel
theorem low_size : ∀ s ≤ 25, ∀ n ≤ 25 - s, size (all (s + n) ^^^ all s) = n := by decide +kernel
theorem testBit_span (s n u : ℕ) : (all (s + n) ^^^ all s).testBit u = true ↔ s ≤ u ∧ u < s + n := by
  rw [Nat.testBit_xor, testBit_all, testBit_all]
  by_cases a : u < s + n <;> by_cases b : u < s <;> simp [a, b] <;> omega
end
theorem lowest_spec (set : U32) (c : Usize) {s n : ℕ} (hs : s ≤ 25 ∧ n ≤ 25 - s) (e : set.val = all (s + n) ^^^ all s) (hc : c.val ≤ 8) :
    groups.sets.lowest set c ⦃ r => if c.val ≤ n then ∃ x, r = some x ∧ ∀ u, x.val.testBit u = true ↔ s ≤ u ∧ u < s + c.val else r = none ⦄ := by
  unfold groups.sets.lowest groups.sets.lowest_loop
  refine spec_bind (index_loop _ (fun k (y : U32 × U32) => (y.1.val, y.2.val) = lowStep^[k] (0, set.val))
    (fun o : U32 => o.val = (lowStep^[c.val] (0, set.val)).1) _ _ _ (by simp) rfl ?_ ?_) fun o ho => ?_
  · rintro j it it' ⟨o, l⟩ _ en h
    simp only [groups.sets.lowest_loop.body, en, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [Function.iterate_succ_apply', ← h, lowStep]
    simp only [UScalar.val_or, UScalar.val_and, hy, core.num.U32.wrapping_sub_val_eq, Scalar.size_eq]
    rfl
  · rintro it it' ⟨o, l⟩ en h
    simp only [groups.sets.lowest_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, congrArg Prod.fst h⟩
  rw [e, low_run s hs.1 n hs.2 _ hc] at ho
  refine spec_bind (ones_spec o) fun i hi => ?_
  rw [ho, low_size s hs.1 _ (by omega)] at hi
  simp only [lift, bind_tc_ok]
  split_ifs with a b b
  · exact (spec_ok _).2 ⟨_, rfl, fun u => by rw [ho, min_eq_left b, testBit_span]⟩
  · have := congrArg UScalar.val a; omega
  · exact absurd (UScalar.eq_of_val_eq (by omega)) a
  · exact (spec_ok _).2 rfl
theorem found_spec (both : U32) {i j : ℕ} (hb : both.val = 2 ^ i ||| 2 ^ j) (list : alloc.vec.Vec U32) :
    groups.sets.first_with_loop0_loop0_loop0 ⟨0#usize, list.len⟩ both list 0#u32
      ⦃ r => r.val = ((nats list.val).find? fun H => H.testBit i && H.testBit j).getD 0 ⦄ := by
  unfold groups.sets.first_with_loop0_loop0_loop0
  refine index_loop _ (fun k (o : U32) => o.val = (((nats list.val).drop (list.val.length - k)).find? fun H => H.testBit i && H.testBit j).getD 0)
    _ _ _ _ (by simp) (by rw [List.drop_of_length_le (by simp)]; rfl) ?_ ?_
  · intro k it it' o hk en h
    have hk : k.val < list.val.length := by simpa using hk
    have ln : list.len.val = list.val.length := by simp
    simp only [groups.sets.first_with_loop0_loop0_loop0.body, en, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    refine spec_bind (vec_index list b (by omega)) fun w hw => ?_
    have cut := List.drop_eq_getElem_cons (l := nats list.val) (i := b.val) (by simp; omega)
    have ew : (nats list.val)[b.val]'(by simp; omega) = w.val := by rw [hw, getElem!_pos _ _ (by omega)]; simp [nats]
    have test : (w &&& both) = both ↔ (w.val.testBit i && w.val.testBit j) = true := by
      rw [UScalar.eq_equiv, UScalar.val_and, Nat.and_comm, sub_iff, hb]
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff, Bool.and_eq_true]
      exact ⟨fun g => ⟨g i (.inl rfl), g j (.inr rfl)⟩, fun g u c => by rcases c with rfl | rfl; exacts [g.1, g.2]⟩
    rw [show list.val.length - (k.val + 1) = b.val by omega, cut, ew, show b.val + 1 = list.val.length - k.val by omega, List.find?_cons]
    split_ifs with c
    · step as ⟨a', ha'⟩
      step as ⟨b', hb''⟩
      refine spec_bind (vec_index list b' (by omega)) fun w' hw' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [test.1 c, hw', show b'.val = b.val by omega, ← hw]; rfl
    · exact (spec_ok _).2 ⟨_, rfl, by rw [(Bool.not_eq_true _).mp fun g => c (test.2 g)]; exact h⟩
  · intro it it' o en h
    simp only [groups.sets.first_with_loop0_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
def pairOf (o : Option (U32 × U32)) : Option (ℕ × ℕ) := o.map fun x => (x.1.val, x.2.val)
theorem inner_spec {N i j : ℕ} (hN : N ≤ 25) (hi : i < N) (hj : j < N) (hij : i ≠ j) (h z a e : Usize) (h0 : 0 < h.val ∧ h.val ≤ 32)
    (hz : z.val ≤ 9) (he : a.val + e.val + 1 = z.val) (both below between above : U32) (hb : both.val = 2 ^ i ||| 2 ^ j)
    (h1 : below.val = all (0 + min i j) ^^^ all 0) (h2 : between.val = all (min i j + 1 + (max i j - min i j - 1)) ^^^ all (min i j + 1))
    (h3 : above.val = all (max i j + 1 + (N - max i j - 1)) ^^^ all (max i j + 1)) (best)
    (g : Best N h.val i j z.val (fun x _ => x < a.val) (pairOf best)) :
    groups.sets.first_with_loop0_loop0 ⟨0#usize, e⟩ h z both below between above best a
      ⦃ r => Best N h.val i j z.val (fun x _ => x < a.val + 1) (pairOf r) ⦄ := by
  unfold groups.sets.first_with_loop0_loop0
  refine index_loop _ (fun k o => Best N h.val i j z.val (fun x y => x < a.val ∨ x = a.val ∧ y < k) (pairOf o)) _ _ _ _ (by simp)
    (g.mono fun _ _ _ => by simp) ?_ ?_
  · intro b it it' o hb' en g
    have next {o'} (g' : Best N h.val i j z.val (fun x y => (x < a.val ∨ x = a.val ∧ y < b.val) ∨ x = a.val ∧ y = b.val) o') :
      Best N h.val i j z.val (fun x y => x < a.val ∨ x = a.val ∧ y < b.val + 1) o' := g'.mono fun _ _ _ => by omega
    have skip (n : ¬ Valid N i j z.val a.val b.val) := next (g.keep fun v => absurd v n)
    simp only [groups.sets.first_with_loop0_loop0.body, en, bind_tc_ok, lift, uncurry_apply_pair]
    refine spec_bind (lowest_spec below a (by omega) h1 (by omega)) fun o1 e1 => ?_
    refine spec_bind (lowest_spec between b (by omega) h2 (by omega)) fun o2 e2 => ?_
    step as ⟨c0, f0⟩
    step as ⟨c1, f1⟩
    step as ⟨c, f2⟩
    refine spec_bind (lowest_spec above c (by omega) h3 (by omega)) fun o3 e3 => ?_
    by_cases d1 : a.val ≤ min i j
    swap
    · rw [if_neg d1] at e1; subst e1
      exact (spec_ok _).2 ⟨_, rfl, skip fun v => d1 v.2.1⟩
    rw [if_pos d1] at e1
    obtain ⟨x, rfl, hx⟩ := e1
    by_cases d2 : b.val ≤ max i j - min i j - 1
    swap
    · rw [if_neg d2] at e2; subst e2
      exact (spec_ok _).2 ⟨_, rfl, skip fun v => d2 (by have := v.2.2.1; omega)⟩
    rw [if_pos d2] at e2
    obtain ⟨y, rfl, hy⟩ := e2
    by_cases d3 : c.val ≤ N - max i j - 1
    swap
    · rw [if_neg d3] at e3; subst e3
      exact (spec_ok _).2 ⟨_, rfl, skip fun v => d3 (by have := v.2.2.2; omega)⟩
    rw [if_pos d3] at e3
    obtain ⟨w, rfl, hw⟩ := e3
    have v : Valid N i j z.val a.val b.val := by unfold Valid; omega
    have es : (both ||| x ||| y ||| w).val = canon i j z.val a.val b.val := bits_ext fun u => by
      rw [testBit_canon v]
      simp only [UScalar.val_or, hb, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff, hx, hy, hw]
      omega
    dsimp only
    generalize both ||| x ||| y ||| w = set at es
    refine spec_bind (windows_spec set h h0) fun list hl => spec_bind (found_spec both hb list) fun found hf => ?_
    rw [hl, es] at hf
    have hf : found.val = (win h.val i j (canon i j z.val a.val b.val)).getD 0 := hf
    have nz : (found != 0#u32) = true ↔ (win h.val i j (canon i j z.val a.val b.val)).isSome := by
      rw [bne_iff_ne, Ne, UScalar.eq_equiv, hf]
      rcases k : win h.val i j (canon i j z.val a.val b.val) with _ | H
      · simp
      · have := List.find?_some k
        simp only [Option.getD_some, Option.isSome_some, iff_true]
        rintro (rfl : H = 0); simp at this
    have take (c : (found != 0#u32) = true) (k : ∀ y ∈ pairOf o, Before (canon i j z.val a.val b.val) y.1) :
        Best N h.val i j z.val (fun x y => x < a.val ∨ x = a.val ∧ y < b.val + 1) (pairOf (some (set, found))) := by
      obtain ⟨H, k'⟩ := Option.isSome_iff_exists.1 (nz.1 c)
      rw [k'] at hf
      have := next (g.take v k' k)
      rwa [← es, show H = found.val from hf.symm] at this
    rcases o with _ | ⟨other, ow⟩
    · simp only [bind_tc_ok, uncurry_apply_pair, if_true]
      split_ifs with c
      · exact (spec_ok _).2 ⟨_, rfl, take c fun _ q => by cases q⟩
      · exact (spec_ok _).2 ⟨_, rfl, next (g.keep fun _ q => absurd (nz.2 q) c)⟩
    · obtain ⟨a', b', d, v', eo, -⟩ := g.2 _ rfl
      have ne : set.val ≠ other.val := fun q => by
        have := canon_inj v v' (es.symm.trans (q.trans eo)); omega
      obtain ⟨t1, t2, t3⟩ := before_low set.hBounds other.hBounds ne
      have et := u32_mk_val ((List.range 32).findIdx (set ^^^ other).val.testBit) (by rw [UScalar.val_xor]; omega)
      simp only [core.num.U32.trailing_zeros, bind_tc_ok, uncurry_apply_pair, bind_assoc_eq]
      generalize (⟨BitVec.ofNat 32 _⟩ : U32) = t at et
      rw [UScalar.val_xor] at et
      step as ⟨s, hs, _⟩
      have bit : (s &&& 1#u32) = 1#u32 ↔ set.val.testBit t.val = true := by
        rw [UScalar.eq_equiv, UScalar.val_and, hs, Nat.testBit, show (1#u32).val = 1 from rfl, Nat.and_comm]
        simp [Nat.one_and_eq_mod_two]
      rw [et] at bit
      split_ifs with c q
      · exact (spec_ok _).2 ⟨_, rfl, take c fun _ k => by cases k; exact es ▸ t2 (bit.1 (by simpa using q))⟩
      · exact (spec_ok _).2 ⟨_, rfl, next (g.keep fun _ _ => ⟨_, rfl, es ▸ t3 fun k => q (by simpa using bit.2 k)⟩)⟩
      · exact (spec_ok _).2 ⟨_, rfl, next (g.keep fun _ q => absurd (nz.2 q) c)⟩
  · intro it it' o en g
    simp only [groups.sets.first_with_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g.mono fun _ _ v => by have := v.1; omega⟩
theorem first_with_spec (h3 : Three ρ) (n h z i j : Usize) (hn : n.val = ρ.N) (hh : h.val = ρ.h) (hz : 2 ≤ z.val ∧ z.val ≤ m ρ)
    (hi : i.val < ρ.N) (hj : j.val < ρ.N) (hij : i.val ≠ j.val) :
    groups.sets.first_with n h z i j ⦃ r => r.map (fun x => (x.1.val, x.2.val)) = firstWith ρ z.val i.val j.val ⦄ := by
  have b : ρ.N ≤ 25 ∧ 0 < h.val ∧ h.val ≤ 32 ∧ z.val ≤ 9 := by have := h3.nums; omega
  have := @usize_big
  unfold groups.sets.first_with
  step as ⟨low, hlow⟩
  refine spec_bind (core.cmp.Ord.max.trait_default_Usize.spec i j) fun high hhigh => ?_
  have hlow : low.val = min i.val j.val := by rw [hlow, core.cmp.impls.OrdUsize.min_val]
  have hhigh : high.val = max i.val j.val := by rw [hhigh, core.cmp.impls.OrdUsize.max_val]
  have : low.val < 25 ∧ high.val < 25 := by omega
  refine spec_bind (one_shl i (by omega)) fun i1 e1 => spec_bind (one_shl j (by omega)) fun i2 e2 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (all_spec low (by omega)) fun below e3 => spec_bind (all_spec high (by omega)) fun i3 e4 => ?_
  step as ⟨i4, e5⟩
  refine spec_bind (all_spec i4 (by omega)) fun i5 e6 => spec_bind (all_spec n (by omega)) fun i6 e7 => ?_
  step as ⟨i7, e8⟩
  refine spec_bind (all_spec i7 (by omega)) fun i8 e9 => ?_
  step as ⟨i9, e10⟩
  unfold groups.sets.first_with_loop0
  refine index_loop _ (fun k o => Best ρ.N h.val i.val j.val z.val (fun x _ => x < k) (pairOf o)) _ _ _ _ (by simp)
    ⟨fun _ _ d => by simp at d, fun _ d => by cases d⟩ ?_ ?_
  · intro a it it' o ha en g
    simp only [groups.sets.first_with_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨c, hc⟩
    step as ⟨e, he⟩
    refine spec_bind (inner_spec b.1 hi hj hij h z a e ⟨b.2.1, b.2.2.1⟩ b.2.2.2 (by omega) _ _ _ _ (by rw [UScalar.val_or, e1, e2])
      (by rw [e3, hlow]; simp [all]) (by rw [UScalar.val_xor, e4, e6, e5, hlow, hhigh]; congr 2; omega)
      (by rw [UScalar.val_xor, e7, e9, e8, hhigh, hn]; congr 2; omega) o g) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' o en g
    simp only [groups.sets.first_with_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := (g.mono (D' := fun _ _ => True) fun _ _ v => by have := v.1; simp; omega).first (by omega) b.2.1 hi hj hij
    rw [hh] at this
    exact this
omit [rime_earned.Ext] in
theorem firstWith_facts (h3 : Three ρ) {z i j Z H : ℕ} (h : firstWith ρ z i j = some (Z, H)) :
    Z < 2 ^ ρ.N ∧ size Z = z ∧ H ∈ windows ρ.h Z ∧ H.testBit i = true := by
  have := h3.nums
  obtain ⟨Y, hY, e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨K, hK, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  obtain ⟨s, z⟩ := (mem_ordered (lt_of_bits fun u c => by rw [testBit_all, decide_eq_true_iff] at c; omega)).1 hY
  have k := List.find?_some hK
  rw [Bool.and_eq_true] at k
  exact ⟨lt_of_bits fun u c => by simpa [testBit_all] using sub_iff.1 s u c, z, List.mem_of_find?_eq_some hK, k.1⟩
end Refine.RimeEarned.Groups
