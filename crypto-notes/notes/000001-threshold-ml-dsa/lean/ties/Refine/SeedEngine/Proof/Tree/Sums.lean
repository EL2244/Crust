import Refine.SeedEngine.Proof.Powers.Eq
import Refine.SeedEngine.Proof.Tree.SumsMath
/-! # The sums of a round -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

open Groups

theorem add_loop0_spec (n : Usize) (v : Slice k.K) (a b : Array k.K 64#usize) (hn : n.val ≤ 64) (hv : 4 * n.val ≤ v.val.length) :
    link.tree.Sums.add_loop0 ⟨0#usize, n⟩ v a b ⦃ a' b' => ∀ x < n.val,
      elK a'.val[x]! = elK v.val[4 * x]! + elK v.val[4 * x + 2]! ∧ elK b'.val[x]! = elK v.val[4 * x + 1]! + elK v.val[4 * x + 3]! ⦄ := by
  unfold link.tree.Sums.add_loop0
  refine index_loop _ (fun t (s : Array k.K 64#usize × Array k.K 64#usize) => ∀ x < t,
      elK s.1.val[x]! = elK v.val[4 * x]! + elK v.val[4 * x + 2]! ∧ elK s.2.val[x]! = elK v.val[4 * x + 1]! + elK v.val[4 * x + 3]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro t it it' ⟨a, b⟩ ht e h
    have hm : v.val.length ≤ Usize.max := v.property
    simp only [link.tree.Sums.add_loop0.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun x hx => ?_⟩
    have la : t.val < a.val.length := by have := a.property; scalar_tac
    have lb : t.val < b.val.length := by have := b.property; scalar_tac
    simp only [a1_post, a2_post, Array.set_val_eq, get_set la, get_set lb]
    split
    · subst_vars
      rw [k3_post, k6_post, get_at rfl i_post, get_at (j := 4 * t.val + 2) rfl (by omega), get_at (j := 4 * t.val + 1) rfl (by omega),
        get_at (j := 4 * t.val + 3) rfl (by omega)]
      exact ⟨rfl, rfl⟩
    · exact h x (by omega)
  · rintro it it' ⟨a, b⟩ e h
    simp only [link.tree.Sums.add_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem add_loop1_spec (n p : Usize) (v : Slice k.K) (a b : Array k.K 64#usize) (hn : n.val ≤ 64) (hv : 4 * n.val ≤ v.val.length)
    (hp : p.val ≤ 2) : link.tree.Sums.add_loop1 ⟨0#usize, n⟩ p v a b ⦃ a' b' => ∀ x < n.val,
      elK a'.val[x]! = elK v.val[4 * x + p.val]! ∧ elK b'.val[x]! = elK v.val[4 * x + p.val + 1]! ⦄ := by
  unfold link.tree.Sums.add_loop1
  refine index_loop _ (fun t (s : Array k.K 64#usize × Array k.K 64#usize) => ∀ x < t,
      elK s.1.val[x]! = elK v.val[4 * x + p.val]! ∧ elK s.2.val[x]! = elK v.val[4 * x + p.val + 1]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro t it it' ⟨a, b⟩ ht e h
    have hm : v.val.length ≤ Usize.max := v.property
    simp only [link.tree.Sums.add_loop1.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun x hx => ?_⟩
    have la : t.val < a.val.length := by have := a.property; scalar_tac
    have lb : t.val < b.val.length := by have := b.property; scalar_tac
    simp only [a1_post, a2_post, Array.set_val_eq, get_set la, get_set lb]
    split
    · rename_i c
      rw [c, get_at (j := 4 * t.val + p.val) k1_post (by omega), get_at (j := 4 * t.val + p.val + 1) k2_post (by omega)]
      exact ⟨rfl, rfl⟩
    · exact h x (by omega)
  · rintro it it' ⟨a, b⟩ e h
    simp only [link.tree.Sums.add_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem add_loop2_spec (n : Usize) (a : Array k.K 64#usize) (hn : n.val ≤ 64) :
    link.tree.Sums.add_loop2 ⟨0#usize, n⟩ a ⦃ a' => ∀ x < n.val, elK a'.val[x]! = elK a.val[x]! + 1 ⦄ := by
  unfold link.tree.Sums.add_loop2
  refine spec_mono (fill_loop _ (fun j y => elK y = elK a.val[j]! + 1) _ _ a (by simp) hn ?_ ?_) fun r h x hx => h.1 x (by simp) hx
  · intro t it it' x _ ht e _ rest
    have hx := rest t.val (.inr le_rfl)
    simp only [link.tree.Sums.add_loop2.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨w, hw⟩
    step as ⟨w', hw'⟩
    step as ⟨y', back, hy', hb⟩
    step as ⟨z, hz⟩
    refine ⟨z, ?_, by rw [hb]⟩
    rw [← hx, ← get_at hy rfl]
    refine elK_flip y z w' ?_ (by rw [hz, hy', ← hy]; simp)
    rw [← get_at hw rfl, hw']
    simp
  · intro it it' x e
    simp [link.tree.Sums.add_loop2.body, e]

theorem up_to_spec (most n : Usize) : link.tree.up_to most n ⦃ r => r.val = min most.val n.val ⦄ := by
  unfold link.tree.up_to
  split <;> simp only [spec_ok] <;> scalar_tac

theorem newSums_spec (W : Words64) (u : Slice k.K) (bits : Usize) (o : Option Usize) (hu : u.val.length ≤ 48) (hb : bits.val ≤ 6)
    (ho : o.map (·.val) = none ∨ o.map (·.val) = some 0 ∨ o.map (·.val) = some 2) :
    link.tree.Sums.new u bits o ⦃ S => IsSums S (elsK u.val) bits.val (o.map (·.val)) 0 0 ⦄ := by
  unfold link.tree.Sums.new
  step with up_to_spec as ⟨one, h1⟩
  step as ⟨i, hi⟩
  step with up_to_spec as ⟨two, h2⟩
  simp only [Slice.len_val, Slice.length] at h1 h2
  step as ⟨s, hs, ls⟩
  step with eq_spec W as ⟨low, hlow⟩
  step as ⟨s1, hs1, ls1⟩
  step with eq_spec W as ⟨middle, hmiddle⟩
  step as ⟨s2, hs2, ls2⟩
  step with eq_spec W as ⟨high, hhigh⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  refine ⟨hb, ?_, ?_, ?_, rfl, ho, hx, hy⟩
  · rw [hlow, hs, h1]
    congr 1
    simp only [List.slice, elsK, List.map_take, List.drop_zero, Nat.sub_zero]
    rw [List.take_eq_take_iff]
    simp
  · rw [hmiddle, hs1, h1, h2, hi]
    congr 1
    simp only [List.slice, elsK, List.map_take, List.map_drop]
    rcases le_total bits.val u.val.length with c | c
    · rw [min_eq_left c, List.take_eq_take_iff]
      simp only [List.length_drop, List.length_map]
      omega
    · rw [min_eq_right c, List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simpa)]
      simp
  · rw [hhigh, hs2, h2, hi]
    congr 1
    simp only [elsK, List.map_drop]
    rcases le_total (bits.val + 8) u.val.length with c | c
    · rw [min_eq_left c]
    · rw [min_eq_right c, List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simpa)]

theorem run_zeros : core.num.Usize.trailing_zeros link.tree.RUN ⦃ r => r.val = 6 ⦄ := by
  have e : link.tree.RUN.val = 64 := by simp [link.tree.RUN]
  simp only [core.num.Usize.trailing_zeros, spec_ok, e]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide +kernel

open Classical in
theorem later_spec (W : Words64) (u : Slice k.K) (h1 : 1 ≤ u.val.length) (hu : u.val.length ≤ 48) :
    link.tree.Sums.later u ⦃ S => IsSums S (elsK u.val).tail 6 (some (if elK u.val[0]! = 0 then 2 else 0)) 0 0 ⦄ := by
  unfold link.tree.Sums.later
  step as ⟨s, hs, ls⟩
  step with run_zeros as ⟨i, hi⟩
  step as ⟨six, h6⟩
  have h6 : six.val = 6 := by rw [h6]; scalar_tac
  step as ⟨x, hx⟩
  step as ⟨b, hb⟩
  rw [elK_zero, get_at hx rfl] at hb
  have e : elsK s.val = (elsK u.val).tail := by rw [hs]; simp [elsK]
  have ls : s.val.length ≤ 48 := by rw [hs]; simp; omega
  split
  · rename_i c
    simp only [bind_tc_ok]
    refine spec_mono (newSums_spec W s six _ ls (by omega) (by simp)) fun S hS => ?_
    rw [if_pos (hb.1 c), ← e, ← h6]
    simpa using hS
  · rename_i c
    simp only [bind_tc_ok]
    refine spec_mono (newSums_spec W s six _ ls (by omega) (by simp)) fun S hS => ?_
    rw [if_neg (mt hb.2 c), ← e, ← h6]
    simpa using hS

/-- Groups of ones add nothing. -/
theorem sums_of_ones {f : ℕ → K} {len groups : ℕ} (u : List K) (o : Option ℕ) (h : ∀ n, len ≤ n → f n = 1) (hl : len ≤ 4 * groups)
    (hg : groups ≤ 2 ^ u.length) : ∑ x ∈ range groups, eqAt u x * squareOf f x = extendIndex u (squareOf f) ∧
      ∑ x ∈ range groups, eqAt u x * sideOf o f x = extendIndex u (sideOf o f) := by
  rw [extendIndex_eq, extendIndex_eq]
  constructor <;> refine sum_subset (range_subset_range.2 hg) fun x _ hx => ?_
  · rw [squareOf_ones h (by have := mt mem_range.2 hx; omega), mul_zero]
  · rw [sideOf_ones o h (by have := mt mem_range.2 hx; omega), mul_zero]

theorem first_part_spec {S u bits o A B} (h : IsSums S u bits o A B) (both : k.K) :
    link.tree.Sums.first_part S both ⦃ r => elK r.val[0]! = elK both + A ∧ elK r.val[1]! = A ⦄ := by
  unfold link.tree.Sums.first_part
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  rw [h.square] at hx hz
  rw [hx] at hy
  exact ⟨hy, hz⟩

open Classical in
theorem later_part_spec {S u bits o A B} (h : IsSums S u bits o A B) (c a : k.K) :
    link.tree.Sums.later_part S c a ⦃ r => elK r.val[0]! =
      (if elK a = 0 then elK c + B + 1 else (elK c + B + 1) * Ring.inverse (elK a)) + A ∧ elK r.val[1]! = A ⦄ := by
  unfold link.tree.Sums.later_part
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨gap, hg⟩
  step as ⟨b, hb⟩
  rw [hy, hx, h.last, elK_one] at hg
  rw [elK_zero] at hb
  split
  · rename_i e
    simp only [bind_tc_ok]
    refine spec_mono (first_part_spec h gap) fun r hr => ?_
    rwa [if_pos (hb.1 e), ← hg]
  · rename_i e
    simp only [bind_assoc]
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine spec_mono (first_part_spec h w) fun r hr => ?_
    rwa [if_neg (mt hb.2 e), ← hg, ← hz, ← hw]

theorem addSums_spec {S u bits o A B} (h : IsSums S u bits o A B) (run : Usize) (v : Slice k.K) (f : ℕ → K) (count : ℕ)
    (hv : v.val.length = 4 * count) (h0 : 0 < count) (hc : count ≤ 2 ^ bits) (hr : 2 ^ bits * run.val + count ≤ 2 ^ u.length)
    (hf : ∀ j < 4 * count, elK v.val[j]! = f (4 * (2 ^ bits * run.val) + j)) :
    link.tree.Sums.add S run v ⦃ S' => IsSums S' u bits o
      (A + ∑ x ∈ range count, eqAt u (2 ^ bits * run.val + x) * squareOf f (2 ^ bits * run.val + x))
      (B + ∑ x ∈ range count, eqAt u (2 ^ bits * run.val + x) * sideOf o f (2 ^ bits * run.val + x)) ⦄ := by
  obtain ⟨b1, b2, b3⟩ := three_bounds h0 hc hr
  obtain ⟨l1, g1⟩ := eqs_get h.low
  obtain ⟨l2, g2⟩ := eqs_get h.middle
  obtain ⟨l3, g3⟩ := eqs_get h.high
  simp only [List.length_take, List.length_drop] at l1 l2 l3 g1 g2 g3
  have c64 : count ≤ 64 := hc.trans (Nat.pow_le_pow_right (by norm_num) h.bits_le)
  have sums : ∀ g : ℕ → K, (∑ x ∈ range count, g x * eqAt (u.take bits) x) *
      (eqAt ((u.drop bits).take 8) (run.val % 256) * eqAt (u.drop (bits + 8)) (run.val / 256)) =
      ∑ x ∈ range count, eqAt u (2 ^ bits * run.val + x) * g x := fun g => by
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [eqAt_three u bits x run.val (by have := mem_range.1 hx; omega)]
    ring
  unfold link.tree.Sums.add
  step as ⟨n, hn⟩
  have hn : n.val = count := by simp only [Slice.len_val, Slice.length] at hn; omega
  step as ⟨i1, hi1⟩
  step as ⟨m1, hm1⟩
  step as ⟨i2, hi2⟩
  step as ⟨m2, hm2⟩
  step as ⟨w, hw⟩
  rw [get_at hm1 hi1, get_at hm2 hi2, g2 _ b2, g3 _ b3] at hw
  step with add_loop0_spec as ⟨a, b, hab⟩
  have la : count ≤ a.val.length := by have := a.property; scalar_tac
  have lb : count ≤ b.val.length := by have := b.property; scalar_tac
  step as ⟨s, back, hs, ls, hback⟩
  step as ⟨s1, hs1, ls1⟩
  step as ⟨s2, hs2⟩
  rw [hn] at hs hs1 hab
  rw [to_slice_val] at hs1
  rw [elsK_slice hs la fun x hx => (hab x hx).1, elsK_slice hs1 lb fun x hx => (hab x hx).2, zip_range] at hs2
  step as ⟨s3, hs3, ls3⟩
  step as ⟨s4, hs4, ls4⟩
  step as ⟨d, hd⟩
  rw [hn] at hs3 hs4
  rw [to_slice_val, hback] at hs3
  have low := elsK_slice hs4 (by omega) fun x hx => g1 x (by omega)
  rw [low, elsK_slice hs3 (by simp; omega) (get_back la hs2), Groups.dot_range] at hd
  step as ⟨sq, hsq⟩
  rw [h.square, hd, hw, sums] at hsq
  have hsq : sumK sq = A + ∑ x ∈ range count, eqAt u (2 ^ bits * run.val + x) * squareOf f (2 ^ bits * run.val + x) := by
    refine hsq.trans (congrArg (A + ·) (sum_congr rfl fun x hx => ?_))
    have := mem_range.1 hx
    rw [hf _ (by omega), hf _ (by omega), hf _ (by omega), hf _ (by omega), squareOf]
    simp only [mul_add, add_assoc]
  have side := h.side
  split
  · rename_i e
    rw [e] at side
    subst side
    simp only [spec_ok]
    exact ⟨h.bits_le, h.low, h.middle, h.high, h.side, .inl rfl, hsq, by simpa [sideOf] using h.last⟩
  · rename_i p e
    rw [e] at side
    subst side
    have hp : p.val ≤ 2 := by rcases h.small with c | c | c <;> simp at c <;> omega
    step with add_loop1_spec as ⟨a2, b2, hab2⟩
    have la2 : count ≤ a2.val.length := by have := a2.property; scalar_tac
    have lb2 : count ≤ b2.val.length := by have := b2.property; scalar_tac
    step as ⟨s5, back1, hs5, ls5, hback1⟩
    step as ⟨s6, hs6, ls6⟩
    step as ⟨s7, hs7⟩
    rw [hn] at hs5 hs6 hab2
    rw [to_slice_val] at hs6
    rw [elsK_slice hs5 la2 fun x hx => (hab2 x hx).1, elsK_slice hs6 lb2 fun x hx => (hab2 x hx).2, zip_range] at hs7
    step with add_loop2_spec as ⟨a4, ha4⟩
    step as ⟨s8, hs8, ls8⟩
    step as ⟨s9, hs9, ls9⟩
    step as ⟨d2, hd2⟩
    rw [hn] at hs8 hs9 ha4
    rw [to_slice_val] at hs8
    rw [elsK_slice hs9 (by omega) fun x hx => g1 x (by omega), elsK_slice hs8 (by simp; omega)
      (f := fun x => elK v.val[4 * x + p.val]! * elK v.val[4 * x + p.val + 1]! + 1)
      (fun x hx => by rw [ha4 x hx, hback1, get_back la2 hs7 x hx]), Groups.dot_range] at hd2
    step as ⟨last, hl⟩
    rw [h.last, hd2, hw, sums] at hl
    refine ⟨h.bits_le, h.low, h.middle, h.high, h.side, h.small, hsq, ?_⟩
    refine hl.trans (congrArg (B + ·) (sum_congr rfl fun x hx => ?_))
    have := mem_range.1 hx
    rw [hf _ (by omega), hf _ (by omega)]
    simp only [Option.map_some, sideOf, mul_add, add_assoc]

theorem add_to_spec {L f S u o A B} (hL : IsLayer L f) (h : IsSums S u 6 o A B) (hl : L.len.val ≤ 4 * 2 ^ u.length) :
    link.tree.Layer.add_to L S ⦃ S' => IsSums S' u 6 o (A + extendIndex u (squareOf f)) (B + extendIndex u (sideOf o f)) ⦄ := by
  have hm : L.v.val.length ≤ Usize.max := L.v.property
  have room := hL.room
  have run64 : link.tree.RUN.val = 64 := by simp [link.tree.RUN]
  unfold link.tree.Layer.add_to link.tree.Layer.add_to_loop
  step as ⟨groups, hg⟩
  step as ⟨runs, hr⟩
  rw [run64] at hr
  obtain ⟨e1, e2⟩ := sums_of_ones (groups := groups.val) u o hL.ones (by omega) (by omega)
  refine index_loop _ (fun t S' => IsSums S' u 6 o (A + ∑ x ∈ range (min (64 * t) groups.val), eqAt u x * squareOf f x)
    (B + ∑ x ∈ range (min (64 * t) groups.val), eqAt u x * sideOf o f x)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro t it it' S' ht e hS
    simp only [link.tree.Layer.add_to_loop.body, e, bind_tc_ok]
    step as ⟨first, h1⟩
    step as ⟨i, h2⟩
    step as ⟨left, h3⟩
    step with up_to_spec as ⟨count, h4⟩
    step as ⟨lo, h5⟩
    step as ⟨j, h6⟩
    step as ⟨hi, h7⟩
    rw [run64] at h1 h2 h4
    step as ⟨s, hs, ls⟩
    have ls : s.val.length = 4 * count.val := by simp only [Slice.length] at ls; omega
    have := addSums_spec hS t s f count.val ls (by omega) (by omega) (by omega) fun j hj => by
      rw [← hL.holds _ (by omega), hs, show 4 * (2 ^ 6 * t.val) = lo.val by omega]
      congr 1
      simp only [List.slice, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    step with this as ⟨S2, hS2⟩
    refine ⟨_, rfl, ?_⟩
    rw [show min (64 * (t.val + 1)) groups.val = 64 * t.val + count.val by omega, sum_range_add, sum_range_add, ← add_assoc, ← add_assoc]
    rwa [show min (64 * t.val) groups.val = 64 * t.val by omega] at hS2
  · intro it it' S' e hS
    simp only [link.tree.Layer.add_to_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [show min (64 * runs.val) groups.val = groups.val by omega, e1, e2] at hS

/-- The first round on the leaves. -/
theorem pour_sums {L A B : Type} {inst : link.tree.Leaves L A B} {l a b n T S u} (h : Pours inst l a b n T)
    (hS : IsSums S u 4 none 0 0) (hn : 64 * n ≤ 4 * 2 ^ u.length) :
    inst.pour link.tree.Sums.Insts.Seed_engineLinkTreeSink l a b S ⦃ S' =>
      IsSums S' u 4 none (extendIndex u (squareOf (fill n T))) 0 ⦄ := by
  refine spec_mono (h.2 _ _ (fun done S' => IsSums S' u 4 none
    (∑ w ∈ done, ∑ x ∈ range 16, eqAt u (16 * w + x) * squareOf (fill n T) (16 * w + x)) 0) S (by simpa using hS) ?_) fun S' e => ?_
  · intro done S' w row hw fresh hrow hS'
    show link.tree.Sums.Insts.Seed_engineLinkTreeSink.word S' w row ⦃ _ ⦄
    unfold link.tree.Sums.Insts.Seed_engineLinkTreeSink.word
    step as ⟨s, hs⟩
    refine spec_mono (addSums_spec hS' w s (fill n T) 16 (by rw [hs]; simp) (by omega) (by omega) (by omega) fun j hj => ?_) fun S2 e => ?_
    · rw [hs, to_slice_val, hrow j hj, fill, if_pos (by omega)]
      congr 1
      omega
    · rw [sum_insert fresh, add_comm]
      simpa [sideOf] using e
  · rw [sum_words n fun x => eqAt u x * squareOf (fill n T) x,
      (sums_of_ones (f := fill n T) (len := 64 * n) (groups := 16 * n) u none (fun i hi => if_neg (by omega)) (by omega) (by omega)).1] at e
    exact e

end Refine.SeedEngine.Proof
