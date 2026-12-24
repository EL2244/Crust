import Refine.MoulinMajorityFull.Proof.CheckExtendRows
import Refine.MoulinMajorityFull.Proof.CheckSpread
import Refine.MoulinMajorityFull.Proof.CheckWeights
open Moulin MoulinMajority
open moulin_majority_full.ring.integer
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable [X : MoulinMajority.Rust.Ext]

def ExtIs (e : check.Extension) (K : ℕ) : Prop :=
  Tab (Near 1) e.down.val K (fun i => (root K)⁻¹ ^ turn K i) ∧
  Tab (Near 1) e.twist.val K (fun i => root K ^ turn K (K + i) * (K : Fp)⁻¹) ∧
  Tab (Near 1) e.up.val K fun i => root K ^ (i % 2 ^ i.log2 * (K / 2 ^ i.log2))
omit X in
theorem turned_spec (k1 : Usize) (h0 : 0 < k1.val) (h : k1.val ≤ 2 ^ 16) :
    check.turned k1 ⦃ r => Tab (fun (x : Usize) (v : ℕ) => x.val = v) r.val (2 * k1.val) (turn k1.val) ⦄ := by
  unfold check.turned check.turned_loop
  step as ⟨i, hi⟩
  step as ⟨v, hv, lv⟩
  step as ⟨n, hn⟩
  refine span_loop _ (fun c (r : alloc.vec.Vec Usize) => Mid (fun (x : Usize) (v : ℕ) => x.val = v) (fun _ _ => True) c r.val
    (2 * k1.val) (turn k1.val) (turn k1.val)) _ _ _ _ (by simp; omega) ?_ ?_ ?_
  · refine ⟨by simp [hv, hi], fun j hj => ?_⟩
    by_cases c : j < 2
    · simp [hv, c, turn]
    · simp [c]
  · intro c it it' s h2 hc e hs
    have l := hs.1
    have h2 : 2 ≤ c.val := by simpa using h2
    simp only [check.turned_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb' : b.val = turn k1.val (c.val / 2) := by
      have := hs.2 a.val (by omega)
      simp only [id, show a.val < c.val by omega, if_true] at this
      rw [hb, this, ha]
    have := turn_lt h0 (c.val / 2)
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    have : f.val * g.val ≤ k1.val := by rw [hf, hg]; rcases Nat.mod_two_eq_zero_or_one c.val with e | e <;> rw [e] <;> omega
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    have : q.val = turn k1.val c.val := by rw [turn, if_neg (by omega), hq, hd, hp, hb', hf, hg]
    simpa [eb] using hs.next (x := q) this
  · intro it it' s e hs
    simp only [check.turned_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, Mid.stop (hn ▸ hs)⟩
omit X in
theorem tab_usize {α β : Type} {R : α → β → Prop} {n : ℕ} {f : ℕ → β} (s : alloc.vec.Vec α) (i : Usize) (h : Tab R s.val n f)
    (hi : i.val < n) : s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
omit X in
theorem held_centred {i : I64} {u : Fp} (hi : 2 * |i.val| ≤ P) (e : (i.val : Fp) = u) : Held.of i ⦃ r => Near 1 r u ⦄ :=
  e ▸ held_of i (by unfold P at hi; push_cast at hi ⊢; omega) (by omega)
omit X in
theorem log2_succ (i : ℕ) : 2 ^ (i + 1).log2 = if i + 1 = 2 * 2 ^ i.log2 then i + 1 else 2 ^ i.log2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  have a := Nat.log2_self_le hi.ne'
  have b := Nat.lt_log2_self (n := i)
  rw [pow_succ] at b
  split_ifs with c
  · rw [c, ← pow_succ', Nat.log2_two_pow]
  · congr 1
    rw [Nat.log2_eq_iff (by omega), pow_succ]; omega
omit X in
theorem extension_new_spec (k1 : Usize) {h : ℕ} (hh : h ≤ 16) (hk : k1.val = 2 ^ h) :
    check.Extension.new k1 ⦃ e => ExtIs e k1.val ⦄ := by
  have h0 : 0 < k1.val := hk ▸ Nat.two_pow_pos h
  have h1 : k1.val ≤ 2 ^ 16 := hk ▸ Nat.pow_le_pow_right two_pos hh
  have hw : root k1.val ^ (2 * k1.val) = 1 := by rw [root, hk]; exact (second_root hh).pow_eq_one
  unfold check.Extension.new check.Extension.new_loop
  step with roots_spec k1 h0 h1 as ⟨roots, hr⟩
  step with turned_spec k1 h0 h1 as ⟨tn, ht⟩
  step as ⟨i, hi⟩
  step as ⟨f, hf⟩
  step as ⟨once, ho⟩
  have ho : IsP once (k1.val : Fp)⁻¹ := by
    have : i.val = k1.val := by
      rw [hi, UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp [IScalarTy.numBits]; omega)
    simpa [this] using ho
  refine spec_bind (span_loop _ (fun c (s : alloc.vec.Vec ring.integer.Held × alloc.vec.Vec ring.integer.Held × alloc.vec.Vec ring.integer.Held × Usize) =>
    Tab (Near 1) s.1.val c (fun i => (root k1.val)⁻¹ ^ turn k1.val i) ∧
    Tab (Near 1) s.2.1.val c (fun i => root k1.val ^ turn k1.val (k1.val + i) * (k1.val : Fp)⁻¹) ∧
    Tab (Near 1) s.2.2.1.val c (fun i => root k1.val ^ (i % 2 ^ i.log2 * (k1.val / 2 ^ i.log2))) ∧
    s.2.2.2.val = 2 ^ (c - 1).log2) (fun r => ExtIs ⟨r.1, r.2.1, r.2.2⟩ k1.val) _ _ _ (by simp)
    ⟨Tab.nil _, Tab.nil _, Tab.nil _, rfl⟩ ?_ ?_) ?_
  · rintro c it it' ⟨d, t, u, m⟩ _ hc e ⟨hd, hs, hu, hm⟩
    dsimp only at hd hs hu hm
    have ld := hd.1; have ls := hs.1; have lu := hu.1
    have hm0 : m.val ≤ 2 ^ 16 := by
      rw [hm]; rcases Nat.eq_zero_or_pos (c.val - 1) with z | z
      · rw [z]; decide
      · have := Nat.log2_self_le z.ne'; omega
    simp only [check.Extension.new_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    obtain ⟨m1, em, hm1⟩ : ∃ m1 : Usize, (if c = j then ok c else ok m : Result Usize) = ok m1 ∧ m1.val = 2 ^ c.val.log2 := by
      rcases Nat.eq_zero_or_pos c.val with z | z
      · refine ⟨m, if_neg (fun q => ?_), by rw [hm, z]⟩
        have := congrArg UScalar.val q; have := Nat.two_pow_pos (c.val - 1).log2; omega
      have l := log2_succ (c.val - 1)
      rw [Nat.sub_add_cancel z, ← hm, ← hj] at l
      by_cases q : c = j
      · exact ⟨c, if_pos q, by rw [l, if_pos (congrArg UScalar.val q)]⟩
      · exact ⟨m, if_neg q, by rw [l, if_neg fun x => q (UScalar.eq_of_val_eq x)]⟩
    rw [em, bind_tc_ok]
    have pm := Nat.two_pow_pos c.val.log2
    have t1 := turn_lt h0 c.val
    have t2 := turn_lt h0 (k1.val + c.val)
    step as ⟨i2, hi2⟩
    step with tab_usize tn c ht (by omega) as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step with tab_usize roots i6 hr (by rw [hi6, hi5]; exact Nat.mod_lt _ (by omega)) as ⟨f1, hf1⟩
    step as ⟨i7, a7, b7⟩
    step with held_centred a7 b7 as ⟨g1, hg1⟩
    step as ⟨d1, ed⟩
    step as ⟨i8, hi8⟩
    step with tab_usize tn i8 ht (by omega) as ⟨i9, hi9⟩
    step with tab_usize roots i9 hr (by rw [hi9, hi8]; omega) as ⟨f2, hf2⟩
    step with fp_mul hf2 ho as ⟨f3, hf3⟩
    step as ⟨i10, a10, b10⟩
    step with held_centred a10 b10 as ⟨g2, hg2⟩
    step as ⟨t3, et⟩
    step as ⟨i11, hi11⟩
    step as ⟨i12, hi12⟩
    have : i11.val * i12.val ≤ k1.val := by
      rw [hi11, hi12]
      exact (Nat.mul_le_mul_right _ (Nat.mod_lt _ (by omega)).le).trans (Nat.mul_div_le _ _)
    step as ⟨i13, hi13⟩
    step with tab_usize roots i13 hr (by omega) as ⟨f4, hf4⟩
    step as ⟨i14, a14, b14⟩
    step with held_centred a14 b14 as ⟨g3, hg3⟩
    step as ⟨u1, eu⟩
    refine ⟨_, rfl, ed ▸ hd.push ?_, et ▸ hs.push ?_, eu ▸ hu.push ?_, by simpa using hm1⟩
    · rwa [hi6, hi5, hi4, hi2, hi3, root_down hw t1] at hg1
    · rwa [hi9, hi8] at hg2
    · rwa [hi13, hi11, hi12, hm1] at hg3
  · rintro it it' ⟨d, t, u, m⟩ e ⟨hd, hs, hu, -⟩
    simp only [check.Extension.new_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hd, hs, hu⟩
  · rintro ⟨d, t, u⟩ hx
    exact (spec_ok _).2 hx
theorem extend_node (laws : ring.HeldLaws X) {L : Usize} {e : check.Extension} {K : ℕ} (hK : K ≤ 2 ^ 16) (he : ExtIs e K)
    (hw : root K ^ K = -1) (d : ℕ) : ∀ (k m t : ℕ) (node : Usize) (rows : Slice (check.Row L)) (a : ℕ → ℕ → Fp),
    k + d ≤ 32 → m * 2 ^ d = K → m ≤ node.val → node.val < 2 * m → turn K node.val = t * 2 ^ d →
    Tab (RowIs k) rows.val (2 ^ d) a → check.Extension.extend e rows node ⦃ r =>
      Tab (RowIs (d + 1)) r.val (2 ^ d) fun p c => spread (root K) K m t d (fun q => a q c) p ⦄ := by
  obtain ⟨hd, ht, hu⟩ := he
  have lt := ht.1; have lu := hu.1
  induction d with
  | zero =>
    intro k m t node rows a hk hm h1 h2 e3 hr
    have l := hr.1
    simp only [pow_zero, mul_one] at hm e3 l hr ⊢
    rw [check.Extension.extend]
    rw [if_pos (UScalar.eq_of_val_eq (by simpa using l))]
    step with tab_slice_mut rows 0#usize hr (by simp) as ⟨x, back, hx, eb⟩
    step as ⟨i, hi⟩
    have hi : i.val = node.val - K := by rw [hi]; simp [lt]
    step with tab_usize e.twist i ht (by omega) as ⟨g, hg⟩
    step with twist_spec laws hx hg (by omega) as ⟨y, hy⟩
    rw [eb]
    refine ⟨by simp [l], fun j hj => ?_⟩
    obtain rfl : j = 0 := by simp [l] at hj; omega
    simp only [spread_zero]
    rw [hi, show K + (node.val - K) = node.val by omega, e3] at hy
    simpa using hy
  | succ d ih =>
    intro k m t node rows a hk hm h1 h2 e3 hr
    have l := hr.1
    have p2 := Nat.two_pow_pos d
    have m0 : 0 < m := by omega
    have s2 : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    have hm2 : 2 * m * 2 ^ d = K := by rw [← hm, s2]; ring
    have mK : 2 * m ≤ K := hm2 ▸ Nat.le_mul_of_pos_right _ p2
    have dK : 2 * 2 ^ d ≤ K := by rw [← hm, s2]; exact Nat.le_mul_of_pos_left _ m0
    have big : 2 ^ 18 ≤ Usize.max := by scalar_tac
    rw [check.Extension.extend]
    rw [if_neg fun q => by have := congrArg UScalar.val q; simp at this; omega]
    step as ⟨half, hh⟩
    have hh : half.val = 2 ^ d := by rw [hh]; simp; omega
    step as ⟨low, high, back, l1, l2, e1, e2, eb⟩
    have hl : Tab (RowIs k) low.val half.val a := e1 ▸ hr.take (by omega)
    have hh' : Tab (RowIs k) high.val half.val fun i => a (2 ^ d + i) := by
      have := hr.drop half.val
      rw [← e2, show 2 ^ (d + 1) - half.val = half.val by omega] at this
      exact this.congr fun i _ => by rw [hh]
    step with tab_usize e.down node hd (by omega) as ⟨g, hg⟩
    step with loop0_spec laws half hl hh' hg (by omega) as ⟨low1, high1, a1, b1⟩
    rw [hh, e3] at a1 b1
    step as ⟨n2, hn2⟩
    have c2 := ih (k + 1) (2 * m) t n2 low1 _ (by omega) hm2 (by omega) (by omega)
      (by rw [hn2, turn_even (by omega), e3, s2, mul_left_comm]; omega) a1
    step with c2 as ⟨low2, a2⟩
    step with Usize.mul_spec (x := 2#usize) (y := node) (by simp; omega) as ⟨n3, hn3⟩
    step with Usize.add_spec (x := n3) (y := 1#usize) (by simp; omega) as ⟨n4, hn4⟩
    have c4 := ih (k + 1) (2 * m) (t + m) n4 high1 _ (by omega) hm2 (by omega) (by omega)
      (by rw [hn4, hn3, turn_odd (by omega), e3, s2, mul_left_comm, ← hm2, mul_assoc, add_mul]; omega) b1
    step with c4 as ⟨high2, b2⟩
    step with Usize.mul_spec (x := 2#usize) (y := half) (by simp; omega) as ⟨n5, hn5⟩
    step as ⟨roots, er, lr⟩
    have hroots : Tab (Near 1) roots.val half.val fun j => root K ^ (j * (2 * m)) := by
      have := hu.slice (a := half.val) (b := n5.val) (by omega)
      rw [← er, show n5.val - half.val = half.val by omega] at this
      refine this.congr fun j hj => ?_
      have lg : (half.val + j).log2 = d := by rw [Nat.log2_eq_iff (by omega)]; omega
      rw [lg, hh, Nat.add_mod_left, Nat.mod_eq_of_lt (hh ▸ hj), ← hm2, Nat.mul_div_cancel _ p2]
    step with loop1_spec laws half ⟨a2.1.trans hh.symm, a2.2⟩ ⟨b2.1.trans hh.symm, b2.2⟩ hroots (by omega) as ⟨low3, high3, a3, b3⟩
    rw [(eb low3 high3 a3.1 (by have := b3.1; simp; omega)).1, show 2 ^ (d + 1) = half.val + half.val by omega]
    refine Tab.append (a3.congr fun p _ => funext fun c => ?_) (b3.congr fun p _ => funext fun c => ?_)
    · rw [spread_succ hw hm]
    · rw [hh, spread_high hw hm]
theorem extend_spec_top (laws : ring.HeldLaws X) {L : Usize} {e : check.Extension} {rows : Slice (check.Row L)} {h : ℕ}
    (hh : h ≤ 16) (he : ExtIs e (2 ^ h)) {a : ℕ → ℕ → Fp} (hr : Tab (RowIs 2) rows.val (2 ^ h) a) {x : ℕ → Fp}
    (hx : ∀ i < 2 ^ h, x i = root (2 ^ h) ^ (2 * i)) :
    check.Extension.extend e rows 1#usize ⦃ r => Tab (RowIs 17) r.val (2 ^ h) fun p c =>
      ∑ l ∈ range (2 ^ h), weightAt (range (2 ^ h)) x l (root (2 ^ h) ^ (2 * p + 1)) * a l c ⦄ := by
  have hw : IsPrimitiveRoot (root (2 ^ h)) (2 * 2 ^ h) := second_root hh
  have h1 : 2 ^ h ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos hh
  have hn : root (2 ^ h) ^ 2 ^ h = -1 := (hw.pow (by positivity) (mul_comm _ _)).eq_neg_one_of_two_right
  refine spec_mono (extend_node laws h1 he hn h 2 1 0 1#usize rows a (by omega) (one_mul _) (by simp) (by simp)
    (by simp [turn]) hr) fun r t => ?_
  refine (t.mono fun _ _ z => Tab.mono z fun _ _ y => y.mono (by omega)).congr fun p _ => funext fun c => ?_
  exact spread_top (cast_ne (Nat.two_pow_pos h) (by unfold P; omega)) hw _ p x hx
end Refine.MoulinMajorityFull.Check
