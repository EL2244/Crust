import Refine.RimeEarned.Proof.Pieces.Check.Lanes
/-! # The squares at the refined places, in eight lanes -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext]
omit [rime_earned.Ext] in
theorem lane_zero {ty : IScalarTy} (z : IScalar ty) (hz : z.val = 0) {k : ℕ} (hk : k < 8) : lane (Array.repeat 8#usize z) k = 0 := by
  rw [lane, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simpa using hk)]; exact hz
omit [rime_earned.Ext] in
theorem list_sum {α : Type} [Inhabited α] (l : List α) (f : α → ℤ) : (l.map f).sum = ∑ i ∈ range l.length, f l[i]! := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, sum_range_succ, get_append, if_neg (lt_irrefl _)]
    simp only [List.map_singleton, List.sum_singleton, Nat.sub_self, List.getElem!_cons_zero]
    exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [get_append, if_pos (mem_range.1 hi)])
theorem add_lanes_spec (s x : Array I32 8#usize) : check.add_lanes s x ⦃ r => ∀ k < 8, lane r k ≡ lane s k + lane x k [ZMOD 2 ^ 32] ⦄ := by
  unfold check.add_lanes check.add_lanes_loop
  refine lane_loop _ s _ _ ?_ ?_
  · intro i it it' y hi e hy
    unfold check.add_lanes_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (aget y i hi) fun v hv => spec_bind (aget x i hi) fun c hc => ?_
    step as ⟨z, hz⟩
    refine ⟨core.num.I32.wrapping_add v c, (wadd32 _ _).trans ?_, by rw [hz]⟩
    rw [hv, hy, hc]; rfl
  · intro it it' y e; simp [check.add_lanes_loop.body, e]
theorem window_spec (t : Slice check.Entry) (ht : t.val.length = 512) (p : Array Usize 4#usize) (q : Usize) (hq : q.val < 4)
    (hp : (p.val[q.val]!).val < 256) {β : Type} {k : Slice check.Entry → Result β} {P : β → Prop}
    (hk : ∀ w : Slice check.Entry, w.val.length = 256 → (∀ j < 256, w.val[j]! = t.val[(p.val[q.val]!).val + 1 + j]!) → k w ⦃ P ⦄) : (do
      let i ← Array.index_usize p q
      let i1 ← i + 1#usize
      let i2 ← Array.index_usize p q
      let i3 ← i2 + 257#usize
      let w ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice check.Entry) t { start := i1, «end» := i3 }
      k w) ⦃ P ⦄ := by
  refine spec_bind (aget p q hq) fun i hi => ?_
  rw [← hi] at hp hk
  step as ⟨i1, h1⟩
  refine spec_bind (aget p q hq) fun i2 h2 => ?_
  rw [← hi] at h2; subst h2
  step as ⟨i3, h3⟩
  step as ⟨w, e1, e2⟩
  exact hk w (e2.trans (by omega)) fun j hj => by rw [e1, get_slice _ _ _ (by omega), h1]
theorem gather_spec (t : Slice check.Entry) (ht : t.val.length = 512) (p : Array Usize 4#usize) (hp : ∀ q < 4, (p.val[q]!).val < 256)
    (back : Slice U8) : check.gather t p back ⦃ r => ∀ q < 4, ∀ k < 8,
      cell r.val q k ≡ (back.val.map fun b => cell t.val ((p.val[q]!).val + 1 + b.val) k).sum [ZMOD 2 ^ 32] ⦄ := by
  unfold check.gather check.gather_loop
  refine window_spec t ht p 0#usize (by simp) (hp 0 (by norm_num)) fun w0 l0 e0 => ?_
  refine window_spec t ht p 1#usize (by simp) (hp 1 (by norm_num)) fun w1 l1 e1 => ?_
  refine window_spec t ht p 2#usize (by simp) (hp 2 (by norm_num)) fun w2 l2 e2 => ?_
  refine window_spec t ht p 3#usize (by simp) (hp 3 (by norm_num)) fun w3 l3 e3 => ?_
  refine spec_bind (mod_loop (fun x n => cell [x.1, x.2.1, x.2.2.1, x.2.2.2] (n / 8) (n % 8)) _
    (fun a n => cell t.val ((p.val[n / 8]!).val + 1 + (back.val[a]!).val) (n % 8)) (2 ^ 32) 32 0#usize (Slice.len back) _ (by simp) ?_ ?_)
    fun ⟨s0, s1, s2, s3⟩ hr => (spec_ok _).2 fun q hq k hk => ?_
  · rintro i it it' ⟨s0, s1, s2, s3⟩ _ hi e
    unfold check.gather_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (sget back i (by simpa using hi)) fun u hu => ?_
    have lu : u.val < 256 := u.hBounds
    have ej : (core.convert.num.FromUsizeU8.from u).val = u.val := by simp
    generalize core.convert.num.FromUsizeU8.from u = j at ej
    refine spec_bind (sget w0 j (by omega)) fun a0 h0 => spec_bind (add_lanes_spec s0 a0) fun r0 g0 => ?_
    refine spec_bind (sget w1 j (by omega)) fun a1 h1 => spec_bind (add_lanes_spec s1 a1) fun r1 g1 => ?_
    refine spec_bind (sget w2 j (by omega)) fun a2 h2 => spec_bind (add_lanes_spec s2 a2) fun r2 g2 => ?_
    refine spec_bind (sget w3 j (by omega)) fun a3 h3 => spec_bind (add_lanes_spec s3 a3) fun r3 g3 => ?_
    rw [ej, e0 _ lu] at h0; rw [ej, e1 _ lu] at h1; rw [ej, e2 _ lu] at h2; rw [ej, e3 _ lu] at h3
    refine (spec_ok _).2 ⟨_, rfl, fun n hn => ?_⟩
    have hk : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have : n / 8 = 0 ∨ n / 8 = 1 ∨ n / 8 = 2 ∨ n / 8 = 3 := by omega
    rw [← hu]
    rcases this with c | c | c | c <;> rw [c]
    · subst h0; exact g0 _ hk
    · subst h1; exact g1 _ hk
    · subst h2; exact g2 _ hk
    · subst h3; exact g3 _ hk
  · rintro it it' ⟨s0, s1, s2, s3⟩ e; simp [check.gather_loop.body, e]
  · have := hr (8 * q + k) (by omega)
    simp only [show (8 * q + k) / 8 = q by omega, show (8 * q + k) % 8 = k by omega] at this
    refine this.trans ?_
    have z : cell [Array.repeat 8#usize 0#i32, Array.repeat 8#usize 0#i32, Array.repeat 8#usize 0#i32, Array.repeat 8#usize 0#i32] q k = 0 := by
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> exact lane_zero _ rfl hk
    rw [z, zero_add, show (0#usize).val = 0 from rfl, ← range_eq_Ico, Slice.len_val, list_sum]
theorem add_square_spec (s : Array I64 8#usize) (up down : Array I32 8#usize) :
    check.add_square s up down ⦃ r => ∀ k < 8, lane r k ≡ lane s k + (lane up k - lane down k).bmod (2 ^ 32) ^ 2 [ZMOD 2 ^ 64] ⦄ := by
  unfold check.add_square check.add_square_loop
  refine lane_loop _ s _ _ ?_ ?_
  · intro i it it' y hi e hy
    unfold check.add_square_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (aget up i hi) fun a ha => spec_bind (aget down i hi) fun b hb => spec_bind (aget y i hi) fun v hv => ?_
    step as ⟨z, hz⟩
    refine ⟨_, ?_, by rw [hz]⟩
    refine (wadd64 _ _).trans (.add (by rw [hv, hy]; rfl) ((wmul64 _ _).trans ?_))
    rw [core.convert.num.FromI64I32.from_val_eq, core.num.I32.wrapping_sub_val_eq, ha, hb, pow_two]; rfl
  · intro it it' y e; simp [check.add_square_loop.body, e]
theorem min_spec (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ := by
  refine spec_mono (core.cmp.Ord.min.trait_default_Usize.spec x y) fun r h => ?_
  rw [h]; simp
omit [rime_earned.Ext] in
theorem sum_fours (F : ℕ → ℤ) (L G : ℕ) (h : L ≤ 4 * G) :
    ∑ g ∈ range G, ∑ q ∈ range (min (L - 4 * g) 4), F (4 * g + q) = ∑ n ∈ range L, F n := by
  have : ∑ g ∈ range G, ∑ q ∈ range (min (L - 4 * g) 4), F (4 * g + q) = ∑ n ∈ range (min L (4 * G)), F n := by
    clear h
    induction G with
    | zero => simp
    | succ G ih =>
      rw [sum_range_succ, ih, show min L (4 * (G + 1)) = min L (4 * G) + min (L - 4 * G) 4 by omega, sum_range_add]
      exact congrArg (_ + ·) (sum_congr rfl fun q hq => by have := mem_range.1 hq; congr 1; omega)
  rw [this, min_eq_left h]
theorem pick_spec (set : Slice U8) (last n c : Usize) (hl : last.val + 1 = set.val.length) (hn : n.val + c.val ≤ 2 ^ 20) {β : Type}
    {k : U8 → Result β} {P : β → Prop} (hk : ∀ u : U8,
      (core.convert.num.FromUsizeU8.from u).val = (set.val[min last.val (n.val + c.val)]!).val → k u ⦃ P ⦄) : (do
      let i ← n + c
      let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize last i
      let i2 ← Slice.index_usize set i1
      k i2) ⦃ P ⦄ := by
  have := usize_big
  step as ⟨i, hi⟩
  refine spec_bind (min_spec last i) fun j hj => spec_bind (sget set j (by omega)) fun u hu => hk _ ?_
  rw [← hi, ← hj, ← hu]; simp
theorem add_refined_spec (t : Slice check.Entry) (ht : t.val.length = 512) (x : check.Pair) (set : Slice U8)
    (hs : 1 ≤ set.val.length ∧ set.val.length ≤ 40) (sum : Array I64 8#usize) : check.add_refined t x set sum ⦃ r => ∀ k < 8,
      lane r k ≡ lane sum k + ∑ n ∈ range set.val.length, mixed t.val x (set.val[n]!).val k ^ 2 [ZMOD 2 ^ 64] ⦄ := by
  have := usize_big
  unfold check.add_refined check.add_refined_loop0
  have ln : (Slice.len set).val = set.val.length := by simp
  step as ⟨last, hlast⟩
  refine spec_bind (div_ceil_spec _ 4#usize (by simp)) fun G hG => ?_
  have hG : G.val = (set.val.length + 3) / 4 := by rw [hG, ln]; rfl
  refine spec_mono (mod_loop lane _ (fun g k => ∑ q ∈ range (min (set.val.length - 4 * g) 4), mixed t.val x (set.val[4 * g + q]!).val k ^ 2)
    (2 ^ 64) 8 0#usize G sum (by simp) ?_ ?_) fun r hr k hk => ?_
  · intro g it it' y _ hg e
    unfold check.add_refined_loop0.body check.add_refined_loop0_loop0
    simp only [e, bind_tc_ok, lift]
    step as ⟨n, hn⟩
    refine spec_bind (sget set n (by omega)) fun u hu => ?_
    have e0 : (core.convert.num.FromUsizeU8.from u).val = (set.val[min last.val (n.val + 0)]!).val := by
      rw [add_zero, min_eq_right (by omega), ← hu]; simp
    generalize core.convert.num.FromUsizeU8.from u = p0 at e0
    refine pick_spec set last n 1#usize (by omega) (by simp; omega) fun u1 e1 => ?_
    refine pick_spec set last n 2#usize (by omega) (by simp; omega) fun u2 e2 => ?_
    refine pick_spec set last n 3#usize (by omega) (by simp; omega) fun u3 e3 => ?_
    generalize core.convert.num.FromUsizeU8.from u1 = p1 at e1
    generalize core.convert.num.FromUsizeU8.from u2 = p2 at e2
    generalize core.convert.num.FromUsizeU8.from u3 = p3 at e3
    have ep (q : ℕ) (hq : q < 4) : ((Array.make 4#usize [p0, p1, p2, p3]).val[q]!).val = (set.val[min last.val (n.val + q)]!).val := by
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      exacts [e0, e1, e2, e3]
    have lp (q : ℕ) (hq : q < 4) : ((Array.make 4#usize [p0, p1, p2, p3]).val[q]!).val < 256 := by rw [ep q hq]; exact UScalar.hBounds _
    refine spec_bind (gather_spec t ht _ lp _) fun up hup => spec_bind (gather_spec t ht _ lp _) fun down hdown => ?_
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    refine spec_bind (min_spec i13 4#usize) fun c hc => ?_
    have hc : c.val = min (set.val.length - 4 * g.val) 4 := by rw [hc]; simp; omega
    refine spec_bind (mod_loop lane _ (fun q k => mixed t.val x (set.val[4 * g.val + q]!).val k ^ 2) (2 ^ 64) 8 0#usize c y (by simp) ?_ ?_)
      fun z hz => (spec_ok _).2 ⟨_, rfl, fun k hk => by rw [range_eq_Ico, ← hc]; exact hz k hk⟩
    · intro q it it' w _ hq e
      have q4 : q.val < 4 := by omega
      unfold check.add_refined_loop0_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (aget up q q4) fun a ha => spec_bind (aget down q q4) fun b hb => spec_bind (add_square_spec w a b) fun v hv =>
        (spec_ok _).2 ⟨_, rfl, fun k hk => (hv k hk).trans (.add_left _ ?_)⟩
      have m := (hup q.val q4 k hk).sub (hdown q.val q4 k hk)
      rw [ep _ q4, min_eq_right (by omega), hn, deref_val, deref_val] at m
      rw [ha, hb, mixed, ← Int.emod_bmod _ (2 ^ 32), ← Int.emod_bmod (_ - _) (2 ^ 32)]
      exact congrArg (fun v => Int.bmod v (2 ^ 32) ^ 2 % _) m
    · intro it it' w e; simp [check.add_refined_loop0_loop0.body, e]
  · intro it it' y e; simp [check.add_refined_loop0.body, e]
  · rw [← sum_fours _ _ G.val (by omega), range_eq_Ico]; exact hr k hk
theorem add_row_spec (t : Slice check.Entry) (ht : t.val.length = 512) (pairs : Slice check.Pair) (m s : Usize) (hm : 1 ≤ m.val ∧ m.val ≤ 40)
    (hs : s.val < 5) (sums : Slice (Array I64 8#usize)) (hl : sums.val.length = pairs.val.length) :
    check.add_row t pairs m s sums ⦃ r => r.val.length = pairs.val.length ∧ ∀ a < pairs.val.length, ∀ k < 8, cell r.val a k ≡
      cell sums.val a k + ∑ n ∈ range m.val, mixed t.val pairs.val[a]! ((pairs.val[a]!).sets.val[m.val * s.val + n]!).val k ^ 2 [ZMOD 2 ^ 64] ⦄ := by
  have := usize_big
  have b1 : m.val * (s.val + 1) ≤ 40 * 5 := Nat.mul_le_mul hm.2 hs
  have b2 : m.val * (s.val + 1) = m.val * s.val + m.val := by ring
  unfold check.add_row check.add_row_loop
  refine spec_mono (Basics.fill_list (·.val) _ (fun a (u : Array I64 8#usize) => ∀ k < 8, lane u k ≡ cell sums.val a k +
    ∑ n ∈ range m.val, mixed t.val pairs.val[a]! ((pairs.val[a]!).sets.val[m.val * s.val + n]!).val k ^ 2 [ZMOD 2 ^ 64]) _ _ sums (by simp)
    (by simp [hl]) ?_ ?_) fun r ⟨h1, h2, _⟩ => ⟨h1.trans hl, fun a ha => h2 a (by simp) (by simpa using ha)⟩
  · intro a it it' y _ ha e ly _ h2
    have ha : a.val < pairs.val.length := by simpa using ha
    unfold check.add_row_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (sget pairs a ha) fun p hp => spec_bind (sget pairs a ha) fun p' hp' => ?_
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [hi1] at hi2
    step as ⟨w, e1, e2⟩
    step as ⟨a1, back, f1, f2⟩
    have lw : w.val.length = m.val := e2.trans (by omega)
    refine spec_bind (add_refined_spec t ht p w (by omega) a1) fun v hv => (spec_ok _).2 ⟨_, v, fun k hk => (hv k hk).trans ?_, by simp [f2], rfl⟩
    rw [lw, f1, ← getElem!_pos y.val a.val (by omega), h2 _ (.inr le_rfl), ← hp]
    refine congrArg (· % _) (congrArg (_ + ·) (sum_congr rfl fun n hn => ?_))
    rw [e1, get_slice _ _ _ (by have := mem_range.1 hn; omega), hi, hp', ← hp, Array.val_to_slice]
  · intro it it' y e; simp [check.add_row_loop.body, e]
end Refine.RimeEarned.Pieces.Check
