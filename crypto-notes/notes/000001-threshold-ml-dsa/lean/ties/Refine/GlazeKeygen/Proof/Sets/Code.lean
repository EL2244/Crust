import Refine.GlazeKeygen.Proof.Sets.Groups
/-! # The calls on sets -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open ControlFlow

abbrev Sx.Grid := Std.Array (Std.Array Usize 26#usize) 26#usize
/-- The rows below n, and row n below k, hold the triangle. All else is zero. -/
def Sx.Filled (c : Sx.Grid) (n k : ℕ) : Prop := ∀ r < 26, ∀ j < 26, ((c.val[r]!).val[j]!).val = if r < n ∨ r = n ∧ j < k then r.choose j else 0
theorem Sx.Filled.set {c : Sx.Grid} {n k : Usize} (h : Sx.Filled c n.val k.val) (hn : n.val < 26) (hk : k.val < 26) (x : Usize) (e : x.val = n.val.choose k.val) :
    Sx.Filled (c.set n ((c.val[n.val]!).set k x)) n.val (k.val + 1) := fun r hr j hj => by
  rw [Pingo.Four.get_set _ _ _ _ (by simpa using hn)]
  split
  · subst r
    rw [Pingo.Four.get_set _ _ _ _ (by simpa using hk)]
    split
    · subst j; simp [e]
    · rw [h _ hn j hj]; simp only [lt_irrefl, false_or, true_and]; split <;> split <;> first | rfl | omega
  · rw [h r hr j hj]; split <;> split <;> first | rfl | omega
theorem Sx.one_shl (p : Usize) (hp : p.val < 32) : (1#u32 <<< p : Result U32) ⦃ y => y.val = 2 ^ p.val ⦄ := by
  step as ⟨y, e, _⟩
  rw [e, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by rw [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by norm_num) hp)
theorem Sx.size32 : U32.size = 2 ^ 32 := by rw [U32.size, U32.numBits]; rfl
variable [pingo.Keys]
theorem Sx.row_spec (c : Sx.Grid) (n : Usize) (hn : n.val ≤ 25) (h : Sx.Filled c n.val 1) : sets.pascal_loop0_loop0 c n 1#usize ⦃ d => Sx.Filled d (n.val + 1) 0 ⦄ := by
  unfold sets.pascal_loop0_loop0
  refine loop.spec_decr_nat (fun x => n.val + 1 - x.2.val) (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ n.val + 1 ∧ Sx.Filled x.1 n.val x.2.val) _ _ _ ?_
    ⟨by simp, by simp, h⟩
  rintro ⟨c, k⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [sets.pascal_loop0_loop0.body]
  split
  · have hk : k.val ≤ n.val := by scalar_tac
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    rw [Pingo.Four.idx c i (by simp; omega), bind_tc_ok, Pingo.Four.idx _ j (by simp; omega), bind_tc_ok]
    step as ⟨i', ei'⟩
    rw [Pingo.Four.idx c i' (by simp; omega), bind_tc_ok, Pingo.Four.idx _ k (by simp; omega), bind_tc_ok]
    have a := h3 i.val (by omega) j.val (by omega)
    have b := h3 i'.val (by omega) k.val (by omega)
    rw [if_pos (by omega)] at a b
    have s : i.val.choose j.val + i'.val.choose k.val = n.val.choose k.val := by
      rw [show n.val = i.val + 1 by omega, show i'.val = i.val by omega, show k.val = j.val + 1 by omega, Nat.choose_succ_succ]
    have t : n.val.choose k.val ≤ 2 ^ 25 := (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) hn)
    step as ⟨x, ex⟩
    rw [Pingo.Four.idx_mut c n (by simp; omega)]
    simp only [bind_tc_ok, uncurry_apply_pair]
    rw [Pingo.Four.upd _ k x (by simp; omega), bind_tc_ok]
    step as ⟨k', ek⟩
    exact ⟨by omega, by omega, ek ▸ h3.set (by omega) (by omega) x (by omega), by omega⟩
  · have hk : k.val = n.val + 1 := by scalar_tac
    refine (spec_ok _).2 fun r hr j hj => ?_
    rw [h3 r hr j hj]
    split <;> split <;> first | rfl | omega | skip
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm
theorem Sx.pascal_spec : sets.PASCAL ⦃ c => Sx.Filled c 26 0 ⦄ := by
  unfold sets.PASCAL sets.pascal sets.pascal_loop0
  have most : sets.MOST.val = 25 := by simp [sets.MOST]
  refine loop.spec_decr_nat (fun x => 26 - x.2.val) (fun x => x.2.val ≤ 26 ∧ Sx.Filled x.1 x.2.val 0) _ _ _ ?_ ⟨by simp, fun r hr j hj => ?_⟩
  · rintro ⟨c, n⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [sets.pascal_loop0.body]
    split
    · have hn : n.val ≤ 25 := by scalar_tac
      rw [Pingo.Four.idx_mut c n (by simp; omega)]
      simp only [bind_tc_ok, uncurry_apply_pair]
      rw [Pingo.Four.upd _ 0#usize 1#usize (by simp), bind_tc_ok]
      step with Sx.row_spec _ n hn (Sx.Filled.set (k := 0#usize) h2 (by omega) (by simp) 1#usize (by simp)) as ⟨d, hd⟩
      step as ⟨n', en⟩
      exact ⟨by omega, en ▸ hd, by omega⟩
    · have hn : n.val = 26 := by scalar_tac
      rw [hn] at h2
      exact (spec_ok _).2 h2
  · have rep {T : Type} [Inhabited T] (x : T) (i : ℕ) (hi : i < 26) : (Array.repeat 26#usize x).val[i]! = x := by
      rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]
    rw [rep _ r hr, rep _ j hj, if_neg (by simp)]; rfl
theorem choose_spec (n a : Usize) (hn : n.val ≤ 25) (ha : a.val ≤ 25) : sets.choose n a ⦃ r => r.val = n.val.choose a.val ⦄ := by
  unfold sets.choose
  step with Sx.pascal_spec as ⟨c, hc⟩
  rw [Pingo.Four.idx c n (by simp; omega), bind_tc_ok, Pingo.Four.idx _ a (by simp; omega), spec_ok, hc _ (by omega) _ (by omega), if_pos (by omega)]
theorem with_spec (i : Usize) (w : U32) (hi : i.val < 25) (hw : w.val < 2 ^ 24) : sets.with i w ⦃ r => r.val = up i.val w.val ⦄ := by
  unfold sets.with
  step with Sx.one_shl i (by omega) as ⟨a, ha⟩
  have : 0 < 2 ^ i.val := by positivity
  step as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  step with Sx.one_shl i (by omega) as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨j, hj⟩
  step as ⟨e, he⟩
  refine Sx.bits_ext fun u => ?_
  simp only [UScalar.val_or, UScalar.val_and, hb, ha, hc, he, hd, hj, Sx.size32, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, testBit_up]
  constructor
  · rintro ((⟨x, y⟩ | x) | ⟨-, y, z⟩)
    exacts [.inr ⟨u, if_pos y, x⟩, .inl x.symm, .inr ⟨_, by rw [other, if_neg (by omega)]; omega, z⟩]
  · rintro (rfl | ⟨p, rfl, x⟩)
    · exact .inl (.inr rfl)
    · have := Sx.bit_lt hw x
      unfold other; split
      · exact .inl (.inl ⟨x, ‹_›⟩)
      · exact .inr ⟨by omega, by omega, by rwa [show i.val + (p + 1 - (i.val + 1)) = p by omega]⟩
theorem size_spec (w : U32) : sets.size w ⦃ r => r.val = pop w.val ⦄ := by
  have : pop w.val ≤ 32 := (List.length_filter_le ..).trans (by simp)
  simp only [sets.size, core.num.U32.count_ones, bind_tc_ok, spec_ok]
  rw [Pingo.Sto.cast_small _ (by scalar_tac) (.inl rfl)]
  exact Nat.mod_eq_of_lt (by unfold pop at this; omega)
theorem Sx.grow_spec (n : Usize) (hn : n.val ≤ 25) (d : ℕ) : ∀ (p left : Usize) (set : U32) (out : Vec U32), p.val + d = n.val → left.val ≤ 25 →
    set.val < 2 ^ p.val → out.length + d.choose left.val ≤ 2 ^ 30 →
    sets.grow n p left set out ⦃ r => nats r.val = nats out.val ++ (lex (List.range' p.val d) left.val).map (set.val + ·) ⦄ := by
  have zero (p left : Usize) (set : U32) (out : Vec U32) (l : List ℕ) (e : left = 0#usize) (h : out.length + 1 ≤ 2 ^ 30) :
      alloc.vec.Vec.push out set ⦃ r => nats r.val = nats out.val ++ (lex l left.val).map (set.val + ·) ⦄ := by
    step as ⟨r, hr⟩
    subst e; cases l <;> simp [hr, nats, lex]
  induction d with
  | zero =>
    intro p left set out h1 h2 h3 h4
    rw [sets.grow]
    split
    · exact zero p left set out _ ‹_› (by simpa [‹left = _›] using h4)
    · step as ⟨i, ei⟩
      have : left.val ≠ 0 := by scalar_tac
      rw [if_neg (by scalar_tac), spec_ok, List.eq_nil_of_length_eq_zero (l := lex _ _) (by rw [Sx.lex_len]; exact Nat.choose_eq_zero_of_lt (by simp; omega))]
      simp
  | succ d ih =>
    intro p left set out h1 h2 h3 h4
    rw [sets.grow]
    split
    · exact zero p left set out _ ‹_› (by simpa [‹left = _›] using h4)
    · step as ⟨i, ei⟩
      have : left.val ≠ 0 := by scalar_tac
      split
      · step as ⟨p1, e1⟩
        step as ⟨l1, e2⟩
        step with Sx.one_shl p (by omega) as ⟨b, hb⟩
        simp only [lift, bind_tc_ok]
        have e3 : (set ||| b).val = set.val + 2 ^ p.val := by
          rw [UScalar.val_or, hb, Nat.or_comm, add_comm]; simpa using (Nat.two_pow_add_eq_or_of_lt h3 1).symm
        have e4 : left.val = l1.val + 1 := by omega
        rw [e4, Nat.choose_succ_succ] at h4
        step with ih p1 l1 (set ||| b) out (by omega) (by omega) (by rw [e3, e1, pow_succ]; omega) (by omega) as ⟨o, ho⟩
        have lo : o.length = out.length + d.choose l1.val := by simpa [nats, Sx.lex_len] using congrArg List.length ho
        step as ⟨p2, e5⟩
        refine spec_mono (ih p2 left set o (by omega) h2 (by rw [e5, pow_succ]; omega) (by rw [e4]; simp only [Nat.succ_eq_add_one] at h4; omega)) fun r hr => ?_
        rw [hr, ho, e4, List.range'_succ, lex, e1, e5, e3, List.map_append, List.map_map, List.append_assoc]
        congr 3; funext w; simp only [Function.comp]; omega
      · rw [spec_ok, List.eq_nil_of_length_eq_zero (l := lex _ _) (by rw [Sx.lex_len]; exact Nat.choose_eq_zero_of_lt (by simp; scalar_tac))]
        simp
theorem subsets_spec (hw : Words64) (n a : Usize) (hn : n.val ≤ 25) (ha : a.val ≤ 25) : sets.subsets n a ⦃ r => nats r.val = lex (range n.val) a.val ⦄ := by
  unfold sets.subsets
  step with choose_spec n a hn ha as ⟨c, _⟩
  have t : n.val.choose a.val ≤ 2 ^ 25 := (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) hn)
  refine spec_mono (Sx.grow_spec n hn n.val 0#usize a 0#u32 _ (by simp) ha (by simp) (by simp [alloc.vec.Vec.with_capacity]; omega)) fun r hr => ?_
  simpa [alloc.vec.Vec.with_capacity, nats, List.range_eq_range'] using hr
theorem Sx.bit_one (x : U32) (p : Usize) (hp : p.val < 32) : (x >>> p : Result U32) ⦃ y => ((y &&& 1#u32) = 1#u32 ↔ x.val.testBit p.val) ⦄ := by
  step as ⟨y, e, _⟩
  rw [UScalar.eq_equiv, UScalar.val_and, e, Nat.testBit, show (1#u32).val = 1 from rfl, Nat.and_comm]
  simp [Nat.one_and_eq_mod_two]
theorem Sx.place_spec (n m : Usize) (hn : n.val ≤ 25) (H : U32) (h : H.val ∈ lex (range n.val) m.val) :
    sets.dealer_loop0 ⟨0#usize, n⟩ n H 0#usize m ⦃ r => r.val = (lex (range n.val) m.val).idxOf H.val ⦄ := by
  have top : (lex (range n.val) m.val).idxOf H.val ≤ 2 ^ 25 := List.idxOf_le_length.trans (by
    rw [lex_length]; exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by norm_num) hn))
  unfold sets.dealer_loop0
  refine index_loop _ (fun p (s : Usize × Usize) => ∃ R ∈ lex (List.range' p (n.val - p)) s.2.val, (∀ u, p ≤ u → (R.testBit u ↔ H.val.testBit u)) ∧
    (lex (range n.val) m.val).idxOf H.val = s.1.val + (lex (List.range' p (n.val - p)) s.2.val).idxOf R) _ _ _ _ (by simp)
    ⟨H.val, by simpa [← List.range_eq_range'] using h, fun _ _ => .rfl, by simp [← List.range_eq_range']⟩ ?_ ?_
  · rintro p it it' ⟨place, left⟩ hp e ⟨R, hR, bits, q⟩
    dsimp only at hR q
    rw [show n.val - p.val = (n.val - (p.val + 1)) + 1 by omega, List.range'_succ] at hR q
    have nd : (p.val :: List.range' (p.val + 1) (n.val - (p.val + 1))).Nodup := by rw [← List.range'_succ]; exact List.nodup_range'
    have key := Sx.lex_place nd hR
    simp only [sets.dealer_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with Sx.bit_one H p (by omega) as ⟨y, hy⟩
    rw [← bits _ le_rfl] at hy
    split
    · rw [if_pos (hy.1 ‹_›)] at key
      obtain ⟨c0, R', m', rfl, k⟩ := key
      step as ⟨l, el⟩
      have np : ¬ R'.testBit p.val := fun b => (List.nodup_cons.1 nd).1 (Sx.lex_bit (List.nodup_cons.1 nd).2 m' b)
      refine ⟨_, rfl, R', el ▸ m', fun u hu => ?_, by rw [q, k, el]⟩
      rw [← bits u (by omega), Sx.bit_add np]
      exact ⟨.inr, fun x => x.resolve_left (by omega)⟩
    · rw [if_neg fun b => ‹¬ _› (hy.2 b)] at key
      obtain ⟨m', k⟩ := key
      have few : left.val ≤ 25 := by
        by_contra c
        rw [List.eq_nil_of_length_eq_zero (l := lex _ _) (by rw [Sx.lex_len]; exact Nat.choose_eq_zero_of_lt (by simp; omega))] at m'
        cases m'
      split
      · have l0 : 0 < left.val := by scalar_tac
        rw [if_pos l0, List.length_range'] at k
        step as ⟨a, ea⟩
        step as ⟨b, eb⟩
        step as ⟨c, ec⟩
        step with choose_spec b c (by omega) (by omega) as ⟨x, ex⟩
        rw [ec, show b.val = n.val - (p.val + 1) by omega] at ex
        step as ⟨z, ez⟩
        exact ⟨_, rfl, R, m', fun u hu => bits u (by omega), by rw [q, k]; dsimp only; omega⟩
      · rw [if_neg (by scalar_tac)] at k
        exact (spec_ok _).2 ⟨_, rfl, R, m', fun u hu => bits u (by omega), by rw [q, k]; dsimp only; omega⟩
  · rintro it it' ⟨place, left⟩ e ⟨R, hR, -, q⟩
    simp only [sets.dealer_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    dsimp only at hR q
    rw [Nat.sub_self, List.range'_zero] at hR q
    generalize left.val = c at hR q
    cases c with
    | zero => have : R = 0 := by simpa [lex] using hR
              simpa [this, lex] using q.symm
    | succ c => simp [lex] at hR
theorem Sx.rank_spec (H : U32) (c : Usize) (h : c.val < pop H.val) :
    sets.dealer_loop1 ⟨0#usize, c⟩ H ⦃ x => (range 32).filter x.val.testBit = ((range 32).filter H.val.testBit).drop c.val ⦄ := by
  unfold sets.dealer_loop1
  refine index_loop _ (fun n (x : U32) => (range 32).filter x.val.testBit = ((range 32).filter H.val.testBit).drop n) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e q
    simp only [sets.dealer_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have : x.val ≠ 0 := fun z => by
      have := congrArg List.length q
      rw [z, List.length_drop, ← pop, ← pop, pop, List.filter_eq_nil_iff.2 (by simp), List.length_nil] at this; omega
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [← List.tail_drop, ← q, ← Pingo.Kg.filter_tail, UScalar.val_and, hy]
    exact List.filter_congr fun p _ => Pingo.Kg.clear_bit p x.val
  · rintro it it' x e q
    simpa only [sets.dealer_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left'] using q
theorem dealer_spec {c : Class} (hN : c.N ≤ 25) (hm : 1 ≤ c.m) (n : Usize) (hn : n.val = c.N) (H : U32) (h : H.val ∈ c.ordered) :
    sets.dealer n H ⦃ r => r.val = c.dealer H.val ⦄ := by
  obtain ⟨-, b, e⟩ := Sx.holder_bits hN h
  unfold sets.dealer
  step with size_spec H as ⟨m, em⟩
  rw [b] at em
  step with Sx.place_spec n m (by omega) H (by rwa [hn, em]) as ⟨p, ep⟩
  step as ⟨i, ei⟩
  have lt : i.val < c.m := by rw [ei, em]; exact Nat.mod_lt _ hm
  step with Sx.rank_spec H i (by omega) as ⟨x, hx⟩
  rw [List.drop_eq_getElem_cons (by rw [← pop]; omega)] at hx
  have f := Pingo.Kg.find_head _ _ _ _ hx
  have small := List.mem_range.1 (List.mem_filter.1 (List.getElem_mem (l := (range 32).filter H.val.testBit) (n := i.val) (by rw [← pop]; omega))).1
  simp only [core.num.U32.trailing_zeros, bind_tc_ok, spec_ok]
  rw [Pingo.Sto.cast_small _ (by scalar_tac) (.inl rfl), Class.dealer, Class.ordered, ← hn, ← em, ← ep, ← ei, hn, ← e,
    getElem!_pos _ _ (by rw [← pop]; omega), ← f]
  exact Nat.mod_eq_of_lt (by omega)
theorem Sx.bit_not (w : U32) (p : ℕ) (hp : p < 32) : (~~~ w).val.testBit p ↔ ¬ w.val.testBit p := by
  have : (~~~ w).val = (~~~ w.bv).toNat := rfl
  rw [this, BitVec.testBit_toNat, BitVec.getLsbD_not, show w.val = w.bv.toNat from rfl, BitVec.testBit_toNat]
  simp [hp]
/-- The idle parties of a set, as Asked::new forms them. -/
theorem without_spec {k : Held} (hN : k.c.N ≤ 25) (hi : k.i < k.c.N) (i : Usize) (e : i.val = k.i) {S : Finset ℕ} (hS : S ⊆ Finset.range k.c.N)
    (w all : U32) (hw : w.val = word S) (ha : all.val = 2 ^ (k.c.N - 1) - 1) : sets.without i (~~~ w) ⦃ r => (r &&& all).val = k.idle S ⦄ := by
  have key := Sx.bit_not w
  generalize ~~~ w = x at key
  unfold sets.without
  step with Sx.one_shl i (by omega) as ⟨a, ea⟩
  have : 0 < 2 ^ i.val := by positivity
  step as ⟨b, eb⟩
  simp only [lift, bind_tc_ok]
  step as ⟨j, ej⟩
  step as ⟨c, ec⟩
  step as ⟨d, ed⟩
  refine Sx.bits_ext fun p => ?_
  simp only [UScalar.val_or, UScalar.val_and, ea, eb, ec, ed, ej, ha, Sx.size32, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Sx.testBit_idle, e]
  rw [and_comm]
  refine and_congr_right fun hp => ?_
  rw [← testBit_word, ← hw, other]
  split
  · rw [← key p (by omega)]
    exact ⟨fun | .inl y => y.1 | .inr y => by omega, fun y => .inl ⟨y, ‹_›⟩⟩
  · rw [← key (p + 1) (by omega), show k.i + 1 + (p - k.i) = p + 1 by omega]
    exact ⟨fun | .inl y => by omega | .inr y => y.2.2, fun y => .inr ⟨by omega, by omega, y⟩⟩

end Refine.GlazeKeygen
