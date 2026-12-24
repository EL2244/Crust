import Refine.PingoHelped.Statement.DealtKey
import Refine.PingoHelped.Proof.Store.Seeds
import Refine.PingoHelped.Proof.Plans.Bits
/-! # The groups that hold a signer -/
noncomputable section
namespace Refine.PingoHelped.Dealt.Ky
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range)
open Refine.Pingo.Sto

theorem put_spec (x : U32) (l : List U32) (h : (nats l).Pairwise (· ≤ ·)) : core.slice.putSorted core.cmp.OrdU32 x l
    ⦃ m => (nats m.val).Pairwise (· ≤ ·) ∧ (nats m.val).Perm (x.val :: nats l) ⦄ := by
  induction l with
  | nil => simp [core.slice.putSorted, nats]
  | cons y l ih =>
    simp only [nats, List.map_cons, List.pairwise_cons] at h ih ⊢
    rw [core.slice.putSorted]
    have e : core.cmp.OrdU32.cmp y x = ok (compare y.val x.val) := rfl
    rw [e, bind_tc_ok]
    split
    · have c : y.val < x.val := Nat.compare_eq_lt.1 ‹_›
      refine spec_bind (ih h.2) fun m hm => (spec_ok _).2 ?_
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨⟨fun z hz => ?_, hm.1⟩, (hm.2.cons _).trans (.swap ..)⟩
      rcases List.mem_cons.1 (hm.2.mem_iff.1 hz) with rfl | hz
      exacts [c.le, h.1 z hz]
    · have c : x.val ≤ y.val := not_lt.1 (mt Nat.compare_eq_lt.2 ‹_›)
      refine (spec_ok _).2 ?_
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
      refine ⟨⟨?_, h⟩, .refl _⟩
      rintro z (rfl | hz)
      exacts [c, c.trans (h.1 z hz)]
theorem sorted_spec (l : List U32) : core.slice.sorted core.cmp.OrdU32 l ⦃ m => (nats m.val).Pairwise (· ≤ ·) ∧ (nats m.val).Perm (nats l) ⦄ := by
  induction l with
  | nil => simp [core.slice.sorted, nats]
  | cons x l ih =>
    rw [core.slice.sorted]
    exact spec_bind ih fun m hm => spec_bind (put_spec x m.val hm.1) fun r hr => (spec_ok _).2 ⟨hr.1, hr.2.trans (hm.2.cons _)⟩
theorem sort_spec (s : Slice U32) : core.slice.Slice.sort_unstable core.cmp.OrdU32 s ⦃ r => (nats r.val).Pairwise (· ≤ ·) ∧ (nats r.val).Perm (nats s.val) ⦄ :=
  spec_bind (sorted_spec s.val) fun _ hm => (spec_ok _).2 (by rw [Slice.from_val]; exact hm)
theorem leading (x : U32) : (core.num.U32.leading_zeros x).val = 32 - Nat.size x.val := by
  have hs : Nat.size x.val ≤ 32 := Nat.size_le.2 x.bv.isLt
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
  split
  · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; rfl
  · next h =>
    have h0 : x.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have e : Nat.size x.val = Nat.log 2 x.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
      (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
    show (32 - Nat.log 2 x.val - 1) % 2 ^ 32 = _
    omega

variable (i : ℕ)
/-- G with one more place above its other members, among the places below n. -/
def wider (n G : ℕ) : List ℕ := ((range n).filter fun p => Nat.size (G ^^^ 2 ^ i) ≤ p ∧ p ≠ i).map (G ||| 2 ^ ·)
def layer : ℕ → List ℕ
  | 0 => [2 ^ i]
  | k + 1 => (layer k).flatMap (wider i 25)
def layers (n : ℕ) : List ℕ := (range n).flatMap (layer i)
theorem size_add {G p : ℕ} (hp : p < 64) (h : ¬ G.testBit p) : size (G ||| 2 ^ p) = size G + 1 := by
  rw [PingoHelped.size_eq_card, PingoHelped.size_eq_card, ← Finset.card_insert_of_notMem (a := p) (by simp [PingoHelped.mem_members, h])]
  congr 1; ext q
  simp only [List.mem_toFinset, PingoHelped.mem_members, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
  constructor
  · rintro ⟨a, b | rfl⟩
    exacts [.inr ⟨a, b⟩, .inl rfl]
  · rintro (rfl | ⟨a, b⟩)
    exacts [⟨hp, .inr rfl⟩, ⟨a, .inl b⟩]
theorem above {G p : ℕ} : Nat.size (G ^^^ 2 ^ i) ≤ p ↔ ∀ q, p ≤ q → G.testBit q = decide (i = q) := by
  rw [Nat.size_le]
  refine ⟨fun h q hq => ?_, fun h => Nat.lt_pow_two_of_testBit _ fun q hq => by simp [h q hq, Nat.testBit_two_pow]⟩
  have := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) hq))
  simpa [Nat.testBit_two_pow] using this
theorem mem_wider {n G H : ℕ} : H ∈ wider i n G ↔ ∃ p < n, (∀ q, p ≤ q → G.testBit q = decide (i = q)) ∧ p ≠ i ∧ H = G ||| 2 ^ p := by
  simp only [wider, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, above]
  exact ⟨fun ⟨p, ⟨a, b, c⟩, e⟩ => ⟨p, a, b, c, e.symm⟩, fun ⟨p, a, b, c, e⟩ => ⟨p, ⟨a, b, c⟩, e.symm⟩⟩
variable {i} (hi : i < 25)
include hi
theorem mem_layer (k G : ℕ) : G ∈ layer i k ↔ G < 2 ^ 25 ∧ G.testBit i ∧ size G = k + 1 := by
  induction k generalizing G with
  | zero =>
    simp only [layer, List.mem_singleton]
    refine ⟨fun e => e ▸ ⟨Nat.pow_lt_pow_right (by norm_num) hi, by simp, by simp [size, PingoHelped.members_pow (show i < 64 by omega)]⟩, fun ⟨a, b, c⟩ => ?_⟩
    obtain ⟨x, e⟩ := List.length_eq_one_iff.1 c
    have m (q) : G.testBit q ↔ q = x := by rw [PingoHelped.bit_mem (by omega), e, List.mem_singleton]
    exact Nat.eq_of_testBit_eq fun q => by rw [Bool.eq_iff_iff, m, (m i).1 b]; simp [Nat.testBit_two_pow, eq_comm]
  | succ k ih =>
    simp only [layer, List.mem_flatMap, mem_wider, ih]
    constructor
    · rintro ⟨H, ⟨a, b, c⟩, p, hp, up, ne, rfl⟩
      exact ⟨Nat.or_lt_two_pow a (Nat.pow_lt_pow_right (by norm_num) hp), by simp [b],
        by rw [size_add (by omega) (by simp [up p le_rfl, ne.symm]), c]⟩
    · rintro ⟨a, b, c⟩
      have ne : ((Finset.range 25).filter fun q => G.testBit q ∧ q ≠ i).Nonempty := by
        by_contra e
        have : (members G).Subperm [i] := (PingoHelped.members_nodup G).subperm fun q hq => by
          have t := (PingoHelped.mem_members.1 hq).2
          by_contra d
          exact e ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 (PingoHelped.lt_of_bit a t), t, by simpa using d⟩⟩
        have := this.length_le
        simp only [size, List.length_singleton] at *; omega
      obtain ⟨p, hp, top⟩ := Finset.exists_max_image _ id ne
      simp only [Finset.mem_filter, Finset.mem_range, id, and_imp] at hp top
      have e : G = (G ^^^ 2 ^ p) ||| 2 ^ p := Nat.eq_of_testBit_eq fun q => by
        by_cases d : p = q
        · subst d; simp [hp.2.1]
        · simp [d]
      have off : ¬ (G ^^^ 2 ^ p).testBit p := by simp [hp.2.1]
      refine ⟨G ^^^ 2 ^ p, ⟨Nat.xor_lt_two_pow a (Nat.pow_lt_pow_right (by norm_num) hp.1), by simp [b, hp.2.2], ?_⟩, p, hp.1, fun q hq => ?_, hp.2.2, e⟩
      · have := size_add (show p < 64 by omega) off
        rw [← e] at this; omega
      · by_cases d : p = q
        · subst d; simp [hp.2.1, hp.2.2.symm]
        · by_cases d' : i = q
          · subst d'; simp [b, d]
          · have : ¬ G.testBit q := fun t => by have := top q (PingoHelped.lt_of_bit a t) t (Ne.symm d'); omega
            simp [d, d', this]
omit hi in
theorem nodup_layer (k : ℕ) : (layer i k).Nodup := by
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    have key {G H p q : ℕ} (u : ∀ r, p ≤ r → G.testBit r = decide (i = r)) (v : ∀ r, q ≤ r → H.testBit r = decide (i = r)) (a : p ≠ i) (b : q ≠ i)
        (e : G ||| 2 ^ p = H ||| 2 ^ q) : p = q := by
      by_contra d
      rcases Nat.lt_or_gt_of_ne d with l | l
      · have := congrArg (·.testBit q) e
        simp [d, u q l.le, b.symm] at this
      · have := congrArg (·.testBit p) e
        simp [Ne.symm d, v p l.le, a.symm] at this
    refine List.nodup_flatMap.2 ⟨fun G _ => (List.nodup_range.filter _).map_on fun p hp q hq e => ?_, ih.imp fun {G H} ne => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq, above] at hp hq
      exact key hp.2.1 hq.2.1 hp.2.2 hq.2.2 e
    · intro x hx hy
      obtain ⟨p, -, u, a, rfl⟩ := (mem_wider i).1 hx
      obtain ⟨q, -, v, b, e⟩ := (mem_wider i).1 hy
      obtain rfl := key u v a b e
      refine ne (Nat.eq_of_testBit_eq fun r => ?_)
      by_cases d : p = r
      · subst d; rw [u p le_rfl, v p le_rfl]
      · simpa [Nat.testBit_two_pow, d] using congrArg (·.testBit r) e
theorem mem_layers (n G : ℕ) : G ∈ layers i n ↔ G < 2 ^ 25 ∧ G.testBit i ∧ size G ≤ n := by
  simp only [layers, List.mem_flatMap, List.mem_range, mem_layer hi]
  refine ⟨fun ⟨k, a, b, c, d⟩ => ⟨b, c, by omega⟩, fun ⟨b, c, d⟩ => ?_⟩
  have := PingoHelped.size_pos (G := G) (by omega) (by rintro rfl; simp at c)
  exact ⟨size G - 1, by omega, b, c, by omega⟩
theorem nodup_layers (n : ℕ) : (layers i n).Nodup :=
  List.nodup_flatMap.2 ⟨fun k _ => nodup_layer k, List.nodup_range.imp fun ne x hx hy => ne (by
    have := ((mem_layer hi ..).1 hx).2.2; have := ((mem_layer hi ..).1 hy).2.2; omega)⟩
theorem layers_le (n : ℕ) : (layers i n).length ≤ 2 ^ 25 := PingoHelped.length_le_pow (nodup_layers hi n) fun w h => ((mem_layers hi n w).1 h).1

omit hi in
theorem wider_succ (n G : ℕ) : wider i (n + 1) G = wider i n G ++ if Nat.size (G ^^^ 2 ^ i) ≤ n ∧ n ≠ i then [G ||| 2 ^ n] else [] := by
  rw [wider, List.range_succ, List.filter_append, List.map_append]
  congr 1; split <;> simp [*]
omit hi in
theorem wider_low {n G : ℕ} (h : n ≤ Nat.size (G ^^^ 2 ^ i)) : wider i n G = [] := by
  rw [wider, List.filter_eq_nil_iff.2, List.map_nil]
  intro p hp; have := List.mem_range.1 hp; simp; omega
omit hi in
theorem one_shift (p : Usize) (hp : p.val < 25) : (1#u32 <<< p : Result U32) ⦃ x => x.val = 2 ^ p.val ⦄ := by
  step as ⟨x, e, _⟩
  rw [e, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by rw [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by norm_num) (by simp [UScalarTy.numBits]; omega))

omit hi in
theorem count_spec (hw : Words64) (t a : Usize) (ht : t.val = 25) (ha : a.val ≤ 24) : dealt.groups.count t a ⦃ _ => True ⦄ := by
  have big := hw.max
  unfold dealt.groups.count dealt.groups.count_loop
  step as ⟨b, hb⟩
  refine index_loop _ (fun n (o : Usize) => o.val ≤ 2 ^ 24 * n) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' o hj e q
    have hj : j.val < b.val := hj
    simp only [dealt.groups.count_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨c, hc⟩
    step with choose_spec c j (by omega) (by omega) as ⟨d, hd⟩
    have : d.val ≤ 2 ^ 24 := by rw [hd, show c.val = 24 by omega]; exact Nat.choose_le_two_pow ..
    step as ⟨o', ho⟩
    exact ⟨_, rfl, by omega⟩
  · rintro it it' o e -
    simp only [dealt.groups.count_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem list_spec (hw : Words64) (t a me : Usize) (ht : t.val = 25) (ha : a.val ≤ 24) (hm : me.val = i) :
    dealt.groups.list t a me ⦃ r => ∃ v, r = .Ok v ∧ nats v.val = groupsOf i a.val ⦄ := by
  have big := hw.max
  have inner (out : alloc.vec.Vec U32) (x s : Usize) (G : ℕ) (hx : x.val < out.val.length) (hG : (out.val[x.val]!).val = G) (hs : s.val = Nat.size (G ^^^ 2 ^ i))
      (s25 : s.val ≤ 25) (room : out.val.length ≤ 2 ^ 25) : dealt.groups.list_loop0_loop0_loop0 ⟨s, t⟩ me out x ⦃ v => nats v.val = nats out.val ++ wider i 25 G ⦄ := by
    unfold dealt.groups.list_loop0_loop0_loop0
    refine index_loop _ (fun n (v : alloc.vec.Vec U32) => nats v.val = nats out.val ++ wider i n G ∧ v.val.length ≤ 2 ^ 25 + n ∧ s.val ≤ n ∧
      x.val < v.val.length ∧ (v.val[x.val]!).val = G) _ _ _ _ (by omega) ⟨by rw [wider_low hs.le, List.append_nil], by omega, le_rfl, hx, hG⟩ ?_ ?_
    · rintro p it it' v hp e ⟨q1, q2, q3, q4, q5⟩
      simp only [dealt.groups.list_loop0_loop0_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, uncurry_apply_pair]
      split
      · next c =>
        have c : p.val ≠ i := fun d => by simp [UScalar.eq_of_val_eq (d.trans hm.symm)] at c
        step with uget v x q4 as ⟨g, eg⟩
        step with one_shift p (by omega) as ⟨b, eb⟩
        step as ⟨v', ev⟩
        refine ⟨_, rfl, ?_, by simp [ev]; omega, by omega, by simp [ev]; omega, ?_⟩
        · rw [wider_succ, if_pos ⟨by omega, c⟩, ← List.append_assoc, ← q1, ev, ← q5, ← eb, ← eg]; simp [nats]
        · rw [ev, getElem!_pos _ _ (by simp; omega), List.getElem_append_left q4, ← getElem!_pos v.val _ q4, q5]
      · next c =>
        have c : p.val = i := by rw [← hm]; simpa using c
        exact (spec_ok _).2 ⟨_, rfl, by rw [wider_succ, if_neg (by omega), List.append_nil, q1], by omega, by omega, q4, q5⟩
    · rintro it it' v e q
      simp only [dealt.groups.list_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ht ▸ q.1⟩
  have middle (k : ℕ) (out : alloc.vec.Vec U32) (f : Usize) (ho : nats out.val = layers i (k + 1)) (hf : f.val = (layers i k).length) :
      dealt.groups.list_loop0_loop0 ⟨f, out.len⟩ t me out ⦃ v => nats v.val = layers i (k + 2) ⦄ := by
    have split : layers i (k + 1) = layers i k ++ layer i k := by simp [layers, List.range_succ]
    have split' : layers i (k + 2) = layers i (k + 1) ++ (layer i k).flatMap (wider i 25) := by rw [layers, List.range_succ]; simp [layers, layer]
    have lo : out.val.length = f.val + (layer i k).length := by rw [← nats_length, ho, split, hf, List.length_append]
    have top := layers_le hi (k + 2)
    unfold dealt.groups.list_loop0_loop0
    refine index_loop _ (fun n (v : alloc.vec.Vec U32) => f.val ≤ n ∧ nats v.val = layers i (k + 1) ++ ((layer i k).take (n - f.val)).flatMap (wider i 25)) _ _ _ _
      (by simp; omega) ⟨le_rfl, by simp [ho]⟩ ?_ ?_
    · rintro x it it' v hx e ⟨q0, q⟩
      have hx : x.val < out.val.length := hx
      have lt : x.val - f.val < (layer i k).length := by omega
      have lv : v.val.length ≤ 2 ^ 25 ∧ out.val.length ≤ v.val.length := by
        rw [← nats_length v.val, q, ← nats_length out.val, ho, List.length_append]
        refine ⟨le_trans ?_ top, by omega⟩
        rw [split', List.length_append]
        exact Nat.add_le_add_left ((List.take_sublist ..).flatMap _).length_le _
      have eG : (v.val[x.val]!).val = (layer i k)[x.val - f.val] := by
        rw [Refine.Pingo.Sto.nats_at q _ (by rw [← q, nats_length]; omega), List.getElem_append_left (by rw [← ho, nats_length]; omega)]
        simp only [split]
        rw [List.getElem_append_right (by omega)]; simp [hf]
      obtain ⟨m1, m2, -⟩ := (mem_layer hi k _).1 (List.getElem_mem lt)
      simp only [dealt.groups.list_loop0_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, uncurry_apply_pair]
      step with uget v x (by omega) as ⟨g, eg⟩
      step with one_shift me (by omega) as ⟨b, eb⟩
      have sz : Nat.size (g ^^^ b).val ≤ 25 := by
        rw [UScalar.val_xor, eg, eG, eb, hm]; exact Nat.size_le.2 (Nat.xor_lt_two_pow m1 (Nat.pow_lt_pow_right (by norm_num) hi))
      have ld := leading (g ^^^ b)
      step as ⟨w, ew, _⟩
      have vw : (UScalar.cast .Usize w).val = Nat.size (g ^^^ b).val := by rw [cast_small _ (by omega) (.inl rfl)]; omega
      step with inner v x _ _ (by omega) eG (by rw [vw, UScalar.val_xor, eg, eG, eb, hm]) (by omega) lv.1 as ⟨v', ev⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [ev, q, show x.val + 1 - f.val = x.val - f.val + 1 by omega, List.take_succ_eq_append_getElem lt]
      simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · rintro it it' v e ⟨-, q⟩
      simp only [dealt.groups.list_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [q, split', List.take_of_length_le (by simp; omega)]⟩
  unfold dealt.groups.list
  refine spec_bind (count_spec hw t a ht ha) fun _ _ => ?_
  simp only [Mem.space_eq, branch_ok, bind_tc_ok]
  step with one_shift me (by omega) as ⟨b, eb⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ b (by simp [alloc.vec.Vec.with_capacity]; omega)) fun first ef => ?_
  have outer (out : alloc.vec.Vec U32) (ho : nats out.val = [2 ^ i]) : dealt.groups.list_loop0 ⟨0#usize, a⟩ t me out 0#usize ⦃ v => nats v.val = layers i (a.val + 1) ⦄ := by
    unfold dealt.groups.list_loop0
    refine index_loop _ (fun n (y : alloc.vec.Vec U32 × Usize) => nats y.1.val = layers i (n + 1) ∧ y.2.val = (layers i n).length) _ _ _ _ (by simp)
      ⟨by simpa [layers, layer] using ho, rfl⟩ ?_ ?_
    · rintro n it it' ⟨v, f⟩ hn e ⟨q1, q2⟩
      simp only [dealt.groups.list_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step with middle n.val v f q1 q2 as ⟨v', ev⟩
      exact ⟨_, rfl, ev, by rw [← q1, nats_length]; rfl⟩
    · rintro it it' ⟨v, f⟩ e q
      simp only [dealt.groups.list_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, q.1⟩
  refine spec_bind (outer _ (by rw [ef, ← hm, ← eb]; rfl)) fun v ev => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with sort_spec v.slice as ⟨s, s1, s2⟩
  have s2 : (nats s.val).Perm (layers i (a.val + 1)) := ev ▸ s2
  refine ⟨_, rfl, ?_⟩
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) s1 ((List.pairwise_le_range).filter _) (s2.trans ?_)
  refine (List.perm_ext_iff_of_nodup (nodup_layers hi _) (List.nodup_range.filter _)).2 fun G => ?_
  simp only [mem_layers hi, List.mem_filter, List.mem_range, decide_eq_true_eq]

end Refine.PingoHelped.Dealt.Ky
