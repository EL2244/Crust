import Refine.RimeEarned.Proof.Places.Gains
import Refine.RimeEarned.Proof.Frame
/-! # The places of an attempt -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics Offsets
namespace Ranks
omit [rime_earned.Ext] in section
/-- The number of ranks at or above y. -/
def reach (R : ℕ → ℕ) (y : ℕ) : ℕ := #{i ∈ range 256 | y ≤ R i}
theorem reached {R : ℕ → ℕ} {m y : ℕ} (h1 : m ≤ reach R y) (h2 : reach R (y + 1) < m) (i : ℕ) :
    y ≤ R i ↔ #{j ∈ range 256 | R i < R j} < m := by
  constructor
  · intro h
    exact (card_le_card (monotone_filter_right _ fun j _ hj => by omega)).trans_lt h2
  · intro h
    by_contra c
    exact absurd (h1.trans (card_le_card (monotone_filter_right _ fun j _ hj => by omega))) (not_le.2 h)
theorem filter_length (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ((List.range n).filter (P ·)).length = #{i ∈ range n | P i} := rfl
theorem range_rows (n : ℕ) : List.range (256 * n) = (List.range n).flatMap fun r => (List.range 256).map (256 * r + ·) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, List.range_add, ih, List.range_succ (n := n), List.flatMap_append]; simp
theorem row_card (rank : ℕ → ℤ) {k r i : ℕ} (hr : r < k) (hi : i < 256) :
    #{p ∈ range (256 * k) | p / 256 = (256 * r + i) / 256 ∧ rank (256 * r + i) < rank p} =
      #{j ∈ range 256 | rank (256 * r + i) < rank (256 * r + j)} := by
  refine card_nbij' (· % 256) (256 * r + ·) (fun p hp => ?_) (fun j hj => ?_) (fun p hp => ?_) (fun j hj => ?_) <;>
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at *
  · exact ⟨Nat.mod_lt _ (by norm_num), by rw [show 256 * r + p % 256 = p by omega]; exact hp.2.2⟩
  · exact ⟨by omega, by omega, hj.2⟩
  · omega
  · omega
theorem rows_length {L : ℕ → List ℕ} {m : ℕ} (n : ℕ) (h : ∀ r < n, m ≤ (L r).length) :
    n * m ≤ ((List.range n).flatMap L).length ∧ (((List.range n).flatMap L).length = n * m → ∀ r < n, (L r).length = m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun r hr => h r (by omega)
    have := h n (by omega)
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.succ_mul]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by omega, fun e r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with c | rfl
    exacts [b (by omega) r c, by omega]
theorem rows_get {L : ℕ → List ℕ} {m : ℕ} (n : ℕ) (h : ∀ r < n, (L r).length = m) (hL : ∀ r, ∀ p ∈ L r, p / 256 = 1 + r) :
    ((List.range n).flatMap L).length = n * m ∧ ∀ i < n * m, ((List.range n).flatMap L)[i]! / 256 = 1 + i / m := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun r hr => h r (by omega)
    have e := h n (by omega)
    rw [List.range_succ, List.flatMap_append, Nat.succ_mul]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by rw [List.length_append, a, e], fun i hi => ?_⟩
    by_cases c : i < n * m
    · rw [← b i c, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD,
        hL n _ (get_mem (by omega))]
      exact congrArg (1 + ·) (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)).symm
end

theorem ranks_spec (gains keys : Slice U8) (hg : gains.val.length = 256) (hk : keys.val.length = 1024) : view.ranks gains keys
    ⦃ v => NatsAre 256 v.val fun i => ((gains.val[i]!).val + 1) * 2 ^ 32 - num (bytes keys.val) (4 * i) 4 ⦄ := by
  have := usize_big
  unfold view.ranks view.ranks_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => NatsAre k v.val fun i =>
    ((gains.val[i]!).val + 1) * 2 ^ 32 - num (bytes keys.val) (4 * i) 4) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro p it it' v hp n hv
    have hp : p.val < 256 := hp
    have lv := (natsAre_iff.1 hv).1
    unfold nextOf at n
    simp only [view.ranks_loop.body, n, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step with slice_index keys i1 (by omega) as ⟨k0, f0⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with slice_index keys i4 (by omega) as ⟨k1, f1⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step with slice_index keys i7 (by omega) as ⟨k2, f2⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step with slice_index keys i10 (by omega) as ⟨k3, f3⟩
    step with slice_index gains p (by omega) as ⟨y, ey⟩
    have by' : y.val < 256 := by scalar_tac
    have fy : (core.convert.num.FromU64U8.from y).val = y.val := by simp
    have ek : (core.num.U32.from_le_bytes (Array.make 4#usize [k0, k1, k2, k3])).val = num (bytes keys.val) (4 * p.val) 4 := by
      rw [u32_from_le, num, ← bytes_part]
      congr 2
      refine ext_get (by simp [part]; omega) fun j hj => ?_
      have hj : j < 4 := by simpa using hj
      have : (part keys.val (4 * p.val) 4)[j]! = keys.val[4 * p.val + j]! := by
        simp [part, List.getElem!_eq_getElem?_getD, hj]
      rw [this]
      interval_cases j
      · rw [Nat.add_zero, ← e1, ← f0]; rfl
      · rw [← e3, ← e4, ← f1]; rfl
      · rw [← e6, ← e7, ← f2]; rfl
      · rw [← e9, ← e10, ← f3]; rfl
    generalize core.num.U32.from_le_bytes _ = key at ek
    have bk : key.val < 2 ^ 32 := by scalar_tac
    have fk : (core.convert.num.FromU64U32.from key).val = key.val := by simp
    step as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    have e15' : i15.val = (y.val + 1) * 2 ^ 32 := by
      rw [e15, e14, fy, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
    step as ⟨i17, e17⟩
    step as ⟨v', ev'⟩
    exact ⟨_, rfl, ev' ▸ push hv (by rw [e17, e15', fk, ek, ey])⟩
  · rintro it it' v n hv
    unfold nextOf at n
    simp only [view.ranks_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem reach_spec (v : Slice U64) {R} (hv : NatsAre 256 v.val R) (y : U64) : view.reach v y ⦃ c => c.val = reach R y.val ⦄ := by
  have := usize_big
  obtain ⟨lv, vv⟩ := natsAre_iff.1 hv
  unfold view.reach view.reach_loop
  refine index_loop _ (fun k (c : Usize) => c.val = #{i ∈ range k | y.val ≤ R i} ∧ c.val ≤ k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' c hp n ⟨hc, bc⟩
    have hp : p.val < 256 := by simpa [lv] using hp
    unfold nextOf at n
    simp only [view.reach_loop.body, n, bind_tc_ok]
    step with slice_index v p (by omega) as ⟨r, er⟩
    have er' : r.val = R p.val := er ▸ vv _ hp
    step with Word.size_of_bool as ⟨b, eb⟩
    have : b.val ≤ 1 := by rw [eb]; split <;> omega
    step as ⟨c', ec'⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [ec', hc, eb, range_add_one, filter_insert]
    by_cases t : y.val ≤ R p.val
    · rw [if_pos t, card_insert_of_notMem (by simp), if_pos (by simpa [← er'] using t)]
    · rw [if_neg t, if_neg (by simpa [← er'] using t), Nat.add_zero]
  · rintro it it' c n ⟨hc, -⟩
    unfold nextOf at n
    simp only [view.reach_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hc, reach]; simp [lv]⟩
theorem edge_spec (v : Slice U64) {R} (hv : NatsAre 256 v.val R) (hR : ∀ i < 256, R i < 2 ^ 40) (m : Usize) (hm : 0 < m.val ∧ m.val ≤ 256) :
    view.edge v m ⦃ y => m.val ≤ reach R y.val ∧ reach R (y.val + 1) < m.val ⦄ := by
  unfold view.edge
  step as ⟨hi, ehi⟩
  have ehi' : hi.val = 2 ^ 40 := by rw [ehi]; simp [U64.size, U64.numBits]
  unfold view.edge_loop
  refine loop.spec_decr_nat (fun s => s.2.val - s.1.val)
    (fun s => s.1.val < s.2.val ∧ s.2.val ≤ 2 ^ 40 ∧ m.val ≤ reach R s.1.val ∧ reach R s.2.val < m.val) _ _ _ ?_ ⟨by simp [ehi'], ehi'.le, ?_, ?_⟩
  · rintro ⟨lo, up⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [view.edge_loop.body]
    step as ⟨d, ed⟩
    split
    · next c =>
      have c : 1 < d.val := by scalar_tac
      step as ⟨s, es⟩
      step as ⟨mid, em⟩
      step with reach_spec v hv mid as ⟨n, en⟩
      split
      · next t => exact (spec_ok _).2 ⟨by dsimp only; omega, h2, by dsimp only; rw [← en]; scalar_tac, h4, by dsimp only; omega⟩
      · next t => exact (spec_ok _).2 ⟨by dsimp only; omega, by dsimp only; omega, h3, by dsimp only; rw [← en]; scalar_tac,
          by dsimp only; omega⟩
    · next c =>
      have c : d.val ≤ 1 := by scalar_tac
      exact (spec_ok _).2 ⟨h3, by rwa [show lo.val + 1 = up.val by omega]⟩
  · show m.val ≤ reach R 0
    simp [reach, hm.2]
  · show reach R hi.val < m.val
    rw [reach, filter_false_of_mem fun i h => by have := hR i (mem_range.1 h); omega]
    exact hm.1
theorem put_reached_spec (v : Slice U64) {R} (hv : NatsAre 256 v.val R) (y : U64) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 20) :
    view.put_reached v y out ⦃ r => nats r.val = nats out.val ++ (List.range 256).filter (y.val ≤ R ·) ⦄ := by
  have := usize_big
  obtain ⟨lv, vv⟩ := natsAre_iff.1 hv
  unfold view.put_reached view.put_reached_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => nats r.val = nats out.val ++ (List.range k).filter (y.val ≤ R ·) ∧
    r.val.length ≤ out.val.length + k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' r hp n ⟨hr, br⟩
    have hp : p.val < 256 := hp
    unfold nextOf at n
    simp only [view.put_reached_loop.body, n, bind_tc_ok, lift]
    step with slice_index v p (by omega) as ⟨z, ez⟩
    have ez' : z.val = R p.val := ez ▸ vv _ hp
    rw [List.range_succ, List.filter_append]
    split
    · next t =>
      have t : y.val ≤ R p.val := by scalar_tac
      have c : (UScalar.cast .U8 p).val = p.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hp)
      step as ⟨r', er'⟩
      refine ⟨_, rfl, ?_, by rw [er']; simp; omega⟩
      rw [er', nats_append, hr, List.append_assoc]
      simp [nats, c, t]
    · next t =>
      have t : ¬ y.val ≤ R p.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [hr, t], by omega⟩
  · rintro it it' r n ⟨hr, -⟩
    unfold nextOf at n
    simp only [view.put_reached_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem vec_part {T : Type} (s : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ y => y.val = part s.val a.val n ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s.slice (by show a.val ≤ b.val; omega) hb) fun _ e => by
    rw [e.1, List.slice, part, h, Nat.add_sub_cancel_left]; rfl
theorem part_get {T : Type} [Inhabited T] (l : List T) (a n p : ℕ) (h : p < n) : (part l a n)[p]! = l[a + p]! := by
  simp [part, List.getElem!_eq_getElem?_getD, h]
theorem part_part {T : Type} (l : List T) (a n b m : ℕ) (h : b + m ≤ n) : part (part l a n) b m = part l (a + b) m := by
  rw [part, part, part, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
theorem num_lt (b : Bytes) (i : ℕ) : num b i 4 < 2 ^ 32 :=
  (number_lt _).trans_le ((Nat.pow_le_pow_right (by norm_num) (by simp [part] : _ ≤ 4)).trans (by norm_num))
/-- The places that row r takes, for the ranks rank. -/
def taken (rank : ℕ → ℤ) (m r : ℕ) : List ℕ :=
  (List.range 256).filter fun i => #{j ∈ range 256 | rank (256 * r + i) < rank (256 * r + j)} < m
theorem places_loop_spec (m : Usize) (hm : 0 < m.val ∧ m.val ≤ 256) (k n : Usize) (bk : k.val ≤ 7) (gains keys : alloc.vec.Vec U8)
    {Γ : ℕ → ℕ} {rank : ℕ → ℤ} (hg : NatsAre (256 * k.val) gains.val Γ) (hΓ : ∀ p, Γ p ≤ 44) (hk : keys.val.length = 1024 * k.val)
    (hrank : ∀ i, rank (256 + i) = 2 ^ 32 * Γ i - num (bytes keys.val) (4 * i) 4) :
    view.places_loop ⟨0#usize, k⟩ m gains keys (alloc.vec.Vec.with_capacity U8 n) ⦃ r =>
      nats r.val = (List.range k.val).flatMap (fun s => taken rank m.val (s + 1)) ∧ ∀ s < k.val, m.val ≤ (taken rank m.val (s + 1)).length ⦄ := by
  have := usize_big
  obtain ⟨lg, vg⟩ := natsAre_iff.1 hg
  unfold view.places_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) => s.1 = keys ∧ s.2.val.length ≤ 256 * k ∧
    nats s.2.val = (List.range k).flatMap (fun s => taken rank m.val (s + 1)) ∧ ∀ r < k, m.val ≤ (taken rank m.val (r + 1)).length)
    _ _ _ _ (by simp) ⟨rfl, by simp, rfl, by simp⟩ ?_ ?_
  · rintro s it it' ⟨ks, out⟩ hs n ⟨e, bo, ho, lo⟩
    dsimp only at e bo ho lo
    subst e
    have hs : s.val < k.val := hs
    unfold nextOf at n
    simp only [view.places_loop.body, n, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with vec_part gains i1 i3 256 (by omega) (by omega) as ⟨s1, f1⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step with vec_part ks i4 i6 1024 (by omega) (by omega) as ⟨s2, f2⟩
    step with ranks_spec s1 s2 (by simp [f1, part]; omega) (by simp [f2, part]; omega) as ⟨v, hv⟩
    set R : ℕ → ℕ := fun i => (Γ (256 * s.val + i) + 1) * 2 ^ 32 - num (bytes ks.val) (4 * (256 * s.val + i)) 4 with hR
    have hv' : NatsAre 256 v.deref.val R := by
      rw [deref_val]
      refine hv.trans (List.map_congr_left fun i hi => ?_)
      have hi : i < 256 := List.mem_range.1 hi
      rw [f1, f2, part_get _ _ _ _ hi, e1, vg _ (by omega), bytes_part, num, part_part _ _ _ _ _ (by omega), e4, hR]
      simp only [num]
      congr 3; omega
    have cast (i : ℕ) : (R i : ℤ) = rank (256 * (s.val + 1) + i) + 2 ^ 32 := by
      have := num_lt (bytes ks.val) (4 * (256 * s.val + i))
      rw [show 256 * (s.val + 1) + i = 256 + (256 * s.val + i) by ring, hrank]
      simp only [hR]
      rw [Nat.cast_sub (by nlinarith)]
      push_cast; ring
    step with edge_spec v.deref hv' (fun i _ => by have := hΓ (256 * s.val + i); simp only [hR]; omega) m hm as ⟨y, y1, y2⟩
    step with put_reached_spec v.deref hv' y out (by omega) as ⟨out', eo⟩
    have same : (List.range 256).filter (y.val ≤ R ·) = taken rank m.val (s.val + 1) := by
      refine List.filter_congr fun i _ => decide_eq_decide.2 ((reached y1 y2 i).trans ?_)
      rw [filter_congr (q := fun j => rank (256 * (s.val + 1) + i) < rank (256 * (s.val + 1) + j)) fun j _ => by
        rw [← Nat.cast_lt (α := ℤ), cast, cast, add_lt_add_iff_right]]
    have len : (taken rank m.val (s.val + 1)).length ≤ 256 := (List.length_filter_le _ _).trans (by simp)
    refine ⟨_, rfl, rfl, ?_, ?_, fun r hr => ?_⟩
    · have := congrArg List.length eo
      rw [same, List.length_append, nats_length, nats_length] at this
      dsimp only; omega
    · rw [List.range_succ, List.flatMap_append, ← ho, eo, same]; simp
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with c | rfl
      · exact lo r c
      · rw [← same, filter_length]; exact y1
  · rintro it it' ⟨ks, out⟩ n ⟨-, -, ho, lo⟩
    unfold nextOf at n
    simp only [view.places_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho, lo⟩
theorem chosen (rank : ℕ → ℤ) (m k : ℕ) :
    (List.range' 256 (256 * k - 256)).filter (fun p => #{p' ∈ range (256 * k) | p' / 256 = p / 256 ∧ rank p < rank p'} < m) =
      (List.range (k - 1)).flatMap fun r => (taken rank m (r + 1)).map (256 * (r + 1) + ·) := by
  rw [List.range'_eq_map_range, show 256 * k - 256 = 256 * (k - 1) by omega, range_rows, List.map_flatMap, List.filter_flatMap]
  refine List.flatMap_congr fun r hr => ?_
  have hr : r + 1 < k := by have := List.mem_range.1 hr; omega
  rw [List.map_map, show ((256 + ·) ∘ (256 * r + ·) : ℕ → ℕ) = (256 * (r + 1) + ·) from funext fun i => by
    simp only [Function.comp_apply]; ring, List.filter_map, taken]
  refine congrArg (List.map _) (List.filter_congr fun i hi => ?_)
  simp only [Function.comp_apply, row_card rank hr (List.mem_range.1 hi)]
theorem taken_lt {rank m r i} (h : i ∈ taken rank m r) : i < 256 := List.mem_range.1 (List.mem_filter.1 h).1

theorem places_spec (C : Laws φ) (h : IsRow x g.ρ) (vw) (seeds : Slice U8) (j : U16) (base : Slice U16) (o : Slice U32) {O}
    (hs : seeds.length ≤ 2 ^ 20) (hb : base.length = g.ρ.nP) (ho : IsImage g.ρ o.val O) : view.places x vw seeds j base o
      ⦃ (Option.Rel (IsPlaces g.ρ) · (g.places φ (bytes vw.val) (bytes seeds.val) j.val (nats base.val) O)) ⦄ := by
  have := usize_big
  have zk := h.sizes.k
  have zP := h.sizes.nP
  have zm := h.sizes.m
  have zL := h.sizes.L
  have em := h.m
  have es0 := h.s0
  have eR : g.ρ.nR = (g.ρ.k - 1) * g.ρ.m := rfl
  unfold view.places Group.places
  step with gains_spec h base o hb ho as ⟨gains, hg⟩
  have lg := (natsAre_iff.1 hg).1
  step with score_spec h gains.deref (by simp [lg]; omega) as ⟨sc, esc⟩
  have esc' : sc.val = g.score (nats base.val) O := by rw [esc, deref_val, hg, score_eq]
  split
  · next c =>
    rw [if_neg fun t => by have := t.1; scalar_tac]
    exact (spec_ok _).2 .none
  · next c =>
    have c : g.score (nats base.val) O ≤ g.ρ.S0 := by scalar_tac
    simp only [lift, bind_tc_ok]
    refine spec_bind (h_spec _ "order" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨a0, l0⟩ => ?_
    step with part_spec a0 vw.to_slice (by rw [l0]; simp; omega) as ⟨f1, a1, l1⟩
    have l1' : f1.input.length = 72 := by rw [l1, l0]; simp
    step with part_spec a1 seeds (by omega) as ⟨f2, a2, l2⟩
    step with word_spec a2 j (by omega) as ⟨f3, a3, l3⟩
    step with scored_spec h as ⟨n0, en0⟩
    step as ⟨n, en⟩
    have en' : n.val = 4 * (g.ρ.nP - 256) := by omega
    step with stream_spec C a3 n as ⟨keys, ek, lk⟩
    have ek' : bytes keys.val = φ.H "order" [bytes vw.val, bytes seeds.val, le 2 j.val] (4 * (g.ρ.nP - 256)) := by
      rw [ek, en']; simp [Head.hash]
    step with row_places_spec h as ⟨i3, e3⟩
    step with scored_spec h as ⟨i4, e4⟩
    rw [← ek', Row.nP, chosen]
    set rank : ℕ → ℤ := fun p => 2 ^ 32 * (g.gain (nats base.val) O p : ℤ) - num (bytes keys.val) (4 * (p - 256)) 4 with hrank
    clear_value rank
    step with places_loop_spec (rank := rank) x.m (by omega) i4 i3 (by omega) gains keys
      (by rw [show 256 * i4.val = g.ρ.nP - 256 by omega]; exact hg) (fun p => (gain_le g _ O _).trans (by omega))
      (lk.trans (by omega)) (fun i => by rw [hrank]; simp only [Nat.add_sub_cancel_left]) as ⟨out, eo, lo⟩
    step with row_refined_spec h as ⟨i5, e5⟩
    rw [em, e4] at eo lo
    have len : ((List.range (g.ρ.k - 1)).flatMap fun r => (taken rank g.ρ.m (r + 1)).map (256 * (r + 1) + ·)).length = out.val.length := by
      rw [← nats_length out.val, eo, List.length_flatMap, List.length_flatMap]; simp only [List.length_map]
    split
    · next t =>
      have t : out.val.length = g.ρ.nR := by scalar_tac
      rw [if_pos ⟨c, len.trans t⟩]
      refine (spec_ok _).2 (.some ⟨em, ?_, len.trans t, ?_, ?_⟩)
      · rw [eo, List.map_flatMap]
        refine List.flatMap_congr fun r _ => ?_
        rw [List.map_map]
        conv_lhs => rw [← List.map_id (taken rank g.ρ.m (r + 1))]
        exact List.map_congr_left fun i hi => by have := taken_lt hi; simp only [id, Function.comp]; omega
      · rw [← chosen]
        exact (List.pairwise_lt_range' (s := 256) 1 Nat.one_pos).filter _
      · have each := (rows_length _ lo).2 (by rw [← eo, nats_length, t, eR])
        refine (rows_get (L := fun r => (taken rank g.ρ.m (r + 1)).map (256 * (r + 1) + ·)) _
          (fun r hr => by rw [List.length_map, each r hr]) fun r p hp => ?_).2
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        have := taken_lt hi
        omega
    · next t =>
      rw [if_neg fun u => t (by have := len.symm.trans u.2; scalar_tac)]
      exact (spec_ok _).2 .none
end Ranks
end Refine.RimeEarned
