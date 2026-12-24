import Refine.MoulinUnaided.Proof.Program.NoiseRounds
import Refine.MoulinUnaided.Proof.Program.NoiseJoin
/-! # src/gadgets.rs: the noise and the mask of an attempt, and a block of nonces

The block is in Block, and the first steps of the noise are in NoiseStart, NoiseRounds and NoiseJoin. -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

variable {V : View} {R : Run} {p : program.Program} {ls : List Lab} {h c a r level : ℕ} {cs : List Cmp} {rw rc : Prop}
  {N : gadgets.Noise}

theorem number_sum (n : NumId) : ∑ t ∈ range (2 * n.g), (2 : Fp) ^ t • ev V.k (bitOf V n t) = ev V.k (V.num n).val := by
  rw [MoulinUnaided.Box.Num.val, map_sum]
  refine sum_nbij' (fun t => (.ofNat _ (t / 2), .ofNat _ t)) (fun x => 2 * x.1.val + x.2.val) (by simp)
    (fun x _ => mem_range.2 (by omega)) (fun t ht => ?_) (fun x _ => ?_) fun t ht => ?_
  · have := mem_range.1 ht
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (show t / 2 < n.g by omega)]; omega
  · exact Prod.ext (by rw [show (2 * x.1.val + x.2.val) / 2 = x.1.val by omega, ofNat_fin])
      (Fin.ext (by simp only [Fin.val_ofNat]; omega))
  · have := mem_range.1 ht
    rw [map_smul]
    congr 2
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (show t / 2 < n.g by omega)]; omega
/-- A term of a sum: its factor, and its wire, which does not wait. -/
def TermIs (R : Run) (p : program.Program) (x : Fp) (A : Val) (t : program.Term) : Prop :=
  (Word t.factor x ∧ Is R p t.wire A) ∧ Rdy p t.wire.val
/-- The factors and the values of the 181 terms of E + r. -/
def termFactor (i : ℕ) : Fp := 2 ^ (if i < 13 then 31 + min i 11 else if i < 137 then (i - 13) % 31 else i - 137)
def termValue (V : View) (a : ℕ) (j : Fin 2) (i : ℕ) : Val := ev V.k (if i < 13 then V.less (.th (tn a) (.ofNat _ i))
  else if i < 137 then V.bit (.nb (tn a) (.ofNat _ (i - 13))) else bitOf V (.cand (.try (tn a) j)) (i - 137))
theorem term_low {i} (hi : i < 13) (j) : termFactor i = 2 ^ (31 + min i 11) ∧
    termValue V a j i = ev V.k (V.less (.th (tn a) (.ofNat _ i))) := by
  rw [termFactor, termValue, if_pos hi, if_pos hi]; exact ⟨rfl, rfl⟩
theorem term_mid {i} (hi : i < 124) (j) : termFactor (13 + i) = 2 ^ (i % 31) ∧
    termValue V a j (13 + i) = ev V.k (V.bit (.nb (tn a) (.ofNat _ i))) := by
  rw [termFactor, termValue, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩
theorem term_high (i j) : termFactor (137 + i) = 2 ^ i ∧ termValue V a j (137 + i) = ev V.k (bitOf V (.cand (.try (tn a) j)) i) := by
  rw [termFactor, termValue, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩
theorem terms_sum (j : Fin 2) : ∑ i ∈ range 181, termFactor i • termValue V a j i =
    ev V.k (V.gn (tn a) + (V.num (.cand (.try (tn a) j))).val) := by
  have e1 : ∑ i ∈ range 13, termFactor i • termValue V a j i =
      ev V.k (∑ i : Fin 13, (2 : Fp) ^ (31 + min i.val 11) • V.less (.th (tn a) i)) := by
    rw [map_sum, sum_range]
    exact sum_congr rfl fun i _ => by rw [(term_low (V := V) (a := a) i.isLt j).1, (term_low i.isLt j).2, ofNat_fin, map_smul]
  have e2 : ∑ i ∈ range 124, termFactor (13 + i) • termValue V a j (13 + i) =
      ev V.k (∑ i : Fin 124, (2 : Fp) ^ (i.val % 31) • V.bit (.nb (tn a) i)) := by
    rw [map_sum, sum_range]
    exact sum_congr rfl fun i _ => by rw [(term_mid (V := V) (a := a) i.isLt j).1, (term_mid i.isLt j).2, ofNat_fin, map_smul]
  have e3 : ∑ i ∈ range 44, termFactor (137 + i) • termValue V a j (137 + i) = ev V.k (V.num (.cand (.try (tn a) j))).val :=
    (sum_congr rfl fun i _ => by rw [(term_high (V := V) (a := a) i j).1, (term_high i j).2]).trans (number_sum (.cand (.try (tn a) j)))
  rw [sum_range_add _ 137 44, sum_range_add _ 13 124, e1, e2, e3, View.gn, map_add, map_add]
theorem one_shift {e : ℕ} (he : e < 62) : ((1 : ℤ) <<< e).bmod I64.size = 2 ^ e := by
  rw [show I64.size = 2 ^ 64 by simp [I64.size, I64.numBits]]
  interval_cases e <;> rfl

variable [Ext]
theorem power_term {ty : UScalarTy} {k : UScalar ty} [HShiftLeft I64 (UScalar ty) (Result I64)] {w : U32} {A : Val} {e : ℕ}
    (hs : (1#i64 <<< k : Result I64) ⦃ x => x.val = 2 ^ e ⦄) (hw : Is R p w A ∧ Rdy p w.val) {β : Type}
    {next : program.Term → Result β} {post : β → Prop} (hn : ∀ t, TermIs R p (2 ^ e) A t → next t ⦃ post ⦄) :
    (do let i ← 1#i64 <<< k; let f ← moulin_core.field.Fp.from_i64 i; let t ← program.Wire.times w f; next t) ⦃ post ⦄ := by
  refine spec_bind hs fun i hi => spec_bind (fp_from_i64 i) fun f hf => ?_
  simp only [program.Wire.times, bind_tc_ok]
  exact hn _ ⟨⟨hf.congr (by rw [hi]; simp), hw.1⟩, hw.2⟩
theorem shift_size {k : Usize} (hk : k.val < 62) : (1#i64 <<< k : Result I64) ⦃ x => x.val = 2 ^ k.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, one_shift hk]
theorem shift_32 {k : U32} (hk : k.val < 62) : (1#i64 <<< k : Result I64) ⦃ x => x.val = 2 ^ k.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, one_shift hk]

variable (T : Told V R) (s : St V R p ls h c) (ha : a < 4 * V.k.blocks) (hc : c + 2 ^ 14 < 2 ^ 31)
include T s ha hc
theorem noise_ranges (n : NoiseIs V R p N a true (cmpsOf a) 5 2 rw True ls)
    (hp : ls ++ [.good (.try (tn a) 0), .good (.try (tn a) 1)] <+: plan V) :
    N.open_ranges p ⦃ y => let ms := [Lab.good (.try (tn a) 0), .good (.try (tn a) 1)]
      Go V R p y.2 ls ms h c (2 ^ 14) ∧ NoiseIs V R y.2 y.1 a true (cmpsOf a) 5 2 rw True (ls ++ ms) ⦄ := by
  let P (j : ℕ) (w : U32) := IsL V R p w (V.less (.good (.try (tn a) (.ofNat 2 j)))) ∧ Rdy p w.val
  unfold gadgets.Noise.open_ranges
  refine spec_bind (Pₘ := fun y => y.1 = N ∧ Fill P 2 y.2.val) ?_ ?_
  · unfold gadgets.Noise.open_ranges_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec U32) => Fill P k v.val) _ _ _ _ (by simp) Fill.nil ?_ ?_
    · rintro i it it' v hi e f
      rw [candidates_val] at hi
      simp only [gadgets.Noise.open_ranges_loop.body, e, bind_tc_ok, Std.lift]
      step as ⟨j, hj⟩
      have hj : j.val = 13 + (Fin.ofNat 2 i.val).val := by simp at hj ⊢; omega
      refine spec_bind (result_spec n.cmps (hj ▸ cmps_good _)) fun w hw => ?_
      exact spec_bind (vec_push v w (by rw [f.1]; omega)) fun v' ev => spec.ret ⟨_, rfl, ev ▸ f.push ⟨hw.1, hw.2 trivial⟩⟩
    · rintro it it' v e f
      simp only [gadgets.Noise.open_ranges_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, rfl, candidates_val ▸ f⟩
  rintro ⟨_, v⟩ ⟨rfl, f⟩
  have lv : v.deref.val.length = 2 := (deref_val v).symm ▸ f.1
  refine spec_bind (list_spec s.good (fun w hw => ?_) (s.room (by omega))) ?_
  · obtain ⟨_, _, x⟩ := f.mem (deref_val v ▸ hw)
    exact x.1.1
  rintro ⟨ws, q⟩ ⟨u, b⟩
  rw [lv] at u b
  rw [deref_val] at b
  have g := s.quiet u
  refine spec_bind (show_spec T g.stays (X := fun j => V.less (.good (.try (tn a) (.ofNat 2 j))))
    (b.has fun i hi => ((f.2 i hi).1.mono g.later).2) (fun i hi => ?_) rfl hp (fun i l e => ?_) (by omega)) ?_
  · have hi := b.len ▸ hi
    rw [b.wire i hi]
    exact g.later.rdy _ (f.2 i hi).1.1 (f.2 i hi).2
  · have lt : i < 2 := (List.getElem?_eq_some_iff.1 e).1
    interval_cases i <;> cases e <;> rfl
  rintro ⟨o, q'⟩ ⟨g', e, -⟩
  have all := g.then0 g'
  have n' := n.mono all.later
  have nd := List.disjoint_of_nodup_append (hp.sublist.nodup (plan_nodup T.valid))
  unfold gadgets.Masks.spent
  simp only [bind_assoc_eq, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (len_spec _) fun k hk => ?_
  rw [massert, if_pos (decide_eq_true (UScalar.eq_of_val_eq (n.masks.2.trans (hk.trans n.masks.1.len).symm))), bind_tc_ok]
  refine spec.ret ⟨all.weaken (by norm_num), n'.numbers, n'.low, n'.pairs, n'.masks, n'.cmps, n'.sets, fun _ => ⟨by simp, ?_, ?_⟩⟩ <;>
    rw [show o.first.val = _ from e, next, spotOf, List.idxOf_append_of_notMem fun x => nd x (by simp)] <;> simp [Nat.add_assoc]
theorem candidate_spec (n : NoiseIs V R p N a true cs r level rw rc ls) (hp : ls <+: plan V)
    (heard : ∀ j, Lab.good (.try (tn a) j) ∈ ls.take h) (sound : Bool) :
    N.candidate p sound ⦃ y => (y.2 = true ↔ sound = true ∧ ∀ j, V.sh (.good (.try (tn a) j)) = 0 ∨ V.sh (.good (.try (tn a) j)) = 1) ∧
      y.1.val = (V.taken (tn a)).elim 2 (·.val) ⦄ := by
  have mem (j) := List.mem_of_mem_take (heard j)
  obtain ⟨-, e0, e1⟩ := n.range (mem 0)
  have val (j) : R.vals (spotOf V ls (.good (.try (tn a) j))) = V.sh (.good (.try (tn a) j)) := by
    obtain ⟨t, ht⟩ := hp
    have lt := List.idxOf_lt_length_of_mem (mem j)
    exact T.sh _ _ (by rw [← ht, List.getElem?_append_left lt, List.getElem?_eq_getElem lt, List.getElem_idxOf])
  have early : ls.idxOf (Lab.good (.try (tn a) 1)) < h := by
    have := List.idxOf_lt_length_of_mem (heard 1)
    rw [← List.take_append_drop h ls, List.idxOf_append_of_mem (heard 1)]
    exact this.trans_le (List.length_take_le _ _)
  unfold gadgets.Noise.candidate
  refine spec_bind (opened_run_spec s.good.toFormed (by rw [s.heard, candidates_val]; unfold spotOf at e1; omega)) fun x hx => ?_
  rw [candidates_val] at hx
  refine spec_mono (first_one_spec hx _ sound) fun y ⟨h1, h2, h3, h4⟩ => ?_
  have v0 : R.vals (N.in_range.first.val + 0) = V.sh (.good (.try (tn a) 0)) := by rw [Nat.add_zero, e0, val]
  have v1 : R.vals (N.in_range.first.val + 1) = V.sh (.good (.try (tn a) 1)) := by rw [e1, val]
  refine ⟨h1.trans (and_congr_right fun _ => ⟨fun b j => ?_, fun b i hi => ?_⟩), ?_⟩
  · fin_cases j
    exacts [v0 ▸ b 0 (by decide), v1 ▸ b 1 (by decide)]
  · interval_cases i
    exacts [v0 ▸ b 0, v1 ▸ b 1]
  · unfold View.taken takenBy
    obtain e | e | e : y.1.val = 0 ∨ y.1.val = 1 ∨ y.1.val = 2 := by omega
    · rw [if_pos (v0 ▸ e ▸ (h3 (by omega)).2), e]; rfl
    · rw [if_neg (v0 ▸ h4 0 (by simp) (by omega)), if_pos (v1 ▸ e ▸ (h3 (by omega)).2), e]; rfl
    · rw [if_neg (v0 ▸ h4 0 (by simp) (by omega)), if_neg (v1 ▸ h4 1 (by simp) (by omega)), e]; rfl
variable (n : NoiseIs V R p N a true (cmpsOf a) 5 2 True True ls) {j : Usize} (hj : j.val < 2)
include n
theorem masked_noise_spec : N.masked_noise p j ⦃ y => Go V R p y.2 ls [] h c (2 ^ 14) ∧ Rdy y.2 y.1.val ∧
    IsL V R y.2 y.1 (V.gn (tn a) + (V.num (.cand (.try (tn a) ⟨j, hj⟩))).val) ⦄ := by
  have g := s.good.toFormed
  let P (i : ℕ) := TermIs R p (termFactor i) (termValue V a ⟨j, hj⟩ i)
  have read {ws n X} (m : Means V R p ws n X) (rd : Rdys p ws) {i : Usize} (hi : i.val < n) :
      p.at ws i ⦃ w => IsL V R p w (X i.val) ∧ Rdy p w.val ⦄ :=
    spec_mono (at_spec g m.valid (m.len ▸ hi)) fun w hw => ⟨⟨hw.2, hw.1 ▸ m.den _ hi⟩, hw.1 ▸ rd _ (m.len ▸ hi)⟩
  unfold gadgets.Noise.masked_noise
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun y => N = y.1 ∧ Fill P 13 y.2.val) ?_ ?_
  · unfold gadgets.Noise.masked_noise_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec program.Term) => Fill P k v.val) _ _ _ _ (by simp) Fill.nil ?_ ?_
    · rintro i it it' v hi e f
      have hi : i.val < 13 := by simpa using hi
      simp only [gadgets.Noise.masked_noise_loop0.body, e, bind_tc_ok]
      refine spec_bind (result_spec n.cmps (cmps_th hi)) fun w hw => spec_bind (threshold_at hi) ?_
      rintro ⟨_, _, k⟩ ⟨-, -, -, hk⟩
      simp only at hk
      refine power_term (shift_32 (by omega)) ⟨hw.1, hw.2 trivial⟩ fun t ht => ?_
      refine spec_bind (vec_push v t (by rw [f.1]; omega)) fun v' ev => spec.ret ⟨_, rfl, ev ▸ f.push ?_⟩
      simpa only [P, term_low (V := V) (a := a) hi ⟨j, hj⟩, hk] using ht
    · rintro it it' v e f
      simp only [gadgets.Noise.masked_noise_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, rfl, by simpa using f⟩
  rintro ⟨_, v0⟩ ⟨rfl, f0⟩
  refine spec_bind (Pₘ := fun y => N = y.1 ∧ Fill P 137 y.2.val) ?_ ?_
  · unfold gadgets.Noise.masked_noise_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec program.Term) => Fill P (13 + k) v.val) _ _ _ _ (by simp) f0 ?_ ?_
    · rintro i it it' v hi e f
      rw [noise_bits_val] at hi
      have := period_val
      simp only [gadgets.Noise.masked_noise_loop1.body, e, bind_tc_ok]
      refine spec_bind (read n.low.1 n.low.2 hi) fun w hw => ?_
      step as ⟨k, hk⟩
      rw [period_val] at hk
      refine power_term (shift_size (by omega)) hw fun t ht => ?_
      refine spec_bind (vec_push v t (by rw [f.1]; omega)) fun v' ev => spec.ret ⟨_, rfl, ev ▸ f.push ?_⟩
      simpa only [P, term_mid (V := V) (a := a) hi ⟨j, hj⟩, hk] using ht
    · rintro it it' v e f
      simp only [gadgets.Noise.masked_noise_loop1.body, e, bind_tc_ok]
      rw [noise_bits_val] at f
      exact spec.ret ⟨_, rfl, rfl, f⟩
  rintro ⟨_, v1⟩ ⟨rfl, f1⟩
  refine spec_bind (Pₘ := fun y => Fill P 181 y.val) ?_ fun v f => ?_
  · have num := n.numbers.2 (12 + (⟨j, hj⟩ : Fin 2)) (by simp only; omega)
    rw [numOf_cand] at num
    unfold gadgets.Noise.masked_noise_loop2
    refine index_loop _ (fun k (v : alloc.vec.Vec program.Term) => Fill P (137 + k) v.val) _ _ _ _ (by simp) f1 ?_ ?_
    · rintro i it it' v hi e f
      rw [candidate_bits_val] at hi
      have := numbers_val
      simp only [gadgets.Noise.masked_noise_loop2.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      refine spec_bind (vec_gives _ (by rw [n.numbers.1]; omega)) ?_; rintro _ rfl
      rw [show u.val = 12 + j.val by omega]
      refine spec_bind (read num.1 num.2.1 hi) fun w hw => power_term (shift_size (by omega)) hw fun t ht => ?_
      refine spec_bind (vec_push v t (by rw [f.1]; omega)) fun v' ev => spec.ret ⟨_, rfl, ev ▸ f.push ?_⟩
      simpa only [P, term_high (V := V) (a := a) i ⟨j, hj⟩] using ht
    · rintro it it' v e f
      simp only [gadgets.Noise.masked_noise_loop2.body, e, bind_tc_ok]
      rw [candidate_bits_val] at f
      exact spec.ret ⟨_, rfl, f⟩
  rw [← deref_val] at f
  refine spec_mono (sum_spec s.good f.1 (fun i hi => (f.2 i hi).1) (s.room (by omega))) fun y ⟨u, b, _, rd⟩ =>
    ⟨(s.quiet u).weaken (by norm_num), rd fun i hi => (f.2 i hi).2, b.1, b.2.trans (terms_sum _)⟩
theorem cell_bits_spec : N.cell_bits p j ⦃ y => Go V R p y.2 ls [] h c (2 ^ 14) ∧ Rdys y.2 y.1 ∧
    Means V R y.2 y.1 120 fun i => V.hot (tn a) ⟨j, hj⟩ (.ofNat _ i) ⦄ := by
  have g := s.good.toFormed
  let P (x : ℕ) (w : U32) := IsL V R p w (V.sets (tn a) ⟨j, hj⟩ 2 (setOf x)) ∧ Rdy p w.val
  unfold gadgets.Noise.cell_bits
  refine spec_bind (one_spec g) fun w hw => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind sets_val fun e he => spec_bind (Pₘ := fun v => Fill P 128 v.val) ?_ fun v f => ?_
  · unfold gadgets.Noise.cell_bits_loop
    refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec U32) => Fill P k v.val) _ _ _ _ ?_ ?_ ?_
    · obtain ⟨b0, b1, b2⟩ := g.den_base (le_refl (oneAt p))
      have one : P 0 w := ⟨⟨hw ▸ b2, by rw [hw, b0, sets_empty, ← s.unit]; rfl⟩, hw ▸ b1⟩
      exact (Fill.nil (P := P)).push one
    · rintro i it it' v lo hi e f
      simp only [gadgets.Noise.cell_bits_loop.body, e, bind_tc_ok]
      refine place_of hj (by omega) fun k hk => spec_bind (vec_gives _ (by rw [n.sets.1]; omega)) ?_; rintro _ rfl
      have x := n.sets.2 ⟨j, hj⟩ i (by omega) (show i.val ≠ 0 by simp at lo; omega)
      exact spec_bind (vec_push v _ (by rw [f.1]; omega)) fun v' ev =>
        spec.ret (.inl ⟨_, rfl, ev ▸ f.push (hk ▸ ⟨x.1, x.2 trivial⟩)⟩)
    · rintro it it' v e f
      simp only [gadgets.Noise.cell_bits_loop.body, e, bind_tc_ok]
      rw [he] at f
      exact spec.ret ⟨_, rfl, f⟩
  rw [← deref_val] at f
  refine spec_bind (list_spec s.good (fun w hw => let ⟨_, _, x⟩ := f.mem hw; x.1.1) (s.room (by rw [f.1]; omega))) ?_
  rintro ⟨ws, q⟩ ⟨u, b⟩
  rw [f.1] at u b
  have g2 := s.quiet u
  have m : Means V R q ws 128 fun x => V.sets (tn a) ⟨j, hj⟩ 2 (setOf x) := b.has fun i hi => ((f.2 i hi).1.mono g2.later).2
  have rd : Rdys q ws := fun i hi => by
    have hi := b.len ▸ hi
    rw [b.wire i hi]
    exact g2.later.rdy _ (f.2 i hi).1.1 (f.2 i hi).2
  refine spec_bind (map_spec g2.stays.good m (m := .OneHot) rfl (g2.stays.room (by omega))) ?_
  rintro ⟨w1, q'⟩ ⟨u', m', rd'⟩
  have := cell_count; have := m'.len
  refine spec_bind (slice_spec u'.good.toFormed m'.valid (by simp) (by simp only at *; omega)) fun w2 ⟨b', _⟩ => ?_
  simp only [cell_count, UScalar.ofNatCore_val_eq, Nat.sub_zero, Nat.zero_add] at b'
  refine spec.ret ⟨(g2.then0 (g2.stays.quiet u')).weaken (by norm_num), fun i hi => ?_, b'.has fun i hi => ?_⟩
  · have hi := b'.len ▸ hi
    rw [b'.wire i hi]
    exact rd' rd i (by simp only at *; omega)
  · rw [m'.den i (by omega), hot_eq _ hi]
end Refine.MoulinUnaided.Prog
