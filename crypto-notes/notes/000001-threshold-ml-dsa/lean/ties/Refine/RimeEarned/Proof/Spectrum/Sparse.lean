import Refine.RimeEarned.Proof.Spectrum.Ball
import Refine.RimeEarned.Proof.Spectrum.Tables
/-! # A challenge as the list of its places -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Refine.Mldsa (read_spec set_get)

/-- The places below k at which z is not zero. -/
def support (z : R) (k : ℕ) : List ℕ := (List.range k).filter (co z · ≠ 0)
theorem support_succ (z : R) (k : ℕ) : support z (k + 1) = support z k ++ if co z k ≠ 0 then [k] else [] := by
  unfold support; rw [List.range_succ, List.filter_append]; by_cases c : co z k = 0 <;> simp [c]
theorem support_sum (z : R) (f : ℕ → ℤ) (k : ℕ) :
    ((support z k).map fun a => co z a * f a).sum = ∑ a ∈ range k, co z a * f a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [support_succ, List.map_append, List.sum_append, ih, sum_range_succ]; by_cases c : co z k = 0 <;> simp [c]
theorem support_length {z} (hz : Ball z) {k} (hk : k ≤ 256) : (support z k).length = ∑ a ∈ range k, (co z a).natAbs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [support_succ, List.length_append, ih (by omega), sum_range_succ]
    rcases hz.1 k (by omega) with e | e | e <;> simp [e]
theorem support_le {z} (hz : Ball z) {k} (hk : k ≤ 256) : (support z k).length ≤ 59 := by
  rw [support_length hz hk]; exact (sum_le_sum_of_subset (range_mono hk)).trans hz.2
theorem IsSparse.support_all {s z} (h : IsSparse s z) : (support z 256).length = s.len.val := by
  rw [support_length h.ball le_rfl, h.len.2]
theorem IsSparse.len_le {s z} (h : IsSparse s z) : s.len.val ≤ 59 := h.support_all ▸ support_le h.ball le_rfl
theorem sum_places (l : List ℕ) (f : ℕ → ℤ) : ∑ n ∈ range l.length, f l[n]! = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]; rfl

theorem of_signs_spec (c : Array I16 256#usize) {z} (hz : Ball z) (hc : ∀ i < 256, (c.val[i]!).val = co z i) :
    spectrum.Sparse.of_signs c ⦃ (IsSparse · z) ⦄ := by
  unfold spectrum.Sparse.of_signs spectrum.Sparse.of_signs_loop
  let I (k : ℕ) (s : Usize × Array U8 64#usize × Array I16 512#usize) : Prop := s.1.val = (support z k).length ∧
    (nats s.2.1.val).take s.1.val = support z k ∧ ∀ i < k, (s.2.2.val[255 - i]!).val = co z i ∧ (s.2.2.val[511 - i]!).val = -co z i
  refine spec_bind (index_loop _ I (I 256) _ _ _ (by simp) ⟨rfl, rfl, fun i hi => by simp at hi⟩ ?_ ?_) ?_
  · rintro i it it' ⟨n, a, b⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 256 := hi
    dsimp only at h1 h2 h3
    have hn := support_le hz hi.le
    have hle := hz.le hi
    simp only [spectrum.Sparse.of_signs_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec c i hi) fun i2 e2 => ?_
    step as ⟨i3, e3⟩
    step as ⟨a2, ea2⟩
    refine spec_bind (read_spec c i hi) fun i4 e4 => ?_
    have v4 : i4.val = co z i.val := by rw [e4, hc _ hi]
    refine spec_bind (Word.sub16 _ i4 (by rw [v4]; simpa using hle.trans_lt (by norm_num))) fun i5 e5 => ?_
    step as ⟨i6, e6⟩
    step as ⟨a3, ea3⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨a4, ea4⟩
    refine spec_bind (read_spec c i hi) fun i9 e9 => ?_
    have v9 : i9.val = co z i.val := by rw [e9, hc _ hi]
    have v8 : i8.val = i.val := by scalar_tac
    have v7 : i7.val = n.val := by omega
    refine spec_bind (Pₘ := fun u : Bool => u = decide (co z i.val ≠ 0)) ?_ fun u eu => ?_
    · split
      · rename_i d
        have : co z i.val ≠ 0 := fun k => bne_iff_ne.1 d (IScalar.eq_of_val_eq (v9.trans k))
        rw [spec_ok, decide_eq_true this, decide_eq_true_eq]
        show n.val < 63
        omega
      · rename_i d
        have : co z i.val = 0 := by rw [← v9, not_ne_iff.1 (mt bne_iff_ne.2 d)]; rfl
        rw [spec_ok, decide_eq_false (not_ne_iff.2 this)]
    refine spec_bind (Word.size_of_bool u) fun i10 e10 => ?_
    have : i10.val ≤ 1 := by rw [e10]; split <;> omega
    step as ⟨i11, e11⟩
    have la : (nats a.val).length = 64 := by rw [nats_length]; exact a.property
    have ea : nats a4.val = (nats a.val).set n.val i.val := by rw [ea4, Array.set_val_eq, nats, List.map_set, v7, v8]; rfl
    refine ⟨_, rfl, ?_, ?_, fun j hj => ?_⟩
    · dsimp only; rw [support_succ, e11, e10, eu, h1]; by_cases d : co z i.val = 0 <;> simp [d]
    · dsimp only; rw [support_succ, e11, e10, eu, ea, ← h2]
      by_cases d : co z i.val = 0
      · simp [d, List.take_set_of_le]
      · simp only [d, ne_eq, not_false_eq_true, decide_true, if_true]
        rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega)]; rfl
    · dsimp only
      rw [ea3, set_get _ _ _ _ (show i6.val < 512 by omega), set_get _ _ _ _ (show i6.val < 512 by omega), ea2,
        set_get _ _ _ _ (show i3.val < 512 by omega), set_get _ _ _ _ (show i3.val < 512 by omega), if_neg (by omega),
        if_neg (show ¬ 511 - j = i3.val by omega)]
      by_cases d : j = i.val
      · rw [if_pos (by omega), if_pos (by omega), e5, v4, e2, hc _ hi, d]; simp
      · rw [if_neg (by omega), if_neg (by omega)]; exact h3 j (by omega)
  · rintro it it' ⟨n, a, b⟩ e hs
    simp only [spectrum.Sparse.of_signs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro ⟨n, a, b⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    refine (spec_ok _).2 ⟨hz, ⟨hz.1, by rw [← support_length hz le_rfl, h1]⟩, h2, fun y hy => ?_⟩
    split
    · have := (h3 (255 - y) (by omega)).1; rwa [show 255 - (255 - y) = y by omega] at this
    · have := (h3 (511 - y) (by omega)).2; rwa [show 511 - (511 - y) = y by omega] at this

theorem IsBall.word {c z} (hc : IsBall c z) {i} (hi : i < 256) : ((c.val[i]!).val : ℤ) = co z i % q := by
  have e := congrArg (·[i]) hc.2.1
  simp only [Mldsa.rq, toRq, Vector.getElem_ofFn, Vector.getElem_map] at e
  rw [co_eq z hi, ← ZMod.val_intCast, ← e, ZMod.val_natCast, Nat.mod_eq_of_lt (hc.1 i hi)]
theorem of_spec {c z} (hc : IsBall c z) : spectrum.Sparse.of c ⦃ (IsSparse · z) ⦄ := by
  unfold spectrum.Sparse.of spectrum.Sparse.of_loop
  refine spec_bind (fill_loop _ (fun i (v : I16) => v.val = co z i) _ _ _ (by simp) (by simp) ?_ ?_) fun s hs =>
    of_signs_spec s hc.2.2 fun i hi => hs.1 i (by simp) hi
  · intro i it it' o _ hi e _ _
    have hi : i.val < 256 := hi
    have hq : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
    have w := hc.word hi
    simp only [spectrum.Sparse.of_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec c i hi) fun i1 e1 => spec_bind (Word.i16_of_bool _) fun i2 e2 => ?_
    refine spec_bind (read_spec c i hi) fun i3 e3 => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (Word.i16_of_bool _) fun i5 e5 => ?_
    rw [← e1] at w e3
    subst e3
    simp only [decide_eq_true_eq, UScalar.eq_equiv, e4, hq] at e2 e5
    have r : i2.val - i5.val = co z i.val := by
      rw [e2, e5]; simp only [q] at w
      rcases hc.2.2.1 i hi with d | d | d <;> rw [d] at w ⊢ <;> split_ifs <;> scalar_tac
    have := hc.2.2.le hi
    rw [← r, abs_le] at this
    step as ⟨i6, e6⟩
    step as ⟨a, ea⟩
    exact ⟨i6, by rw [e6, r], by rw [ea]⟩
  · intro it it' o e
    simp only [spectrum.Sparse.of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

/-! ## Reads -/
variable {s : spectrum.Sparse} {z : R}
theorem IsSparse.place (h : IsSparse s z) {n} (hn : n < s.len.val) :
    (s.at.val[n]!).val = (support z 256)[n]! ∧ (support z 256)[n]! < 256 ∧ co z (support z 256)[n]! ≠ 0 := by
  have l := h.support_all
  have := h.len_le
  have la : s.at.val.length = 64 := s.at.property
  have m : (support z 256)[n]! ∈ support z 256 := by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _
  refine ⟨?_, by simpa [support] using (List.mem_filter.1 m).1, by simpa using (List.mem_filter.1 m).2⟩
  rw [support, ← h.places, getElem!_pos s.at.val _ (by omega), getElem!_pos _ _ (by simp; omega)]
  simp [nats]
theorem IsSparse.window (h : IsSparse s z) {i j} (hi : i < 256) (hj : j < 256) : (s.back.val[255 - i + j]!).val = turn z i j := by
  rw [h.back _ (by omega), turn]
  by_cases c : j ≤ i
  · rw [if_pos (by omega), if_pos c, show 255 - (255 - i + j) = i - j by omega]
  · rw [if_neg (by omega), if_neg c, show 511 - (255 - i + j) = 256 + i - j by omega]
/-- A window of n words of back from place a on. -/
theorem window_spec (b : Array I16 512#usize) (a e : Usize) (h : a.val ≤ e.val ∧ e.val ≤ 512) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice I16)) b { start := a, «end» := e }
    ⦃ r => r.length = e.val - a.val ∧ ∀ j < e.val - a.val, r.val[j]! = b.val[a.val + j]! ⦄ := by
  have lb : b.val.length = 512 := b.property
  step as ⟨r, h1, h2⟩
  refine ⟨by scalar_tac, fun j hj => ?_⟩
  rw [h1]; simp_lists
theorem row_spec {s z} (h : IsSparse s z) (i : U8) : spectrum.Sparse.row s i ⦃ r => IntsAre' 256 r.val (turn z i.val) ⦄ := by
  unfold spectrum.Sparse.row
  have hi : i.val < 256 := by scalar_tac
  refine spec_bind (Word.of_u8 i) fun i1 e1 => ?_
  step as ⟨a, ea⟩
  step as ⟨e, ee⟩
  refine spec_mono (window_spec _ a e (by omega)) fun r hr => intsAre_iff.2 ⟨by have := hr.1; scalar_tac, fun j hj => ?_⟩
  rw [hr.2 j (by omega), ea, e1, h.window hi hj]
theorem sign_at_spec (h : IsSparse s z) (a : Usize) (ha : a.val < s.len.val) :
    spectrum.Sparse.sign s a ⦃ r => r.val = co z (support z 256)[a.val]! ⦄ := by
  unfold spectrum.Sparse.sign
  obtain ⟨p1, p2, -⟩ := h.place ha
  have := h.len_le
  refine spec_bind (read_spec _ a (show _ < 64 by omega)) fun i ei => spec_bind (Word.of_u8 i) fun i1 e1 => ?_
  rw [ei, p1] at e1
  step as ⟨i2, e2⟩
  refine spec_mono (read_spec _ i2 (show _ < 512 by omega)) fun r er => ?_
  have := h.window p2 (j := 0) (by norm_num)
  rw [turn, if_pos (Nat.zero_le _), Nat.add_zero, Nat.sub_zero] at this
  rw [er, e2, e1, this]

/-! ## The autocorrelation -/
theorem auto_turn_spec (sum : Array I16 128#usize) (sign : I16) (w : Slice I16) (hw : w.length = 128)
    (hs : ∀ j < 128, |(sum.val[j]!).val| ≤ 59 ∧ |(w.val[j]!).val| ≤ 1) (h1 : |sign.val| ≤ 1) :
    spectrum.Sparse.auto_loop0_loop0 { start := 0#usize, «end» := spectrum.ROOTS } sum sign w
    ⦃ r => ∀ j < 128, (r.val[j]!).val = (sum.val[j]!).val + (w.val[j]!).val * sign.val ⦄ := by
  unfold spectrum.Sparse.auto_loop0_loop0
  rw [roots_eq]
  refine spec_mono (fill_loop _ (fun j (v : I16) => v.val = (sum.val[j]!).val + (w.val[j]!).val * sign.val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr j hj => hr.1 j (by simp) hj
  · intro j it it' o _ hj e _ rest
    have hj : j.val < 128 := hj
    simp only [spectrum.Sparse.auto_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (read_spec o j hj) fun i ei => ?_
    rw [rest j.val (.inr le_rfl)] at ei
    step as ⟨i1, e1⟩
    rw [← getElem!_pos] at e1
    obtain ⟨b1, b2⟩ := hs j hj
    rw [← ei] at b1; rw [← e1] at b2
    have b3 : |i1.val * sign.val| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg i1.val, abs_nonneg sign.val]
    refine spec_bind (Word.mul16 i1 sign (by omega)) fun i2 e2 => ?_
    refine spec_bind (Word.add16 i i2 (by have := abs_add_le i.val i2.val; rw [← e2] at b3; omega)) fun i3 e3 => ?_
    step as ⟨a, ea⟩
    exact ⟨i3, by rw [e3, e2, ei, e1], by rw [ea]⟩
  · intro it it' o e
    simp only [spectrum.Sparse.auto_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem sparse_auto_spec {s z} (h : IsSparse s z) : spectrum.Sparse.auto s ⦃ a => IntsAre' 128 a.val (auto z) ⦄ := by
  unfold spectrum.Sparse.auto spectrum.Sparse.auto_loop0 spectrum.Sparse.auto_loop1
  let I (k : ℕ) (v : Array I16 128#usize) : Prop := ∀ j < 128, |(v.val[j]!).val| ≤ (k : ℤ) ∧
    (v.val[j]!).val = ∑ n ∈ range k, co z (support z 256)[n]! * turn z (support z 256)[n]! j
  refine spec_bind (index_loop _ I (I s.len.val) _ _ _ (by simp) (fun j hj => by rw [Word.repeat_at 128#usize _ hj]; simp) ?_ ?_) fun v hv => ?_
  · intro n it it' v hn e hv
    have hn : n.val < s.len.val := hn
    have := h.len_le
    obtain ⟨p1, p2, -⟩ := h.place hn
    simp only [spectrum.Sparse.auto_loop0.body, e, bind_tc_ok]
    refine spec_bind (read_spec _ n (show _ < 64 by omega)) fun i1 e1 => spec_bind (Word.of_u8 i1) fun i2 e2 => ?_
    rw [e1, p1] at e2
    step as ⟨a, ea⟩
    refine spec_bind (sign_at_spec h n hn) fun sg es => ?_
    have hr : spectrum.ROOTS.val = 128 := by rw [roots_eq]; rfl
    step as ⟨i3, e3⟩
    refine spec_bind (window_spec _ a i3 (by omega)) fun w hw => ?_
    have ew (j : ℕ) (hj : j < 128) : (w.val[j]!).val = turn z (support z 256)[n.val]! j := by
      rw [hw.2 j (by omega), ea, e2, h.window p2 (by omega)]
    refine spec_bind (auto_turn_spec v sg w (by have := hw.1; omega) (fun j hj => ⟨(hv j hj).1.trans (by omega), by
      rw [ew j hj]; exact turn_le h.ball p2 (by omega)⟩) (by rw [es]; exact h.ball.le p2)) fun r hr => (spec_ok _).2 ⟨r, rfl, fun j hj => ?_⟩
    have b1 := turn_le h.ball p2 (show j < 256 by omega)
    have b2 := h.ball.le p2
    rw [hr j hj, sum_range_succ, ← (hv j hj).2, ew j hj, es, mul_comm]
    refine ⟨(abs_add_le _ _).trans ?_, rfl⟩
    have := (hv j hj).1
    rw [abs_mul]; push_cast
    nlinarith [abs_nonneg (turn z (support z 256)[n.val]! j), abs_nonneg (co z (support z 256)[n.val]!)]
  · intro it it' v e hv
    simp only [spectrum.Sparse.auto_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  rw [roots_eq]
  refine spec_mono (fill_loop _ (fun j (u : I32) => u.val = (v.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr =>
    intsAre_iff.2 ⟨r.property, fun j hj => ?_⟩
  · intro j it it' o _ hj e _ _
    simp only [spectrum.Sparse.auto_loop1.body, e, bind_tc_ok]
    refine spec_bind (read_spec v j hj) fun i ei => spec_bind (Word.of_i16 i) fun i1 e1 => ?_
    have hj : j.val < 128 := hj
    step as ⟨a, ea⟩
    exact ⟨i1, by rw [e1, ei], by rw [ea]⟩
  · intro it it' o e
    simp only [spectrum.Sparse.auto_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hr.1 j (by simp) hj, (hv j hj).2, ← h.support_all, sum_places _ fun a => co z a * turn z a j, support_sum]; rfl
end Refine.RimeEarned
