import Refine.SeedEngine.Proof.Program.CutLists
import Refine.SeedEngine.Proof.Program.Basic
/-! # The code that cuts rounds into parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Spread (lightest arc MayHide pickOn pickStep Filed Parted partCount setOf mark)

namespace Cuts
theorem range_eq {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : ℕ → σ) (out : β) (a b : Usize) (s : σ)
    (hab : a.val ≤ b.val) (h0 : s = f a.val)
    (hs : ∀ (i : Usize) it it', a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      body (it, f i.val) = ok (.cont (it', f (i.val + 1))))
    (hd : ∀ it it', nextOf it = ok (none, it') → body (it, f b.val) = ok (.done out)) : loop body (⟨a, b⟩, s) = ok out := by
  refine eq_ok (index_loop body (fun k x => a.val ≤ k ∧ x = f k) _ a b s hab ⟨le_rfl, h0⟩ ?_ ?_)
  · rintro i it it' _ hi e ⟨h, rfl⟩
    exact of_eq (hs i it it' h hi e) ⟨_, rfl, by omega, rfl⟩
  · rintro it it' _ e ⟨-, rfl⟩
    exact of_eq (hd it it' e) ⟨_, rfl, rfl⟩
theorem mem_at {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem empty_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  unfold alloc.vec.Vec.is_empty; cases v.val <;> simp
theorem deref_vec {α : Type} {l : List α} (h : l.length < 2 ^ 32) : (alloc.vec.Vec.deref (vec l)).val = l := by
  rw [← vec_val h]; simp [alloc.vec.Vec.deref]
theorem at_word {l : List ℕ} {i : ℕ} (h : i < l.length) : (l.map word)[i]! = word l[i]! := by simp [h]
theorem lightest_eq (W : Words64) {l : List ℕ} (h0 : 0 < l.length) (hl : l.length < 2 ^ 32) (hb : ∀ b ∈ l, b < 2 ^ 64) (s : Slice Usize)
    (hs : s.val = l.map word) : parts.lightest s = ok (word (lightest l)) := by
  have ls : s.len.val = l.length := by simp [hs]
  unfold parts.lightest parts.lightest_loop
  refine range_eq _ (fun k => word ((List.range' 1 (k - 1)).foldl (fun k i => if l[i]! < l[k]! then i else k) 0)) _ _ _ _
    (by rw [ls]; exact h0) (word_eq rfl) ?_ ?_
  · intro i it it' h1 hi e
    have h1 : 1 ≤ i.val := h1
    rw [ls] at hi
    have lt := Spread.fold_lt l (List.range' 1 (i.val - 1)) (fun j hj => by have := List.mem_range'_1.1 hj; omega) 0 h0
    rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.range'_concat, List.foldl_append, show 1 + 1 * (i.val - 1) = i.val by omega]
    generalize (List.range' 1 (i.val - 1)).foldl (fun k i => if l[i]! < l[k]! then i else k) 0 = k at *
    have kv : (word k).val = k := word_val (by omega)
    simp only [parts.lightest_loop.body, e, bind_tc_ok, unc, sidx s i (by simp [hs, hi]), sidx s (word k) (by simp [hs, kv, lt]), hs, kv,
      at_word hi, at_word lt, UScalar.lt_equiv, word_wide W (hb _ (mem_at hi)), word_wide W (hb _ (mem_at lt)), List.foldl_cons, List.foldl_nil]
    split <;> simp
  · intro it it' e
    simp only [parts.lightest_loop.body, e, bind_tc_ok, unc, ls, lightest]
theorem arc_eq (W : Words64) {U : ℕ} (h0 : 0 < (listed U).length) (s : Slice Usize) (hs : s.val = (listed U).map word) (first d : Usize)
    (hb : first.val + d.val < 2 ^ 64) : parts.arc s first d = ok (set (arc (listed U) first.val d.val)) := by
  have ls : s.len.val = (listed U).length := by simp [hs]
  have le := listed_le U
  unfold parts.arc parts.arc_loop
  refine range_eq _ (fun k => set (arc (listed U) first.val k)) _ _ _ _ (by simp) (set_eq rfl) ?_ ?_
  · intro i it it' _ hi e
    have lt := Nat.mod_lt (first.val + i.val) h0
    have j32 := (mem_listed.1 (Spread.at_mem h0 (first.val + i.val))).1
    have x : (1#u32 <<< word (listed U)[(first.val + i.val) % (listed U).length]! : Result U32) =
        ok (set (2 ^ (listed U)[(first.val + i.val) % (listed U).length]!)) := by
      have := shl_eq (word (listed U)[(first.val + i.val) % (listed U).length]!)
      rwa [one, word_val (by omega), Nat.mod_eq_of_lt j32] at this
    have kv : (word ((first.val + i.val) % (listed U).length)).val = _ := word_val (by omega)
    simp only [parts.arc_loop.body, e, bind_tc_ok, unc, add_wide W first i (by omega), rem_eq _ s.len (by omega),
      word_wide W (show first.val + i.val < 2 ^ 64 by omega), ls, sidx s _ (by rw [kv]; simpa [hs] using lt), kv, hs, at_word lt, x, lift]
    refine congrArg (fun y => ok (ControlFlow.cont (it', y))) (set_eq ?_)
    rw [UScalar.val_or, set_val (Spread.arc_lt h0 ..), set_val (Nat.pow_lt_pow_right (by norm_num) j32), Spread.arc_succ]
  · intro it it' e
    simp only [parts.arc_loop.body, e, bind_tc_ok, unc]
theorem mayHide_eq {c : Program} (h : Filed c.plan) (p : Usize) (hp : p.val < c.plan.steps.val.length) :
    parts.Program.may_hide c p = ok (decide (MayHide c.plan p.val)) := by
  have o := (h.steps.2 _ (mem_at hp)).2
  have k (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Kept = ok (decide (a = .Kept)) := by
    cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant]
  unfold parts.Program.may_hide MayHide step
  simp only [idx _ _ hp, bind_tc_ok, k, ringEq_eq, empty_eq]
  generalize c.plan.steps.val[p.val]! = s at *
  rcases Option.eq_none_or_eq_some s.out with e | ⟨w, e⟩
  · by_cases a : s.kind = .Kept <;> by_cases b : s.ring = .Bit <;> by_cases r : s.read = true <;> simp [a, b, r, e]
  · simp only [e, idx _ _ (o w e), bind_tc_ok]
    by_cases a : s.kind = .Kept <;> by_cases b : s.ring = .Bit <;> by_cases r : s.read = true <;> by_cases d : s.also.val = [] <;>
      by_cases g : s.form.isSome = true <;> simp [a, b, r, d, g, node, -List.getElem!_eq_getElem?_getD]
/-- The picks as the code holds them. -/
def held (l : List (ℕ × ℕ)) : List (Usize × Usize) := l.map fun y => (word y.1, word y.2)
theorem picked_eq (W : Words64) {c : Program} (h : Filed c.plan) (r : Usize) (h1 : 1 ≤ r.val) (h2 : r.val ≤ rounds c.plan) :
    parts.Program.picked c r (word (partCount c.plan)) = ok (vec ((pickOn c.plan (partCount c.plan) (places c.plan r.val)).1.map word),
      vec (held (pickOn c.plan (partCount c.plan) (places c.plan r.val)).2)) := by
  obtain ⟨c1, c2, -, -⟩ := h.count
  have s1 := h.steps.1
  have pl := h.places r.val h1 h2
  have lt : ∀ p ∈ places c.plan r.val, p < c.plan.steps.val.length := fun p hp => by
    rw [pl] at hp; exact List.mem_range.1 (List.mem_filter.1 hp).1
  have ll : (places c.plan r.val).length ≤ c.plan.steps.val.length := by rw [pl]; exact (List.length_filter_le ..).trans (by simp)
  obtain ⟨v, e0, hv⟩ := spec_imp_exists (fromElem_spec core.clone.CloneUsize 0#usize rfl (word (partCount c.plan)))
  have r1 : r - 1#usize = ok (word (r.val - 1)) := sub_eq _ _ h1
  have rv : (word (r.val - 1)).val = r.val - 1 := word_wide W (by have := umax W; scalar_tac)
  have r2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Usize)) c.plan.rounds (word (r.val - 1)) =
      ok c.plan.rounds.val[r.val - 1]! := by rw [idx _ _ (by rw [rv]; unfold rounds at h2; omega), rv]
  have lr : (c.plan.rounds.val[r.val - 1]!).len.val = (places c.plan r.val).length := by simp [places, nats]
  unfold parts.Program.picked parts.Program.picked_loop
  simp only [e0, r1, r2, bind_tc_ok]
  refine range_eq _ (fun k => (vec ((pickOn c.plan (partCount c.plan) ((places c.plan r.val).take k)).1.map word),
    vec (held (pickOn c.plan (partCount c.plan) ((places c.plan r.val).take k)).2))) _ _ _ _ (by simp)
    (Prod.ext (vec_eq (by rw [hv, word_val (by omega)]; simp [pickOn]; exact .inr (word_eq rfl))) (by simp [pickOn, held, new_eq])) ?_ ?_
  · intro i it it' _ hi e
    rw [lr] at hi
    have hi' : i.val < (c.plan.rounds.val[r.val - 1]!).val.length := by simpa [places, nats] using hi
    obtain ⟨a, ea, av⟩ : ∃ a : Usize, (c.plan.rounds.val[r.val - 1]!).val[i.val]! = a ∧ a.val = (places c.plan r.val)[i.val] :=
      ⟨_, rfl, by rw [getElem!_pos (c.plan.rounds.val[r.val - 1]!).val _ hi']; simp only [places, nats, List.getElem_map]⟩
    have ha : a.val < c.plan.steps.val.length := av ▸ lt _ (List.getElem_mem hi)
    obtain ⟨f1, f2, -, f4⟩ := Spread.pickOn_facts c.plan (count := partCount c.plan) (by omega) ((places c.plan r.val).take i.val) _
      (h.picks fun p hp => lt p (List.mem_of_mem_take hp))
    have f2 := f2.length_le
    rw [List.take_succ_eq_append_getElem hi, Spread.pickOn_snoc, ← av, pickStep]
    simp only [List.length_map, List.length_take] at f2 f4
    generalize pickOn c.plan (partCount c.plan) ((places c.plan r.val).take i.val) = x at *
    have bb : ∀ b ∈ x.1, b ≤ 2 ^ 32 * 2 ^ 30 := fun b hb => (f4 b hb).trans (Nat.mul_le_mul_right _ (by omega))
    have lg := Spread.lightest_lt (l := x.1) (by omega)
    have e1 := lightest_eq W (l := x.1) (by omega) (by omega) (fun b hb => by have := bb b hb; omega) _
      (deref_vec (l := x.1.map word) (by simp; omega))
    simp only [parts.Program.picked_loop.body, e, bind_tc_ok, unc, r1, r2, idx _ i hi', ea, e1, mayHide_eq h a ha, decide_eq_true_eq]
    split <;> rename_i m
    swap
    · rfl
    have sz := h.picks (l := [a.val]) (by simpa using ha) a.val (by simp) m
    have e2 : Step.size c.plan.steps.val[a.val]! = ok (word (size (step c.plan a.val))) := by
      have := (h.steps.2 _ (mem_at ha)).1
      unfold Step.size size
      rw [show (c.plan.steps.val[a.val]!).kind = .Kept from m.1, m.1]
      exact eq_ok (spec_mono (ringBytes_spec W _ _ (show Batch.RingOk (step c.plan a.val).ring from m.2.1 ▸ .inl (.inl rfl)) (by omega)) fun _ y => word_eq y)
    have kv : (word (lightest x.1)).val = lightest x.1 := word_val (by omega)
    have vv : (vec (x.1.map word)).val = _ := vec_val (by simp; omega)
    have vp : (vec (held x.2)).val = _ := vec_val (by simp [held]; omega)
    have b1 := bb _ (mem_at lg)
    have w1 : (word x.1[lightest x.1]!).val = _ := word_wide W (by omega)
    have w2 : (word (size (step c.plan a.val))).val = _ := word_val (by omega)
    rw [idx _ _ ha, bind_tc_ok, e2, bind_tc_ok, idxMut _ _ (by rw [vv, kv]; simpa using lg), bind_tc_ok, vv, kv, at_word lg]
    simp only [unc]
    rw [add_wide W _ _ (by omega), bind_tc_ok, push_eq _ _ (by rw [vp]; simp [held]; omega), bind_tc_ok, w1, w2, snoc, vp]
    simp [held, List.map_set, -List.getElem!_eq_getElem?_getD]
  · intro it it' e
    simp only [parts.Program.picked_loop.body, e, bind_tc_ok, unc, lr, List.take_length]
theorem marks_eq (W : Words64) {P : Plan} (h : Filed P) (r : Usize) (hr : r.val < 2 ^ 32) (ys : List (ℕ × ℕ)) (hl : ys.length < 2 ^ 32)
    (hy : ∀ y ∈ ys, y.1 < P.steps.val.length ∧ y.2 < partCount P) (used : Usize) (hu : used.val ≤ ys.length) :
    parts.Program.cut_round_loop ⟨0#usize, used⟩ P.terms.f P.steps r (vec ((listed (preparers P)).map word)) (word (partCount P)) (vec (held ys)) =
      ok (vec ((ys.take used.val).foldl (mark fun k => set (setOf P r.val k)) P.steps.val)) := by
  obtain ⟨c1, c2, c3, c4⟩ := h.count
  have s1 := h.steps.1
  have le := listed_le (preparers P)
  have f : P.terms.f.val ≤ 31 := by have := h.terms.2.1; have := h.terms.2.2.1; omega
  unfold parts.Program.cut_round_loop
  refine range_eq _ (fun k => vec ((ys.take k).foldl (mark fun k => set (setOf P r.val k)) P.steps.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < ys.length := by omega
    obtain ⟨y1, y2⟩ := hy _ (List.getElem_mem hi)
    have vp : (vec (held ys)).val = _ := vec_val (by simpa [held] using hl)
    have e1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × Usize)) (vec (held ys)) i = ok (word ys[i.val].1, word ys[i.val].2) := by
      rw [idx _ _ (by rw [vp]; simpa [held] using hi), vp]; simp [held, hi]
    have ml := Spread.marks_length (fun k => set (setOf P r.val k)) (ys.take i.val) P.steps.val
    rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (ys.take i.val).foldl (mark fun k => set (setOf P r.val k)) P.steps.val = M at *
    generalize ys[i.val] = y at *
    have a1 : (word y.1).val = y.1 := word_val (by omega)
    have a2 : (word y.2).val = y.2 := word_val (by omega)
    have a3 : (word (partCount P)).val = partCount P := word_val (by omega)
    have m1 : r.val * partCount P ≤ 2 ^ 32 * 32 := Nat.mul_le_mul hr.le c2
    have m2 : (r.val * partCount P + y.2) * P.terms.f.val ≤ (2 ^ 32 * 32 + 32) * 31 := Nat.mul_le_mul (by omega) f
    have a4 : (word (r.val * partCount P)).val = _ := word_wide W (by omega)
    have a5 : (word (r.val * partCount P + y.2)).val = _ := word_wide W (by omega)
    have a6 : (word ((r.val * partCount P + y.2) * P.terms.f.val)).val = _ := word_wide W (by omega)
    have v1 : (vec M).val = M := vec_val (by omega)
    have v2 (s : Step) : (vec (M.set y.1 s)).val = M.set y.1 s := vec_val (by simp; omega)
    simp only [parts.Program.cut_round_loop.body, e, bind_tc_ok, unc, e1, mul_wide W r (word (partCount P)) (by rw [a3]; omega), a3,
      add_wide W (word (r.val * partCount P)) (word y.2) (by omega), a2, a4, mul_wide W (word (r.val * partCount P + y.2)) P.terms.f (by rw [a5]; omega), a5,
      arc_eq W c4 _ (deref_vec (by simp; omega)) (word ((r.val * partCount P + y.2) * P.terms.f.val)) P.terms.f (by omega), a6,
      idxMut (vec M) (word y.1) (by rw [v1]; omega), v1, a1]
    rw [idxMut _ _ (by rw [v2, a1]; simp; omega), bind_tc_ok, v2, a1, getElem!_pos (M.set _ _) y.1 (by simp; omega), List.getElem_set_self]
    simp only [unc, List.set_set]
    rfl
  · intro it it' e
    simp only [parts.Program.cut_round_loop.body, e, bind_tc_ok, unc]
theorem cutRound_eq (W : Words64) {c : Program} (h : Filed c.plan) (r : Usize) (h1 : 1 ≤ r.val) (h2 : r.val ≤ c.plan.weighed.val) :
    parts.Program.cut_round c r = ok (Spread.cutRound c r.val) := by
  obtain ⟨c1, c2, -, -⟩ := h.count
  have s1 := h.steps.1
  have w := h.weighed
  have le := listed_le (preparers c.plan)
  have pl := h.places r.val h1 (by omega)
  have lt : ∀ p ∈ places c.plan r.val, p < c.plan.steps.val.length := fun p hp => by
    rw [pl] at hp; exact List.mem_range.1 (List.mem_filter.1 hp).1
  have ll : (places c.plan r.val).length ≤ c.plan.steps.val.length := by rw [pl]; exact (List.length_filter_le ..).trans (by simp)
  have em : program.members c.plan.parties.preparers = ok (vec ((listed (preparers c.plan)).map word)) := by
    obtain ⟨v, e, hv⟩ := spec_imp_exists (members_spec c.plan.parties.preparers)
    rw [e]
    refine congrArg ok (vec_eq ?_)
    rw [preparers, ← hv, nats, List.map_map]; simp [Function.comp_def]
  have ed : (vec ((listed (preparers c.plan)).map word)).len / c.plan.terms.f = ok (word (partCount c.plan)) := by
    rw [div_eq _ _ h.terms.1]; simp [vec_val (l := (listed (preparers c.plan)).map word) (by simp; omega), partCount]
  obtain ⟨f1, f2, f3, f4⟩ := Spread.pickOn_facts c.plan (count := partCount c.plan) (by omega) (places c.plan r.val) _ (h.picks lt)
  have f5 := f2.length_le
  rw [List.length_map] at f5
  unfold parts.Program.cut_round
  rw [Spread.cutRound_eq']
  simp only [em, ed, bind_tc_ok, picked_eq W h r h1 (by omega), unc]
  generalize pickOn c.plan (partCount c.plan) (places c.plan r.val) = x at *
  have bb : ∀ b ∈ x.1, b < 2 ^ 64 := fun b hb => ((f4 b hb).trans (Nat.mul_le_mul_right _ (show _ ≤ 2 ^ 32 by omega))).trans_lt (by norm_num)
  have lg := Spread.lightest_lt (l := x.1) (by omega)
  have kv : (word (lightest x.1)).val = lightest x.1 := word_val (by omega)
  have vv : (vec (x.1.map word)).val = _ := vec_val (by simp; omega)
  have lp : (vec (held x.2)).len.val = x.2.length := by
    rw [len_eq, vec_val (by simp [held]; omega), word_val (by simp [held]; omega)]; simp [held]
  have mk := marks_eq W h r (by omega) x.2 (by omega) fun y hy => ⟨lt _ (f2.subset (List.mem_map_of_mem (f := (·.1)) hy)), (f3 y hy).2⟩
  rw [lightest_eq W (l := x.1) (by omega) (by omega) bb _ (deref_vec (by simp; omega)), bind_tc_ok, idx _ _ (by rw [vv, kv]; simpa using lg),
    bind_tc_ok, vv, kv, at_word lg]
  have gt : word x.1[lightest x.1]! > 64#usize ↔ 64 < x.1[lightest x.1]! := by
    rw [gt_iff_lt, UScalar.lt_equiv, word_wide W (bb _ (mem_at lg))]; rfl
  by_cases g : 64 < x.1[lightest x.1]!
  · rw [if_pos (gt.2 g), if_pos g, bind_tc_ok, mk _ lp.le, lp, List.take_length, bind_tc_ok]
  · rw [if_neg (mt gt.1 g), if_neg g, bind_tc_ok, mk _ (Nat.zero_le _), bind_tc_ok]
    simp
end Cuts
open Cuts in
/-- cut_rounds on a program whose rounds are filed. -/
theorem cutRounds_eq (W : Words64) {c : Program} (h : Filed c.plan) (w : Usize) (hw : w.val = c.plan.weighed.val) :
    parts.Program.cut_rounds c w = ok (Spread.cutRounds c) := by
  by_cases a : c.hides = false
  · unfold parts.Program.cut_rounds parts.Program.cut_rounds_loop
    rw [Spread.cutRounds, if_neg (by simp [a]), if_neg (by simp [a])]
    simp only [bind_tc_ok, unc]
    refine range_eq _ (fun _ => c) _ _ _ _ le_rfl (by rw [← a]) (fun i _ _ _ hi => absurd hi (by simp)) fun it it' e => ?_
    simp only [parts.Program.cut_rounds_loop.body, e, bind_tc_ok, unc]
  have a : c.hides = true := by simpa using a
  have b := h.weighed
  unfold parts.Program.cut_rounds parts.Program.cut_rounds_loop
  rw [Spread.cutRounds, if_pos a, if_pos a]
  simp only [bind_tc_ok, unc]
  refine range_eq _ (fun k => (List.range' 1 k).foldl Spread.cutRound c) _ _ _ _ (by simp) (by rw [← a]; rfl) ?_ ?_
  · intro i it it' _ hi e
    have k := (Spread.cuts_parted h i.val (by omega)).1
    have v : (word (i.val + 1)).val = i.val + 1 := word_val (by omega)
    have x : i + 1#usize = ok (word (i.val + 1)) := add_eq _ _ (by show i.val + 1 < _; omega)
    simp only [parts.Program.cut_rounds_loop.body, e, bind_tc_ok, unc, x]
    rw [cutRound_eq W (h.parted k) _ (by omega) (by rw [k.rest, v]; show _ ≤ c.plan.weighed.val; omega), bind_tc_ok, v, List.range'_concat,
      List.foldl_append, show 1 + 1 * i.val = i.val + 1 by omega]
    rfl
  · intro it it' e
    simp only [parts.Program.cut_rounds_loop.body, e, bind_tc_ok, unc, hw]

end Refine.SeedEngine.Batch.Build.Code
