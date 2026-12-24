import Refine.SeedEngine.Proof.Full.Runs.Admits
import Refine.SeedEngine.Proof.Full.Runs.Place
import Refine.SeedEngine.Proof.Full.Runs.Clone
import Refine.SeedEngine.Proof.Full.Finish.LinkTies
/-! # Growth -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val word_eq vec_eq)

/-- The lists of the rounds up to R among the first k places. -/
def lists (P : Plan) (k R : ℕ) : List (alloc.vec.Vec Usize) := (filedTo P k R).map fun l => vec (l.map word)
theorem lists_length (P k R) : (lists P k R).length = R := by simp [lists, filedTo]
theorem lists_of {P : Plan} {k R : ℕ} {v : List (alloc.vec.Vec Usize)} (h : v.map (fun x => nats x.val) = filedTo P k R) : v = lists P k R := by
  rw [lists, ← h, List.map_map]
  conv_lhs => rw [← List.map_id v]
  exact List.map_congr_left fun x _ => vec_eq (by simp [nats, List.map_map, Function.comp_def])
theorem lists_longer {P : Plan} {k R R' : ℕ} (h : R ≤ R') (h1 : ∀ p < k, (step P p).round.val ≤ R) :
    lists P k R' = lists P k R ++ List.replicate (R' - R) (vec []) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [lists, lists, filedTo, filedTo, ← List.range'_append_1, List.map_append, List.map_append, Nat.add_sub_cancel_left]
  congr 1
  rw [List.map_map]
  refine List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have := (List.mem_range'_1.1 hr).1
  rw [Function.comp_apply, List.filter_eq_nil_iff.2 fun p hp => by have := h1 p (List.mem_range.1 hp); simp; omega]
  rfl
theorem lists_succ {P : Plan} {k R : ℕ} (h0 : 0 < (step P k).round.val) (h1 : (step P k).round.val ≤ R) (hk : k < 2 ^ 32) :
    (lists P k R).set ((step P k).round.val - 1) (snoc (lists P k R)[(step P k).round.val - 1]! (word k)) = lists P (k + 1) R := by
  have lt : (step P k).round.val - 1 < (lists P k R).length := by rw [lists_length]; omega
  rw [getElem!_pos (lists P k R) _ lt]
  refine List.ext_getElem (by simp [lists_length]) fun r h3 h4 => ?_
  rw [List.getElem_set]
  simp only [lists, filedTo, List.getElem_map, List.getElem_range', List.range_succ, List.filter_append, List.filter_singleton]
  split
  · subst_vars
    rw [snoc, vec_val (by rw [List.length_map]; exact ((List.length_filter_le ..).trans (by simp)).trans_lt hk),
      show decide ((step P k).round.val = 1 + 1 * ((step P k).round.val - 1)) = true by simp; omega]
    simp
  · rw [show decide ((step P k).round.val = 1 + 1 * r) = false by simp; omega]
    simp
theorem file_eq (P : Plan) (g : Usize) {R : ℕ} (hR : R < 2 ^ 32) (hg : g.val ≤ P.steps.val.length) (hl : P.steps.val.length + 1 < 2 ^ 32)
    (h : ∀ s ∈ P.steps.val, 0 < s.round.val ∧ s.round.val ≤ R) :
    runs.file (vec (lists P g.val R)).slice P.steps.deref g = ok (vec (lists P P.steps.val.length R)).slice := by
  have hv (k) : (vec (lists P k R)).slice.val = lists P k R := vec_val (by rw [lists_length]; exact hR)
  unfold runs.file runs.file_loop
  refine range_eq _ (fun k => (vec (lists P k R)).slice) _ _ _ _ (by simpa using hg) rfl ?_ ?_
  · intro i it it' _ h2 e
    have h2 : i.val < P.steps.val.length := by simpa using h2
    obtain ⟨a, b⟩ := h _ (at_mem h2)
    have e1 : (word ((step P i.val).round.val - 1)).val = _ := word_val (by change (step P i.val).round.val ≤ R at b; omega)
    have lt : (word ((step P i.val).round.val - 1)).val < (vec (lists P i.val R)).slice.val.length := by
      rw [e1, hv, lists_length]; change 0 < (step P i.val).round.val at a; change (step P i.val).round.val ≤ R at b; omega
    have short : (lists P i.val R)[(step P i.val).round.val - 1]!.val.length + 1 < 2 ^ 32 := by
      rw [e1, hv] at lt
      rw [getElem!_pos (lists P i.val R) _ lt]
      simp only [lists, filedTo, List.getElem_map]
      have := List.length_filter_le (fun p => decide ((step P p).round.val = (List.range' 1 R)[(step P i.val).round.val - 1]'(by
        simpa [lists_length] using lt))) (List.range i.val)
      rw [List.length_range] at this
      rw [vec_val (by rw [List.length_map]; omega), List.length_map]; omega
    simp only [runs.file_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx P.steps.deref i (by rw [deref_val]; exact h2), deref_val]
    rw [show P.steps.val[i.val]! = step P i.val from rfl, sub_eq (step P i.val).round 1#usize a, bind_tc_ok, show (1#usize).val = 1 from rfl,
      Slice.index_mut_usize, sidx _ _ lt, e1, hv]
    simp only [bind_tc_ok, uncurry_apply_pair, push_eq _ i short]
    refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (Slice.ext _ _ ?_)
    rw [Slice.set_val_eq, e1, hv, hv, ← lists_succ a b (by omega), Build.word_of_val]
  · intro it it' e
    simp only [runs.file_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp

/-- The end of grow on the program d with its regions placed, R rounds and the test A on its places. -/
def growBy (d : Program) (R : ℕ) (A : Prop) : Option Plan × Program :=
  let c := need d (d.plan.run ∧ d.plan.ties.val = [] ∧ d.plan.numbers.val = [] ∧
    (∀ x ∈ d.plan.nodes.val.drop d.growth.nodes.val, (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0) ∧ x.ready.val < 256) ∧ A ∧ R < 256)
  if c.refused then (none, c) else
  let P := { c.plan with rounds := filed c.plan R }
  (some P, { c with
    plan := P, growth.steps := word P.steps.val.length, growth.nodes := word P.nodes.val.length, growth.regions := word P.regions.val.length })
theorem grow_with [Mode] {a b d : Program} (e1 : runs.Program.settle c = ok a) (e2 : runs.Program.place a = ok b) (e3 : Program.unmixed b = ok d)
    (k : Firm d n) {R : ℕ} (hR : R < 2 ^ 32) (e4 : runs.Program.last_round d = ok (word R)) (h1 : d.plan.rounds.val.length ≤ R)
    (h2 : lastRound d.plan ≤ R) (A : Prop)
    (e5 : ∀ p, (need d p).refused = false → R < 256 → runs.Program.admits_all (need d p) (word R) = ok (decide A)) :
    runs.Program.grow c = ok ((growBy d R A).1.elim (.Err .Order) .Ok, (growBy d R A).2) := by
  unfold runs.Program.grow growBy
  have hs := k.small
  have e0 : (word R).val = R := word_val hR
  simp only [e1, e2, e3, e4, empty_eq', need_eq, bind_tc_ok]
  generalize ht : need d (d.plan.run ∧ d.plan.ties.val = [] ∧ d.plan.numbers.val = [] ∧
    (∀ x ∈ d.plan.nodes.val.drop d.growth.nodes.val, (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0) ∧ x.ready.val < 256) ∧ A ∧ R < 256) = t
  rw [need_need]
  split
  · rename_i early
    have r : t.refused = true := by
      simp only [← ht, Build.Code.need_refused, Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, e0] at early ⊢
      exact early.imp_right fun x y => x ⟨⟨⟨y.1, y.2.1⟩, y.2.2.1⟩, y.2.2.2.2.2⟩
    rw [if_pos r]
    subst ht
    exact congrArg (fun x => ok (core.result.Result.Err Abort.Order, x)) (ext' rfl rfl rfl rfl rfl rfl (by simp only [early, r]))
  rename_i late
  have late := Bool.eq_false_iff.2 late
  rw [takesAll_eq (c := need d _) k.grown.2.2.1, bind_tc_ok, e5 _ late (by
      have := ((Build.need_refused ..).1 late).2.2
      rwa [decide_eq_true_eq, UScalar.lt_equiv, e0] at this),
    bind_tc_ok, need_need, need_congr d (q := d.plan.run ∧ d.plan.ties.val = [] ∧ d.plan.numbers.val = [] ∧
    (∀ x ∈ d.plan.nodes.val.drop d.growth.nodes.val, (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0) ∧ x.ready.val < 256) ∧ A ∧ R < 256) (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, UScalar.lt_equiv, e0]
      exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, e, f, d⟩, fun ⟨a, b, c, e, f, d⟩ => ⟨a, b, c, d, e, f⟩⟩), ht]
  have k' : Firm t n := ht ▸ k.need _
  have same : t.plan = d.plan ∧ t.growth = d.growth := ht ▸ ⟨rfl, rfl⟩
  by_cases r : t.refused = true
  · exact (if_pos r).trans (by rw [if_pos r]; rfl)
  refine (if_neg r).trans ?_
  rw [if_neg r]
  have r := Bool.eq_false_iff.2 r
  have all : ∀ s ∈ d.plan.steps.val, 0 < s.round.val ∧ s.round.val ≤ R := fun s hs =>
    ⟨(k'.steps s (same.1 ▸ hs)).2.2.2.1 r, (round_le _ hs).trans h2⟩
  have rs : alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneUsize) d.plan.rounds (word R)
      (alloc.vec.Vec.new Usize) = ok (vec (lists d.plan d.growth.steps.val R)) := by
    refine eq_ok (spec_mono (alloc.vec.Vec.resize_spec _ _ _ _ (cloneWords _)) fun v e => vec_eq ?_)
    rw [e, e0, List.resize, if_pos (Nat.zero_le _), List.take_of_length_le h1, new_eq,
      lists_longer h1 fun p hp => (k.rounds.2.1 p hp).2, ← lists_of k.rounds.2.2]
  have fl := file_eq d.plan d.growth.steps hR k.grown.2.1 (by have := k.steps_le; omega) all
  simp only [same, rs, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, fl, clonePlan, len_eq]
  have fd : filed d.plan R = vec (lists d.plan d.plan.steps.val.length R) := by
    simp [filed, lists, filedTo, List.map_map, Function.comp_def]
  rw [fd]
  rfl
theorem growCall_eq (W : Words64) (h : Firm c n) : runs.Program.grow c = ok ((grow c).1.elim (.Err .Order) .Ok, (grow c).2) := by
  have k := h.settle.place
  have hs := k.small
  have hn := lastRound_le k
  exact grow_with (settle_eq h) (place_eq W h.settle) (unmixed_eq k) k (by omega) (lastRound_eq k) k.latest le_rfl _
    fun p _ _ => (admitsAll_eq (k.need p)).trans (congrArg ok (decide_eq_decide.2 Iff.rfl))

end Refine.SeedEngine.Batch.Full.Code
