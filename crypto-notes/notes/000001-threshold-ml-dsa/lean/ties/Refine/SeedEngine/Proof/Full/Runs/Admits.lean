import Refine.SeedEngine.Proof.Full.Runs.Names
/-! # The rules that grow tests -/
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
open Build (word_val vec_val word_eq most_append most_le le_most most_cons)

theorem kept_eq (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Kept = ok (decide (a = .Kept)) := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant]
theorem open_eq' (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Open = ok (decide (a = .Open)) := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant]
theorem empty_eq' {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  unfold alloc.vec.Vec.is_empty; cases v.val <;> simp
theorem slice_succ {α : Type} [Inhabited α] {l : List α} {g k : ℕ} (h1 : g ≤ k) (h2 : k < l.length) :
    (l.drop g).take (k + 1 - g) = (l.drop g).take (k - g) ++ [l[k]!] := by
  rw [show k + 1 - g = k - g + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega), getElem!_pos l _ h2]
  simp [show g + (k - g) = k by omega]
theorem front_succ {α : Type} [Inhabited α] {l : List α} {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]!] := by
  rw [List.take_succ_eq_append_getElem h, getElem!_pos l _ h]
theorem at_mem {α : Type} [Inhabited α] {l : List α} {k : ℕ} (h : k < l.length) : l[k]! ∈ l := by
  rw [getElem!_pos l _ h]; exact List.getElem_mem h

theorem taken_eq (x : Node) : runs.taken x = ok (decide ((∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0))) := by
  unfold runs.taken
  cases e : x.op <;> simp [UScalar.eq_equiv (x := x.known)]
theorem takesAll_eq (hg : c.growth.nodes.val ≤ c.plan.nodes.val.length) : runs.Program.takes_all c =
    ok (decide (∀ x ∈ c.plan.nodes.val.drop c.growth.nodes.val, (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0) ∧ x.ready.val < 256)) := by
  unfold runs.Program.takes_all runs.Program.takes_all_loop
  refine range_eq _ (fun k => decide (∀ x ∈ (c.plan.nodes.val.drop c.growth.nodes.val).take (k - c.growth.nodes.val),
    (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0) ∧ x.ready.val < 256)) _ _ _ _ (by simpa using hg) (by simp) ?_ ?_
  · intro i it it' h1 h2 e
    have h2 : i.val < c.plan.nodes.val.length := by simpa using h2
    simp only [runs.Program.takes_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i h2, taken_eq, slice_succ h1 h2, List.mem_append,
      List.mem_singleton, or_imp, forall_and, forall_eq, Bool.decide_and]
    ac_rfl
  · intro it it' e
    simp only [runs.Program.takes_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)]

theorem lastRound_le [Mode] (h : Firm c n) : lastRound c.plan ≤ n := most_le fun x hx => by
  rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  · exact (h.steps y hy).1
  · exact h.checks y hy
theorem round_le (P : Plan) {s : Step} (hs : s ∈ P.steps.val) : s.round.val ≤ lastRound P :=
  le_most (List.mem_append_left _ (List.mem_map_of_mem hs))
theorem revealOf_le [Mode] (h : Firm c n) : revealOf c.plan ≤ n := most_le fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  cases e : c.plan.firm with
  | none => simp [tallies, e] at hy
  | some F => exact ((h.extra F e).tallies y (by simpa [tallies, e] using hy)).1
theorem lastRound_any [Mode] (h : Firm c n) (rv : firm.Plan.last_reveal c.plan = ok (word (revealOf c.plan))) :
    runs.Program.last_round c = ok (word (max (lastRound c.plan) (revealOf c.plan))) := by
  have hs := h.small
  have hR := h.rounds.1
  have hv := revealOf_le h
  have hn := lastRound_le h
  have hg := h.grown.2.1
  have sub (l : List ℕ) (hl : ∀ x ∈ l, x ≤ n) : most l ≤ n := most_le hl
  have l0 : runs.Program.last_round_loop0 ⟨0#usize, c.plan.checks.len⟩ c.plan.checks c.plan.rounds.len =
      ok (word (max c.plan.rounds.val.length (most (c.plan.checks.val.map (·.verdict.val))))) := by
    unfold runs.Program.last_round_loop0
    refine range_eq _ (fun k => word (max c.plan.rounds.val.length (most ((c.plan.checks.val.take k).map (·.verdict.val))))) _ _ _ _ (by simp)
      (by simp [len_eq]) ?_ ?_
    · intro i it it' _ h2 e
      have h2 : i.val < c.plan.checks.val.length := by simpa using h2
      have := sub ((c.plan.checks.val.take i.val).map (·.verdict.val)) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.checks y (List.mem_of_mem_take hy)
      simp only [runs.Program.last_round_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i h2, larger_eq]
      rw [word_val (by omega), front_succ h2, List.map_append, most_append, max_assoc]
      simp [most]
    · intro it it' e
      simp only [runs.Program.last_round_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [List.take_of_length_le (by simp)]
  have b0 := sub (c.plan.checks.val.map (·.verdict.val)) fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.checks y hy
  unfold runs.Program.last_round runs.Program.last_round_loop1
  simp only [l0, bind_tc_ok, rv]
  refine Eq.trans (congrArg (· >>= _) (?_ : _ = ok (word (max c.plan.rounds.val.length (lastRound c.plan)))))
    (by rw [bind_tc_ok, larger_eq, word_val (by omega), word_val (by omega)]; congr 2; omega)
  refine range_eq _ (fun k => word (max (max c.plan.rounds.val.length (most (c.plan.checks.val.map (·.verdict.val))))
    (most (((c.plan.steps.val.drop c.growth.steps.val).take (k - c.growth.steps.val)).map (·.round.val))))) _ _ _ _ (by simpa using hg)
    (by simp) ?_ ?_
  · intro i it it' h1 h2 e
    have h2 : i.val < c.plan.steps.val.length := by simpa using h2
    have := sub (((c.plan.steps.val.drop c.growth.steps.val).take (i.val - c.growth.steps.val)).map (·.round.val)) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (h.steps y (List.mem_of_mem_drop (List.mem_of_mem_take hy))).1
    simp only [runs.Program.last_round_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i h2, larger_eq]
    rw [word_val (by omega), slice_succ h1 h2, List.map_append, most_append, max_assoc]
    simp [most]
  · intro it it' e
    simp only [runs.Program.last_round_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)]
    have old : most ((c.plan.steps.val.take c.growth.steps.val).map (·.round.val)) ≤ c.plan.rounds.val.length := most_le fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
      have hp' : p < c.growth.steps.val := by simp at hp; omega
      have := (h.rounds.2.1 p hp').2
      rwa [step, getElem!_pos c.plan.steps.val p (by omega), ← List.getElem_take (h := hp)] at this
    have split : lastRound c.plan = max (max (most ((c.plan.steps.val.take c.growth.steps.val).map (·.round.val)))
        (most ((c.plan.steps.val.drop c.growth.steps.val).map (·.round.val)))) (most (c.plan.checks.val.map (·.verdict.val))) := by
      rw [lastRound, most_append, ← most_append (List.map _ (List.take _ _)), ← List.map_append, List.take_append_drop]
    exact congrArg (fun x => ok (ControlFlow.done (word x))) (by omega)
theorem lastRound_eq (h : Firm c n) : runs.Program.last_round c = ok (word (lastRound c.plan)) := by
  have z : revealOf c.plan = 0 := by simp [revealOf, tallies, h.plain]
  have rv : firm.Plan.last_reveal c.plan = ok 0#usize := by
    unfold firm.Plan.last_reveal firm.Plan.tallies firm.Plan.last_reveal_loop
    simp only [h.plain, bind_tc_ok, Shared0Slice.Insts.CoreDefaultDefault.default]
    exact range_eq _ (fun _ => 0#usize) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by simp at hi) fun it it' e => by
      simp only [firm.Plan.last_reveal_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  rw [lastRound_any h (by rw [rv, z, Build.Code.zero_word]), z, Nat.max_zero]

/-- Whether each round up to R has a kept place among these. -/
def keptList (l : List Step) (R : ℕ) : List Bool := (List.range (R + 1)).map fun r => decide (∃ s ∈ l, s.kind = .Kept ∧ s.round.val = r)
theorem keptIn_eq (s : Slice Step) {R : ℕ} (hR : R + 1 < 2 ^ 32) (h : ∀ x ∈ s.val, x.round.val ≤ R) :
    runs.kept_in s (word R) = ok (vec (keptList s.val R)) := by
  have e0 : (word R).val = R := word_val (by omega)
  have hv (l : List Step) : (vec (keptList l R)).val = keptList l R := vec_val (by simp [keptList]; omega)
  have start : alloc.vec.from_elem core.clone.CloneBool false (word (R + 1)) = ok (vec (keptList [] R)) :=
    eq_ok (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun v e => Build.vec_eq (by
      rw [e.1, word_val hR]; simp [keptList]))
  unfold runs.kept_in runs.kept_in_loop
  rw [add_eq _ _ (by rw [e0]; exact hR), e0]
  simp only [bind_tc_ok, show (1#usize).val = 1 from rfl, start]
  refine range_eq _ (fun k => vec (keptList (s.val.take k) R)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ h2 e
    have h2 : i.val < s.val.length := by simpa using h2
    have le := h _ (at_mem h2)
    simp only [runs.kept_in_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx s i h2, kept_eq]
    rw [idxMut _ _ (by rw [hv, keptList, List.length_map, List.length_range]; omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, hv, front_succ h2]
    generalize s.val[i.val]! = x at *
    refine congrArg (fun l => ok (ControlFlow.cont (it', vec l))) (List.ext_getElem (by simp [keptList]) fun r h3 h4 => ?_)
    have : x.round.val < R + 1 := by omega
    rw [List.getElem_set]
    split
    · subst_vars; simp [keptList, this, or_and_right, exists_or]
    · simp [keptList, or_and_right, exists_or, *]
  · intro it it' e
    simp only [runs.kept_in_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)]

theorem linear_eq (s : Step) : runs.open_and_linear s = ok (decide (s.kind = .Open ∧ s.dot = none ∧ ∃ f ∈ s.form, f.products.val = [])) := by
  unfold runs.open_and_linear
  cases s.kind <;> cases s.form <;> cases s.dot <;> simp [empty_eq']
theorem sentBy_eq (c : Program) (r : Usize) (all lin : Bool) (k : Slice Bool) (a : Bool)
    (h : lin = true → runs.Program.after_verdict c r k = ok a) :
    runs.Program.sent_by c r all lin k = ok (if r.val = 1 then lin && (all || c.growth.fixed) else all || (lin && a)) := by
  unfold runs.Program.sent_by
  by_cases e : r = 1#usize
  · simp [e]
  · rw [if_neg e, if_neg (show ¬ r.val = 1 from fun q => e (UScalar.eq_of_val_eq q))]
    cases all <;> cases lin <;> simp [h]
theorem admits_eq (h : Firm c n) {s : Step} (hs : s ∈ c.plan.steps.val) (k : Slice Bool) (hk : k.val = keptList c.plan.steps.val (lastRound c.plan)) :
    runs.Program.admits c s k = ok (decide (Admitted c s)) := by
  have le := round_le c.plan hs
  have later (h0 : 0 < s.round.val) : runs.Program.after_verdict c s.round k =
      ok (decide (Judges c.plan (s.round.val - 1) ∧ ∀ t ∈ c.plan.steps.val, t.kind = .Kept → t.round.val ≠ s.round.val - 1)) := by
    have e : (word (s.round.val - 1)).val = s.round.val - 1 := word_val (by have := (h.steps s hs).1; have := h.small; omega)
    obtain ⟨o, e1, e2⟩ := spec_imp_exists (verdictIn_spec c.plan (word (s.round.val - 1)))
    unfold runs.Program.after_verdict
    rw [sub_eq s.round 1#usize h0, bind_tc_ok, show (1#usize).val = 1 from rfl, sidx _ _ (by rw [hk, e]; simp [keptList]; omega)]
    simp only [bind_tc_ok, e1, hk, e] at e2 ⊢
    refine congrArg ok (Bool.eq_iff_iff.2 ?_)
    have : s.round.val - 1 < lastRound c.plan + 1 := by omega
    simp [keptList, this, core.option.Option.is_some, e2, and_comm]
    exact fun _ => ⟨fun a t b d f => a t d f b, fun a t d f b => a t b d f⟩
  obtain ⟨x, ex⟩ : ∃ x, rule.OPEN_FROM_ALL = ok x := by
    obtain ⟨x, ex, -⟩ := spec_imp_exists (show (1#u64 <<< 37#i32 : Result U64) ⦃ _ => True ⦄ by step)
    exact ⟨x, by rw [rule.OPEN_FROM_ALL, ex]⟩
  unfold runs.Program.admits
  simp only [kept_eq, open_eq', empty_eq', linear_eq, bind_tc_ok, ex, off_eq]
  have pos (r : decide (s.kind = .Open ∧ s.dot = none ∧ ∃ f ∈ s.form, f.products.val = []) = true) : 0 < s.round.val := by
    have r := of_decide_eq_true r
    obtain ⟨f, hf, -⟩ := r.2.2
    exact (h.steps s hs).2.2.1 (by rw [show s.form = some f from hf]; rfl) r.2.1
  rw [sentBy_eq c _ _ _ k _ fun r => later (pos r), bind_tc_ok]
  refine congrArg ok (Bool.eq_iff_iff.2 ?_)
  unfold Admitted
  by_cases e1 : s.round.val = 1 <;> simp [e1, core.option.Option.is_none, and_assoc]
theorem admitsAll_eq (h : Firm c n) :
    runs.Program.admits_all c (word (lastRound c.plan)) = ok (decide (∀ s ∈ c.plan.steps.val, Admitted c s)) := by
  have hs := h.small
  have hn := lastRound_le h
  have hv : (vec (keptList c.plan.steps.val (lastRound c.plan))).val = _ := vec_val (by simp [keptList]; omega)
  unfold runs.Program.admits_all runs.Program.admits_all_loop
  dsimp only
  rw [if_neg (by simp [h.plain]), keptIn_eq _ (by omega) (by rw [deref_val]; exact fun x hx => round_le _ hx), bind_tc_ok, deref_val]
  refine range_eq _ (fun k => decide (∀ s ∈ c.plan.steps.val.take k, Admitted c s)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ h2 e
    have h2 : i.val < c.plan.steps.val.length := by simpa using h2
    have := admits_eq h (at_mem h2) (vec (keptList c.plan.steps.val (lastRound c.plan))).deref (by rw [deref_val, hv])
    simp only [runs.Program.admits_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i h2]
    refine (congrArg (fun x => x >>= _) this).trans ?_
    simp only [bind_tc_ok, front_succ h2, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, Bool.decide_and]
  · intro it it' e
    simp only [runs.Program.admits_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp)]

end Refine.SeedEngine.Batch.Full.Code
