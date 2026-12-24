import Refine.SeedEngine.Proof.Full.Base
import Refine.SeedEngine.Proof.Full.Keeps
import Refine.SeedEngine.Proof.Program.Simple
/-! # Names and marks of lines -/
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
open Build (word_val vec_val vec_eq word_eq)

/-- f on the items from number a up to number k. -/
def upTo {α : Type} (a k : ℕ) (f : α → α) (l : List α) : List α := l.mapIdx fun i x => if a ≤ i ∧ i < k then f x else x
section
variable {α : Type} {a k : ℕ} (f : α → α) (l : List α)
@[simp] theorem upTo_length : (upTo a k f l).length = l.length := by simp [upTo]
theorem upTo_start : upTo a a f l = l := List.ext_getElem (by simp) fun i _ _ => by simp [upTo]
theorem upTo_end (v : alloc.vec.Vec α) : vec (upTo a v.val.length f v.val) = later a f v :=
  congrArg vec (List.ext_getElem (by simp) fun i h _ => by simp at h; simp [upTo, h])
theorem upTo_at [Inhabited α] (h : k < l.length) : (upTo a k f l)[k]! = l[k]! := by
  rw [getElem!_pos _ _ (by simpa using h), getElem!_pos l _ h]; simp [upTo]
theorem upTo_succ [Inhabited α] (h : k < l.length) (ha : a ≤ k) : (upTo a k f l).set k (f l[k]!) = upTo a (k + 1) f l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_set]
  split
  · subst_vars; simp [upTo, h, ha]
  · simp only [upTo, List.getElem_mapIdx]; exact if_congr (by omega) rfl rfl
theorem upTo_same [Inhabited α] (h : k < l.length) (ha : a ≤ k) (e : f l[k]! = l[k]!) : upTo a k f l = upTo a (k + 1) f l := by
  rw [← upTo_succ f l h ha, e, ← upTo_at f l h (a := a), getElem!_pos _ _ (by simpa using h), List.set_getElem_self]
end
theorem snoc_vec' {α : Type} (l : List α) (x : α) (h : l.length < 2 ^ 32) : snoc (vec l) x = vec (l ++ [x]) := by rw [snoc, vec_val h]
theorem forall_drop {α : Type} [Inhabited α] (l : List α) (a : ℕ) (p : α → Prop) :
    (∀ x ∈ l.drop a, p x) ↔ ∀ i, a ≤ i → i < l.length → p l[i]! := by
  constructor
  · intro h i h1 h2
    rw [getElem!_pos l _ h2]
    exact h _ (List.mem_drop_iff_getElem.2 ⟨i - a, by omega, by congr 1; omega⟩)
  · intro h x hx
    obtain ⟨j, h1, rfl⟩ := List.mem_drop_iff_getElem.1 hx
    have := h (a + j) (by omega) (by omega)
    rwa [getElem!_pos l _ (by omega)] at this

theorem settle_eq [Mode] (h : Firm c n) : runs.Program.settle c = ok (settle c) := by
  obtain ⟨-, -, -, l4, -⟩ := h.lens
  have hk := h.grown.1
  unfold runs.Program.settle runs.Program.settle_loop
  refine range_eq _ (fun k => need { c with
    plan.lines := vec (upTo c.growth.covered.val.length k (fun L => { L with «name» := c.«name».1 }) c.plan.lines.val)
    growth.covered := vec (c.growth.covered.val ++ List.replicate (k - c.growth.covered.val.length) false) }
    (∀ i, c.growth.covered.val.length ≤ i → i < k → c.plan.lines.val[i]!.wire.isSome ∨ c.plan.lines.val[i]!.public.isSome)) _ _ _ _
    (by simpa using hk) ?_ ?_ ?_
  · simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, upTo_start, Nat.sub_self, List.replicate_zero, List.append_nil, Build.vec_of_val]
    exact (need_true _ fun i a b => by omega).symm
  · intro i it it' h1 h2 e
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h1 h2
    have e1 : (vec (upTo c.growth.covered.val.length i.val (fun L : Line => { L with «name» := c.«name».1 }) c.plan.lines.val)).val = _ :=
      vec_val (by simp; omega)
    have e2 : (vec (c.growth.covered.val ++ List.replicate (i.val - c.growth.covered.val.length) false)).val = _ := vec_val (by simp; omega)
    simp only [runs.Program.settle_loop.body, e, bind_tc_ok, runs.Program.name_line, Build.need_plan, need_eq,
      idx _ i (by rw [e1]; simpa using h2), idxMut _ i (by rw [e1]; simpa using h2), e1, upTo_at _ _ h2, Build.need_name, Build.need_growth,
      push_eq _ _ (by rw [e2]; simp; omega), unc, need_need]
    refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (ext' ?_ rfl rfl rfl rfl ?_ ?_)
    · simp only [Build.need_plan]; rw [← upTo_succ _ _ h2 h1]
    · simp only [Build.need_growth]
      rw [snoc_vec' _ _ (by simp; omega), List.append_assoc, ← List.replicate_succ', Nat.sub_add_comm h1]
    · simp only [Build.Code.need_refused, core.option.Option.is_some, Bool.or_eq_true]
      refine or_congr Iff.rfl (not_congr ⟨fun x j a b => ?_, fun x => ⟨fun j a b => x j a (by omega), x _ h1 (by omega)⟩⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
      · exact x.1 j a b
      · exact x.2
  · intro it it' e
    simp only [runs.Program.settle_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.len_val, alloc.vec.Vec.length, upTo_end]
    rw [settle, need_congr _ (forall_drop ..)]
theorem verdictIn_spec (P : Plan) (r : Usize) : runs.Plan.verdict_in P r ⦃ o => (o.isSome ↔ Judges P r.val) ⦄ := by
  unfold runs.Plan.verdict_in runs.Plan.verdict_in_loop
  refine index_loop _ (fun k (o : Option Usize) => (o.isSome ↔ ∃ x ∈ P.checks.val.take k, x.verdict.val = r.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < P.checks.val.length := by simpa using hi
    simp only [runs.Plan.verdict_in_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i hi]
    rw [List.take_succ_eq_append_getElem hi, getElem!_pos P.checks.val _ hi]
    split <;> rename_i q <;> rw [spec_ok] <;> refine ⟨_, rfl, ?_⟩
    · exact iff_of_true rfl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), congrArg UScalar.val q⟩
    · simp only [ho, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      exact (or_iff_left fun z => q (UScalar.eq_of_val_eq z)).symm
  · intro it it' o e ho
    simp only [runs.Plan.verdict_in_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [Judges] using ho⟩
theorem off_eq (a b : U64) : rule.off a b = ok false := by unfold rule.off; rfl
theorem shift64 (i : I32) (k : ℕ) (h : i.val = k) (hk : k < 64) : (1#u64 <<< i : Result U64) = ok (ruled k) := by
  refine eq_ok ?_
  step as ⟨x, hx⟩
  apply UScalar.eq_of_val_eq
  show _ = (BitVec.ofNat _ (2 ^ k)).toNat
  rw [hx, BitVec.toNat_ofNat, Nat.one_shiftLeft, h, Int.toNat_natCast]
  simp [U64.size, U64.numBits]
theorem earlyRows_eq : rule.EARLY_ROWS = ok (ruled 39) := by unfold rule.EARLY_ROWS; exact shift64 _ _ rfl (by norm_num)
theorem checksRule_eq : rule.CHECKS = ok (ruled 36) := by unfold rule.CHECKS; exact shift64 _ _ rfl (by norm_num)
theorem openFromAll_eq : rule.OPEN_FROM_ALL = ok (ruled 37) := by unfold rule.OPEN_FROM_ALL; exact shift64 _ _ rfl (by norm_num)

theorem run_eq (W : Words64) (t : keys.Terms) (U : U32) (fixed folds : Bool) (ht : Valid t) :
    runs.Program.run t U fixed folds = ok (run t U fixed folds) := by
  unfold runs.Program.run
  rw [Build.Code.new_eq' W t _ ht, bind_tc_ok, need_eq]
  exact congrArg ok (need_congr _ (by simp [UScalar.eq_equiv (x := t.slots)]))
theorem named_eq [Mode] (h : Firm c n) (i π : Usize) : runs.Program.named c i π = ok (named i π c) := by
  have e : (1#usize <<< 16#i32 : Result Usize) = ok (word (2 ^ 16)) := by
    refine eq_ok ?_
    step as ⟨x, hx⟩
    · rcases System.Platform.numBits_eq with e | e <;> simp [e]
    · refine word_eq (hx.trans (Nat.mod_eq_of_lt ?_))
      rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
  unfold runs.Program.named
  rw [e, bind_tc_ok, need_eq, bind_tc_ok, need_congr c (q := c.plan.run ∧ π.val < 2 ^ 16) (by simp [word_val (n := 65536) (by norm_num)]),
    settle_eq (h.need _), bind_tc_ok]
  rfl
/-- A loop that changes the items of a slice from number a on. -/
theorem later_loop {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (a : Usize) (ha : a.val ≤ v.val.length) (f : α → α)
    (body : Span × Slice α → Result (ControlFlow (Span × Slice α) (Slice α)))
    (hs : ∀ (i : Usize) it it' (s : Slice α), i.val < s.val.length → nextOf it = ok (some i, it') →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ s'.val = s.val.set i.val (f s.val[i.val]!) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) (s : Slice α) (e : s.val = v.val) :
    loop body (⟨a, s.len⟩, s) ⦃ r => vec r.val = later a.val f v ⦄ := by
  refine index_loop _ (fun k (x : Slice α) => a.val ≤ k ∧ x.val = upTo a.val k f v.val) _ _ _ _ (by simpa [e] using ha)
    ⟨le_rfl, by rw [upTo_start, e]⟩ ?_ ?_
  · rintro i it it' x hi e' ⟨h1, hx⟩
    have hi : i.val < v.val.length := by simpa [e] using hi
    refine spec_mono (hs i it it' x (by simpa [hx] using hi) e') ?_
    rintro _ ⟨s', rfl, z⟩
    exact ⟨s', rfl, by omega, by rw [z, hx, upTo_at _ _ hi, upTo_succ _ _ hi h1]⟩
  · rintro it it' x e' ⟨-, hx⟩
    exact of_eq (hd it it' x e') ⟨_, rfl, by rw [hx, ← upTo_end]; simp [e]⟩
theorem early_bit (r : U64) : r &&& ruled 39 = 0#u64 ↔ ¬ r.val.testBit 39 := by
  have e : (ruled 39).val = 2 ^ 39 := by show (BitVec.ofNat _ _).toNat = _; simp
  rw [UScalar.eq_equiv, UScalar.val_and, e, Nat.and_two_pow]
  cases r.val.testBit 39 <;> simp
theorem tagLoop_eq (v : alloc.vec.Vec firm.Tallied) (a : Usize) (ha : a.val ≤ v.val.length) (hv : v.val.length < 2 ^ 32) (r : U64) :
    runs.Program.tag_loop ⟨a, v.len⟩ r v = ok (later a.val (fun k => { k with rule := k.rule ||| r }) v) := by
  have : Inhabited firm.Tallied := ⟨⟨a, vec [], a, (a, a), (a, a), r⟩⟩
  unfold runs.Program.tag_loop
  refine range_eq _ (fun k => vec (upTo a.val k (fun k => { k with rule := k.rule ||| r }) v.val)) _ _ _ _ (by simpa using ha)
    (by rw [upTo_start, Build.vec_of_val]) ?_ ?_
  · intro i it it' h1 h2 e
    have h2 : i.val < v.val.length := by simpa using h2
    have e1 : (vec (upTo a.val i.val (fun k : firm.Tallied => { k with rule := k.rule ||| r }) v.val)).val = _ := vec_val (by simpa using hv)
    simp only [runs.Program.tag_loop.body, e, bind_tc_ok, idxMut _ i (by rw [e1]; simpa using h2), e1, upTo_at _ _ h2, unc, lift,
      ← upTo_succ _ _ h2 h1]
  · intro it it' e
    simp only [runs.Program.tag_loop.body, e, bind_tc_ok, unc, alloc.vec.Vec.len_val, alloc.vec.Vec.length, upTo_end]
theorem tag_any [Mode] (h : Firm c n) (r : U64) : runs.Program.tag c r = ok (c.plan.firm.elim (tag r c) fun F => { tag r c with
    plan.firm := some { F with tallies := later c.growth.tallies.val (fun k => { k with rule := k.rule ||| r }) F.tallies }
    growth.tallies := word F.tallies.val.length }) := by
  obtain ⟨-, -, -, -, g1, g2, g3⟩ := h.grown
  have a1 : runs.tag_lines c.plan.lines.slice c.growth.tagged.1 r ⦃ s => vec s.val = later c.growth.tagged.1.val
      (fun L => if L.rule.val.testBit 39 then L else { L with rule := L.rule ||| r }) c.plan.lines ⦄ := by
    unfold runs.tag_lines runs.tag_lines_loop
    refine later_loop _ _ g1 _ _ (fun i it it' s hi e => ?_) (fun it it' s e => ?_) _ rfl
    · simp only [runs.tag_lines_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx _ i hi, earlyRows_eq, lift, early_bit]
      by_cases q : s.val[i.val]!.rule.val.testBit 39
      · simp only [q, not_true, if_false, if_true, spec_ok]
        exact ⟨_, rfl, by rw [getElem!_pos s.val _ hi, List.set_getElem_self]⟩
      · simp only [q, Bool.false_eq_true, not_false_iff, if_true, if_false]
        step as ⟨x, b, hx, hb⟩
        exact ⟨_, rfl, by simp [hx, hb, hi]⟩
    · simp only [runs.tag_lines_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  have a2 : runs.tag_places c.growth.ahead.slice c.growth.tagged.2.2 r ⦃ s => vec s.val = later c.growth.tagged.2.2.val
      (fun a => { a with rule := a.rule ||| r }) c.growth.ahead ⦄ := by
    unfold runs.tag_places runs.tag_places_loop
    refine later_loop _ _ g3 _ _ (fun i it it' s hi e => ?_) (fun it it' s e => ?_) _ rfl
    · simp only [runs.tag_places_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx _ i hi, lift]
      step as ⟨x, b, hx, hb⟩
      exact ⟨_, rfl, by simp [hx, hb, hi]⟩
    · simp only [runs.tag_places_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  have a3 : runs.tag_checks c.plan.checks.slice c.growth.tagged.2.1 r ⦃ s => vec s.val = later c.growth.tagged.2.1.val
      (fun a => { a with rule := a.rule ||| r }) c.plan.checks ⦄ := by
    unfold runs.tag_checks runs.tag_checks_loop
    refine later_loop _ _ g2 _ _ (fun i it it' s hi e => ?_) (fun it it' s e => ?_) _ rfl
    · simp only [runs.tag_checks_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx _ i hi, lift]
      step as ⟨x, b, hx, hb⟩
      exact ⟨_, rfl, by simp [hx, hb, hi]⟩
    · simp only [runs.tag_checks_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  obtain ⟨s1, e1, b1⟩ := spec_imp_exists a1
  obtain ⟨s2, e2, b2⟩ := spec_imp_exists a2
  obtain ⟨s3, e3, b3⟩ := spec_imp_exists a3
  unfold runs.Program.tag
  have w {α : Type} (s : Slice α) : (⟨s⟩ : alloc.vec.Vec α) = vec s.val := vec_eq rfl
  have z {α : Type} (k : ℕ) (f : α → α) (v : alloc.vec.Vec α) : (later k f v).val.length = v.val.length := by
    rw [later, vec, dif_pos (by simp), alloc.vec.Vec.from_val, List.length_mapIdx]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, unc, e1, e2, e3, w, b1, b2, b3, len_eq, z]
  split <;> rename_i e
  · conv_rhs => rw [e]
    rfl
  · have x := (h.extra _ e).lengths
    have := h.small
    rw [← len_eq, tagLoop_eq _ _ x.2.2.2 (by omega), bind_tc_ok, z]
    conv_rhs => rw [e]
    rfl
theorem tag_eq (h : Firm c n) (r : U64) : runs.Program.tag c r = ok (tag r c) := by rw [tag_any h, h.plain]; rfl
theorem verdict_eq (c : Program) (k : Usize) (hk : k.val < c.plan.checks.val.length) :
    runs.Program.verdict c k = ok c.plan.checks.val[k.val]!.verdict := by
  unfold runs.Program.verdict; rw [idx _ _ hk, bind_tc_ok]

end Refine.SeedEngine.Batch.Full.Code
