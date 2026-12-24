import Refine.SeedEngineFirm.Proof.Builder.ReadsRun
/-! # The owners of own claims and of the rows of the link -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Local
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set vec snoc most card need told bare one addShown word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx push_eq last_eq need_eq need_true need_congr ext' ext'')
open Plans (each_loop last_mem ite_spec word_max vec_max)
variable (W : Words64) {c : Program}

theorem bit_lt {U : U32} {j : ℕ} (h : U.val.testBit j) : j < 32 := by
  by_contra q
  rw [Nat.testBit_lt_two_pow ((show U.val < 2 ^ 32 from U.hBounds).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h
theorem one_iff (U : U32) : set (card U) = 1#u32 ↔ ∃! j, U.val.testBit j := by
  rw [UScalar.eq_equiv, Build.Code.card_val, card]
  show _ = 1 ↔ _
  simp only [Finset.card_eq_one_iff_existsUnique, mem_members, and_iff_right_of_imp bit_lt]
theorem first_bit (U : U32) (q : ℕ → Bool) (h : ∀ j, U.val.testBit j = q j) :
    core.num.U32.trailing_zeros U ⦃ i => UScalar.cast .Usize i = word (((List.range 32).filter q).headD 32) ⦄ := by
  have l : (List.range 32).findIdx U.val.testBit ≤ 32 := List.findIdx_le_length.trans (by simp)
  rw [core.num.U32.trailing_zeros, spec_ok]
  refine word_eq ?_
  rw [U32.cast_Usize_val_eq, u32_mk_val _ (by omega), ← funext h, List.headD_eq_head?_getD, List.head?_filter, List.find?_eq_getElem?_findIdx]
  rcases l.lt_or_eq with l | l
  · rw [List.getElem?_range l]; rfl
  · rw [l]; rfl
theorem rows_eq {α β : Type} [Inhabited α] (g : ℕ → α → β) (l : List α) :
    (l.zipIdx.flatMap fun d => [g (2 * d.2) d.1, g (2 * d.2 + 1) d.1]) = (List.range (2 * l.length)).map fun i => g i l[i / 2]! := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.zipIdx_append, List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_succ, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.append_assoc]
    congr 1
    · exact List.map_congr_left fun i hi => by rw [Build.getElem!_snoc_lt x (by have := List.mem_range.1 hi; omega)]
    · simp [show (2 * l.length + 1) / 2 = l.length by omega]

include W
theorem knowers_spec (ht : Valid c.plan.terms) (L : Line) (h : ∀ w ∈ formWires L.form, w < c.plan.nodes.val.length) :
    firm.Program.knowers c L ⦃ U => ∀ j, U.val.testBit j ↔ KnowsAll c.plan L j ⦄ := by
  have hn : c.plan.terms.n.val ≤ 31 := ht.2.2.1
  have h2 : 2 ^ c.plan.terms.n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold firm.Program.knowers firm.Program.knowers_loop KnowsAll
  unfold formWires at *
  rw [Build.Code.holders_eq W ht, bind_tc_ok]
  refine spec_bind (each_loop L.form.products.val _ (fun k (U : U32) => ∀ j, U.val.testBit j ↔ j < c.plan.terms.n.val ∧
      ∀ w ∈ k.flatMap fun p => [p.1.val, p.2.val], Knows c.plan w j)
    (fun x : Program × U32 => x.1 = c ∧ ∀ j, x.2.val.testBit j ↔ j < c.plan.terms.n.val ∧
      ∀ w ∈ L.form.products.val.flatMap fun p => [p.1.val, p.2.val], Knows c.plan w j) _ _ (by simp)
    (fun j => by simp [Build.holders, Build.set_val (show 2 ^ c.plan.terms.n.val - 1 < 2 ^ 32 by omega)])
    (fun i it it' s k x hi hx _ sub e hs => ?_) fun it it' s e hs => ?_) ?_
  · have m : ∀ w ∈ [x.1.val, x.2.val], w < c.plan.nodes.val.length := fun w hw =>
      h w (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, last_mem sub, hw⟩))
    simp only [firm.Program.knowers_loop.body, e, bind_tc_ok, unc, idx _ _ hi, hx, idx _ x.1 (m _ (by simp)), idx _ x.2 (m _ (by simp)), lift, ← node.eq_1]
    refine (spec_ok _).2 ⟨_, rfl, fun j => ?_⟩
    simp only [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true, hs, List.flatMap_append, List.forall_mem_append, and_assoc]
    simp [Knows]
  · simp only [firm.Program.knowers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hs⟩
  rintro ⟨_, U⟩ ⟨rfl, hU⟩
  cases e : L.form.linear with
  | none => exact (spec_ok _).2 (by simpa using hU)
  | some w =>
    simp only [unc, idx _ w (h _ (by simp [e])), bind_tc_ok, spec_ok, ← node.eq_1]
    intro j
    simp only [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true, hU, List.forall_mem_append, and_assoc]
    simp [Knows]
/-- The own claims among the first k lines, each with its first holder. -/
def claimed (P : Plan) (k : ℕ) : List (Usize × Usize) := ((List.range k).filter (IsClaim <| line P ·)).map fun i =>
  (word i, word (((List.range 32).filter (KnowsAll P (line P i))).headD 32))
omit W in
theorem claimed_succ (P : Plan) (k : ℕ) : claimed P (k + 1) = claimed P k ++
    if IsClaim (line P k) then [(word k, word (((List.range 32).filter (KnowsAll P (line P k))).headD 32))] else [] := by
  rw [claimed, List.range_succ (n := k), List.filter_append, List.map_append, List.filter_singleton]
  split <;> simp only [*, decide_true, decide_false, cond_true, cond_false] <;> rfl
theorem claimers_eq (ht : Valid c.plan.terms) (h : ∀ L ∈ c.plan.lines.val, ∀ w ∈ formWires L.form, w < c.plan.nodes.val.length) :
    firm.Program.claimers c c.plan.lines.deref = ok (vec (claimed c.plan c.plan.lines.val.length),
      decide (∀ L ∈ c.plan.lines.val, IsClaim L → ∃! j, KnowsAll c.plan L j)) := by
  have := c.plan.lines.property
  unfold firm.Program.claimers firm.Program.claimers_loop
  refine eq_ok (index_loop _ (fun k (x : alloc.vec.Vec _ × Bool) => x.1.val = claimed c.plan k ∧
    (x.2 = true ↔ ∀ i < k, IsClaim (line c.plan i) → ∃! j, KnowsAll c.plan (line c.plan i) j)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_)
  · rintro i it it' ⟨o, g⟩ hi e ⟨h1, h2⟩
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    dsimp only at h1 h2
    have lo : o.val.length ≤ i.val := by rw [h1, claimed, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
    simp only [firm.Program.claimers_loop.body, e, bind_tc_ok, unc, sidx c.plan.lines.deref i (by simpa using hi), deref_val, ← line.eq_1, ringEq_eq,
      Nat.forall_lt_succ_right, claimed_succ, lift]
    have q : ((decide ((line c.plan i.val).ring = .Bit) && core.option.Option.is_none (line c.plan i.val).wire) &&
        core.option.Option.is_none (line c.plan i.val).public) = true ↔ IsClaim (line c.plan i.val) := by simp [IsClaim, and_assoc]
    refine ite_spec (fun a => ?_) fun a => (spec_ok _).2 ⟨_, rfl, by rw [if_neg (mt q.2 a), List.append_nil, h1], by simpa [mt q.2 a] using h2⟩
    refine spec_bind (knowers_spec W ht _ (h _ (line_eq hi ▸ List.getElem_mem hi))) fun U hU => ?_
    refine spec_bind (first_bit U (KnowsAll c.plan (line c.plan i.val)) fun j => by rw [Bool.eq_iff_iff, hU, decide_eq_true_eq]) fun z hz => ?_
    rw [hz, Build.Code.count_eq]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by rw [hy, h1, if_pos (q.1 a), Build.word_of_val], ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, one_iff, h2, hU, q.1 a, true_imp_iff]
  · rintro it it' ⟨o, g⟩ e ⟨h1, h2⟩
    simp only [firm.Program.claimers_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Prod.ext (vec_eq (by simpa using h1)) (Bool.eq_iff_iff.2 ?_)⟩
    rw [h2, decide_eq_true_eq, ← forall_at]
    simp [line]
theorem owners_eq (ht : Valid c.plan.terms) (h : ∀ L ∈ c.plan.lines.val, ∀ w ∈ formWires L.form, w < c.plan.nodes.val.length)
    (hl : c.plan.lines.val.length < 2 ^ 32) (hd : 2 * (dealers c.plan).length ≤ c.plan.lines.val.length) :
    firm.Program.owners c = ok (vec (owners c.plan), decide (∀ L ∈ c.plan.lines.val, IsClaim L → ∃! j, KnowsAll c.plan L j)) := by
  have := umax W
  have lc : (claimed c.plan c.plan.lines.val.length).length ≤ c.plan.lines.val.length := by
    rw [claimed, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
  unfold firm.Program.owners owners Full.everyLine
  simp only [claimers_eq W ht h, bind_tc_ok, unc, ← claimed.eq_1]
  unfold dealers at *
  cases e : c.plan.link with
  | none => simp
  | some K =>
    simp only [e, Option.elim_some, Nat.add_assoc] at hd ⊢
    rw [rows_eq fun i (d : Dealer) => (word (c.plan.lines.val.length - 2 * K.dealers.val.length + i), d.owner)]
    refine eq_ok ?_
    step as ⟨a, ha⟩
    step as ⟨f, hf⟩
    step as ⟨b, hb⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at ha hf hb
    unfold firm.Program.owners_loop
    refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec _) => x.val = claimed c.plan c.plan.lines.val.length ++
      (List.range k).map fun i => (word (f.val + i), K.dealers.val[i / 2]!.owner)) (fun x => x.val = claimed c.plan c.plan.lines.val.length ++
      (List.range b.val).map fun i => (word (f.val + i), K.dealers.val[i / 2]!.owner)) _ _ _ (by simp) (by simp [vec_val (lc.trans_lt hl)])
      (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_) fun x hx => (spec_ok _).2 ?_
    · have : s.val.length = (claimed c.plan c.plan.lines.val.length).length + i.val := by rw [hs, List.length_append, List.length_map, List.length_range]
      simp only [firm.Program.owners_loop.body, e, bind_tc_ok, unc]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨d, hd⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [hy, hs, List.range_succ, List.map_append, List.append_assoc, word_eq hu, hd, List.map_singleton, ← hv, getElem!_pos K.dealers.val v.val]
    · simp only [firm.Program.owners_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
    · rw [vec_eq hx, hf, ha, hb]

end Refine.SeedEngineFirm.Builder.Local
