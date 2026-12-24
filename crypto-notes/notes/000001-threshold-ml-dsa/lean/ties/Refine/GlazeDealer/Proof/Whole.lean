import Refine.GlazeDealer.Statement
import Refine.Glaze.Proof.Public
import Refine.GlazeDealer.Proof.Whole.Adds
import Refine.Glaze.Proof.Start.Apart
/-! # The tests on members -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq modq ntt)
open Mldsa (par read_spec set_get Poly Red AllRed rq vq ri vi IsMatrix)
open Listed (slice_read)
open List (range Forall₂)


theorem placed_spec (r : params.Row) (set : Slice Usize) (i : Usize) (hi : i.val < set.val.length) :
    dealer.placed r set i ⦃ b => b = true ↔ (nats set.val)[i.val]! < r.n.val ∧ (i.val ≠ 0 → (nats set.val)[i.val - 1]! < (nats set.val)[i.val]!) ⦄ := by
  unfold dealer.placed
  step with slice_read set i hi as ⟨x, ex⟩
  rw [Listed.nats_get _ _ hi, ← ex]
  split <;> rename_i c
  · refine spec_mono (Listed.step_up set i hi) fun b hb => ?_
    rw [hb, Listed.nats_get _ _ hi, ← ex]
    exact (and_iff_right c).symm
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.1 c⟩
theorem sized_spec (r : params.Row) (m : dealer.Member) : dealer.sized r m ⦃ b => b = true ↔
    m.share.length = polys r ∧ m.rest.length = polys r ∧ m.pairs.length = r.n.val ⦄ := by
  have lk : (par (setOf r.format)).l ≤ 7 ∧ (par (setOf r.format)).k ≤ 8 := by cases r.format <;> decide
  have := usize_big
  unfold dealer.sized
  step as ⟨l, el⟩
  step as ⟨k, ek⟩
  step as ⟨n, en⟩
  have en : n.val = polys r := by rw [en, el, ek, polys]
  simp only [UScalar.eq_equiv, vec_len_val, en]
  split_ifs <;> simp [*]
theorem apart_spec (r : params.Row) (h : r.t.val ≤ r.n.val ∧ r.n.val - r.t.val ≤ 8) (set : Slice Usize) (m : dealer.Member) :
    dealer.apart r set m ⦃ b => b = true ↔ m.scale.val = scaleOf r ∧
      (let x := others (strs m.pairs.val) (nats set.val) m.id.val; .replicate 32 0 ∉ x ∧ x.Nodup) ∧ OwnApart (strs m.pairs.val) m.id.val ⦄ := by
  unfold dealer.apart
  step with Wide.scale_spec r h.1 h.2 as ⟨s, es, _⟩
  split <;> rename_i c
  · refine spec_bind (Start.pairs_apart_spec ..) fun b hb => ?_
    rw [deref_val] at hb
    split <;> rename_i c'
    · refine spec_mono (own_apart_spec ..) fun b' hb' => ?_
      rw [hb', deref_val, c]
      exact ⟨fun o => ⟨es, (hb.1 c').1, (hb.1 c').2, o⟩, fun h => h.2.2.2⟩
    · exact (spec_ok _).2 ⟨nofun, fun h => absurd (hb.2 ⟨h.2.1, h.2.2.1⟩) c'⟩
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (IScalar.eq_of_val_eq (h.1.trans es.symm)) c⟩
theorem any_long_spec (M : Slice dealer.Member) :
    dealer.any_long M ⦃ b => b = false ↔ ∀ m ∈ M.val, ∀ x ∈ m.share.val, Small 40 (ip x) ⦄ := by
  unfold dealer.any_long dealer.any_long_loop
  simp only [ct.open]
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = false ↔ ∀ m ∈ M.val.take k, ∀ x ∈ m.share.val, Small 40 (ip x))
    (fun b : Bool => b = false ↔ ∀ m ∈ M.val, ∀ x ∈ m.share.val, Small 40 (ip x)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun _ h => (spec_ok _).2 h
  · intro i it it' b hi e h
    have hi : i.val < M.val.length := by simpa using hi
    simp only [dealer.any_long_loop.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step with Listed.share_spec m.share.deref as ⟨c, ec⟩
    refine ⟨_, rfl, ?_⟩
    rw [Bool.or_eq_false_iff, h, take_step _ _ hi, ← em, ← Bool.not_eq_true, ec, deref_val, not_not]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  · intro it it' b e h
    simp only [dealer.any_long_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem any_bare_spec (M : Slice dealer.Member) : dealer.any_bare M ⦃ b => b = false ↔
    ∀ m ∈ M.val, (∀ a ∈ m.rest.val, ip a = 0) → ∀ a ∈ m.share.val, ip a = 0 ⦄ := by
  unfold dealer.any_bare dealer.any_bare_loop
  simp only [ct.open]
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = false ↔
      ∀ m ∈ M.val.take k, (∀ a ∈ m.rest.val, ip a = 0) → ∀ a ∈ m.share.val, ip a = 0)
    (fun b : Bool => b = false ↔ ∀ m ∈ M.val, (∀ a ∈ m.rest.val, ip a = 0) → ∀ a ∈ m.share.val, ip a = 0) _ _ _ (by simp) (by simp) ?_ ?_)
    fun _ h => (spec_ok _).2 h
  · intro i it it' b hi e h
    have hi : i.val < M.val.length := by simpa using hi
    simp only [dealer.any_bare_loop.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step as ⟨m', em'⟩
    obtain rfl : m' = m := em'.trans em.symm
    step with bare_spec m'.share.deref m'.rest.deref as ⟨c, ec⟩
    refine ⟨_, rfl, ?_⟩
    rw [Bool.or_eq_false_iff, h, take_step _ _ hi, ← em, ← Bool.not_eq_true, ec, deref_val, deref_val, not_not]
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  · intro it it' b e h
    simp only [dealer.any_bare_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem Cross.symm {a b} (h : Cross a b) : Cross b a := fun x hx y hy => eq_comm.trans ((h y hy x hx).trans and_comm)
theorem bit_iff (c : Prop) [Decidable c] (t : Bool) : ((if c then 1 else 0 : ℕ) = if t then 1 else 0) ↔ (c ↔ t = true) := by
  by_cases h : c <;> cases t <;> simp [h]
theorem crossed_spec (a b : dealer.Member) : dealer.crossed a b ⦃ r => r.val = 0 ↔ Cross a b ⦄ := by
  let P (x y : ℕ) : Prop := (strs a.pairs.val)[x]! = (strs b.pairs.val)[y]! ↔ x = b.id.val ∧ y = a.id.val
  have get (v : Vec Seed) (j : ℕ) (hj : j < v.val.length) : (strs v.val)[j]! = bytes v.val[j].val := by
    rw [getElem!_pos _ _ (by simpa [strs] using hj)]; simp [strs]
  unfold dealer.crossed dealer.crossed_loop0
  refine index_loop _ (fun k (w : U8) => w.val = 0 ↔ ∀ x < k, ∀ y < b.pairs.val.length, P x y) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro x it it' w hx e h
    have hx : x.val < a.pairs.val.length := by simpa using hx
    simp only [dealer.crossed_loop0.body, e, bind_tc_ok]
    have inner : dealer.crossed_loop0_loop0 ⟨0#usize, b.pairs.len⟩ a.id a.pairs b.id b.pairs w x ⦃ z =>
        z.val = 0 ↔ w.val = 0 ∧ ∀ y < b.pairs.val.length, P x.val y ⦄ := by
      unfold dealer.crossed_loop0_loop0
      refine index_loop _ (fun k (z : U8) => z.val = 0 ↔ w.val = 0 ∧ ∀ y < k, P x.val y) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro y it it' z hy e g
        have hy : y.val < b.pairs.val.length := by simpa using hy
        simp only [dealer.crossed_loop0_loop0.body, e, bind_tc_ok, lift]
        refine spec_bind (Pₘ := fun t : Bool => t = true ↔ x.val = b.id.val ∧ y.val = a.id.val) ?_ fun t ht => ?_
        · split <;> rename_i c <;> refine (spec_ok _).2 ?_
          · simp [c, UScalar.eq_equiv]
          · exact ⟨nofun, fun n => absurd (UScalar.eq_of_val_eq n.1) c⟩
        step as ⟨u, eu⟩
        step as ⟨v, ev⟩
        step with Start.equal_keys_bit u v as ⟨q', eq'⟩
        refine ⟨_, rfl, ?_⟩
        have tv : (UScalar.cast_fromBool .U8 t).val = if t then 1 else 0 := by cases t <;> rfl
        rw [UScalar.val_or, Nat.or_eq_zero_iff, g, Nat.forall_lt_succ_right, and_assoc, UScalar.val_xor, Nat.xor_eq_zero_iff, eq', tv,
          bit_iff, ht, eu, ev, ← get _ _ hx, ← get _ _ hy]
      · intro it it' z e g
        simp only [dealer.crossed_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
    step with inner as ⟨z, ez⟩
    exact ⟨_, rfl, by rw [ez, h]; exact Nat.forall_lt_succ_right.symm⟩
  · intro it it' w e h
    simp only [dealer.crossed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [vec_len_val] at h; exact h⟩
theorem paired_spec (M : Slice dealer.Member) : dealer.paired M ⦃ b => b = true ↔ M.val.Pairwise Cross ⦄ := by
  let P (i j : ℕ) : Prop := ∀ a ∈ M.val[i]?, ∀ b ∈ M.val[j]?, Cross a b
  have outer : dealer.paired_loop0 ⟨0#usize, M.len⟩ M 0#u8 ⦃ w => w.val = 0 ↔ ∀ i < M.val.length, ∀ j < i, P i j ⦄ := by
    unfold dealer.paired_loop0
    refine index_loop _ (fun k (w : U8) => w.val = 0 ↔ ∀ i < k, ∀ j < i, P i j) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' w hi e h
      have hi : i.val < M.val.length := by simpa using hi
      simp only [dealer.paired_loop0.body, e, bind_tc_ok]
      have inner : dealer.paired_loop0_loop0 ⟨0#usize, i⟩ M w i ⦃ z => z.val = 0 ↔ w.val = 0 ∧ ∀ j < i.val, P i.val j ⦄ := by
        unfold dealer.paired_loop0_loop0
        refine index_loop _ (fun k (z : U8) => z.val = 0 ↔ w.val = 0 ∧ ∀ j < k, P i.val j) _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro j it it' z hj e g
          have hj : j.val < M.val.length := lt_trans hj hi
          simp only [dealer.paired_loop0_loop0.body, e, bind_tc_ok, lift]
          step as ⟨a, ea⟩
          step as ⟨b, eb⟩
          step with crossed_spec a b as ⟨c, ec⟩
          refine ⟨_, rfl, ?_⟩
          rw [UScalar.val_or, Nat.or_eq_zero_iff, g, Nat.forall_lt_succ_right, and_assoc, ec]
          simp only [P, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, ← ea, ← eb, Option.mem_def, Option.some.injEq, forall_eq']
        · intro it it' z e g
          simp only [dealer.paired_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, g⟩
      step with inner as ⟨z, ez⟩
      exact ⟨_, rfl, by rw [ez, h]; exact Nat.forall_lt_succ_right.symm⟩
    · intro it it' w e h
      simp only [dealer.paired_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  unfold dealer.paired
  refine spec_bind outer fun w hw => (spec_ok _).2 ?_
  rw [decide_eq_true_iff, UScalar.eq_equiv, List.pairwise_iff_getElem]
  exact hw.trans ⟨fun g i j hi hj lt => (g j hj i lt _ (List.getElem?_eq_getElem hj) _ (List.getElem?_eq_getElem hi)).symm,
    fun g i hi j lt a ha b hb => by
      rw [Option.mem_def, List.getElem?_eq_getElem hi, Option.some.injEq] at ha
      rw [Option.mem_def, List.getElem?_eq_getElem (lt.trans hi), Option.some.injEq] at hb
      exact ha ▸ hb ▸ (g j i (lt.trans hi) hi lt).symm⟩

theorem scale_le {r d} (z : Sized r d) : 0 < scaleOf r ∧ scaleOf r ≤ 2520 := by
  obtain ⟨s, -, es, h⟩ := spec_imp_exists (Wide.scale_spec r (by have := z.signers; omega) z.spare)
  exact ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun i hi => by have := Finset.mem_Icc.1 hi; simp; omega),
    by rw [es] at h; exact_mod_cast h⟩

theorem whole_spec [Ext] (hw : Words64) {r d} (z : Sized r d) (p A) (u : Option (Slice Ints)) (set : Slice Usize)
    (M : Slice dealer.Member) (h : Given r p A) (s : Suits r p (u.map (·.val)))
    (es : nats set.val = ids M.val) (n : M.length = r.signers.val) :
    dealer.whole r p u set M ⦃ b => b = true ↔ Whole r p A (u.map (·.val)) M.val ⦄ := by
  have sg := z.signers
  have ls : set.val.length = M.val.length := by simpa [ids] using congrArg List.length es
  let F (m : dealer.Member) : Prop := (m.share.length = polys r ∧ m.rest.length = polys r ∧ m.pairs.length = r.n.val) ∧
    m.scale.val = scaleOf r ∧ (let x := others (strs m.pairs.val) (range r.n.val) m.id.val; .replicate 32 0 ∉ x ∧ x.Nodup) ∧
    OwnApart (strs m.pairs.val) m.id.val
  obtain ⟨all, eall, hall⟩ := spec_imp_exists (parties_spec r)
  have first : dealer.whole_loop ⟨0#usize, M.len⟩ r set M all true ⦃ b => b = true ↔
      ((ids M.val).Pairwise (· < ·) ∧ ∀ i ∈ ids M.val, i < r.n.val) ∧ ∀ m ∈ M.val, F m ⦄ := by
    unfold dealer.whole_loop
    refine spec_mono (all_loop _ (fun i => ((ids M.val)[i]! < r.n.val ∧ (i ≠ 0 → (ids M.val)[i - 1]! < (ids M.val)[i]!)) ∧
      ∀ m ∈ M.val[i]?, F m) _ _ _ (by simp) ?_ ?_) fun b hb => hb.trans ?_
    · intro i it it' x _ hi e
      have hi : i.val < M.val.length := by simpa using hi
      simp only [dealer.whole_loop.body, e, bind_tc_ok]
      step with placed_spec r set i (by omega) as ⟨b, eb⟩
      step as ⟨m, em⟩
      step with sized_spec r m as ⟨b1, e1⟩
      step as ⟨m', em'⟩
      obtain rfl : m' = m := em'.trans em.symm
      step with apart_spec r ⟨by omega, z.spare⟩ all.deref m' as ⟨b2, e2⟩
      rw [deref_val, hall] at e2
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, eb, e1, e2, es, List.getElem?_eq_getElem hi, ← em, Option.mem_def, Option.some.injEq, forall_eq', F,
        and_assoc]
    · intro it it' x e
      simp [dealer.whole_loop.body, e]
    · have li : (ids M.val).length = M.val.length := by simp [ids]
      rw [Listed.rises, Listed.each, li]
      simp only [Slice.len_val, true_and, show (0#usize).val = 0 from rfl, Nat.zero_le, forall_const]
      refine ⟨fun g => ⟨⟨fun i hi => (g i hi).1.2, fun i hi => (g i hi).1.1⟩, fun m hm => ?_⟩,
        fun g i hi => ⟨⟨g.1.2 i hi, g.1.1 i hi⟩, fun m hm => g.2 m (List.mem_of_getElem? hm)⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact (g i hi).2 _ (List.getElem?_eq_getElem hi)
  unfold dealer.whole
  rw [eall, bind_tc_ok]
  refine spec_bind first fun b eb => ?_
  split <;> rename_i c
  swap
  · exact (spec_ok _).2 ⟨nofun, fun w => absurd (eb.2 ⟨w.placed, fun m hm => ⟨w.sized m hm, (w.apart m hm).1, (w.apart m hm).2, w.own m hm⟩⟩) c⟩
  obtain ⟨pl, fm⟩ := eb.1 c
  refine spec_bind (paired_spec M) fun a ea => ?_
  split <;> rename_i ca
  swap
  · exact (spec_ok _).2 ⟨nofun, fun w => absurd (ea.2 w.paired) ca⟩
  refine spec_bind (any_long_spec M) fun g eg => ?_
  split <;> rename_i c'
  · exact (spec_ok _).2 ⟨nofun, fun w => by rw [eg.2 w.short] at c'; cases c'⟩
  have sh := eg.1 (by simpa using c')
  refine spec_bind (any_bare_spec M) fun o eo => ?_
  split <;> rename_i co
  · exact (spec_ok _).2 ⟨nofun, fun w => by rw [eo.2 w.filled] at co; cases co⟩
  have full := eo.1 (by simpa using co)
  have cnt : 0 < M.val.length ∧ M.val.length ≤ 25 := by have : M.val.length = _ := n; omega
  obtain ⟨⟨f, low⟩, -, lu⟩ := s
  obtain ⟨format⟩ := r
  obtain rfl : p.format = format := f
  refine spec_mono (adds_up_spec hw p A (h.1 rfl) ⟨low.1, fun x hx v hv => (low.2 x hx v hv).trans_lt (by norm_num)⟩ u M _ _ _ rfl cnt.1 cnt.2 (scale_le z).2
    (fun x hx => lu _ (Option.mem_map_of_mem _ hx))
    fun m hm => ⟨(fm m hm).2.1, (fm m hm).1.1, (fm m hm).1.2.1, sh m hm⟩) fun b hb => hb.trans ?_
  have e : u.map (·.val.map ip) = (u.map (·.val)).map (·.map ip) := by cases u <;> rfl
  rw [e]
  exact ⟨fun a => ⟨pl, fun m hm => (fm m hm).1, fun m hm => ⟨(fm m hm).2.1, (fm m hm).2.2.1⟩,
    fun m hm => (fm m hm).2.2.2, sh, a.1, fun z => a.2 (decide_eq_true z), ea.1 ca, full⟩,
    fun w => ⟨w.adds, fun z => w.rests (of_decide_eq_true z)⟩⟩

end Refine.Glaze.Dealer
