import Refine.GlazeKeygen.Proof.Store.Record
/-! # (G10) -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_map run_pure run_orElse run_take run_done run_num run_within branch_ok branch_err residual_err)
open ControlFlow
namespace Sto
def owned (l : List (U8 × Vec Usize)) : List (ℕ × List ℕ) := l.map fun x => (x.1.val, nats x.2.val)
/-- The request names the row y and a set that the store serves. -/
structure Admitted (st : Store) (a : ℕ × List ℕ) (y : glaze.params.Row × glaze.params.Derived) : Prop where
  row : y ∈ st.c.rows ∧ y.1.number.val = a.1
  set : a.2.Pairwise (· < ·) ∧ st.i ∈ a.2 ∧ a.2.length = y.1.signers.val ∧ st.c.Serves a.2.toFinset
theorem mask_bit (l : List ℕ) (h : ∀ x ∈ l, x < 32) (u : ℕ) : (Glaze.setMask l).testBit u ↔ u ∈ l := by
  have (m : ℕ) : (l.foldl (fun m i => if i % 2 ^ 32 < 32 then m ||| 2 ^ (i % 2 ^ 32) else m) m).testBit u ↔ m.testBit u ∨ u ∈ l := by
    induction l generalizing m with
    | nil => simp
    | cons a l ih =>
      have ha := h a (by simp)
      rw [List.foldl_cons, ih (fun x hx => h x (by simp [hx])), Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), if_pos ha]
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, or_assoc, eq_comm (a := a)]
  simpa [Glaze.setMask] using this 0
theorem mask_word (l : List ℕ) (h : ∀ x ∈ l, x < 32) : Glaze.setMask l = word l.toFinset :=
  Nat.eq_of_testBit_eq fun u => by rw [Bool.eq_iff_iff, mask_bit l h, testBit_word, List.mem_toFinset]
theorem Admitted.below {st a y} (h : Admitted st a y) : ∀ x ∈ a.2, x < st.c.N := fun _ hx => by
  simpa using h.set.2.2.2.1 (List.mem_toFinset.2 hx)
theorem Admitted.card {st a y} (h : Admitted st a y) : a.2.toFinset.card = y.1.signers.val := by
  rw [List.toFinset_card_of_nodup (h.set.1.imp ne_of_lt), h.set.2.2.1]
theorem admit_run (st : Store) (f : Facts st.c) (a) (m : Bytes) : (st.admit a m).run =
    some (if h : ∃ y, Admitted st a y then .ok (h.choose, m) else .error .Refused) := by
  unfold Store.admit
  simp only [run_bind, run_orElse, run_need, Option.bind_eq_bind, Option.bind_some]
  cases e : st.c.rows.find? (·.1.number.val = a.1) with
  | none => rw [dif_neg fun ⟨y, h⟩ => by simpa [h.row.2] using List.find?_eq_none.1 e y h.row.1]; rfl
  | some y =>
    have r : y ∈ st.c.rows ∧ y.1.number.val = a.1 := ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
    have one {z} (h : Admitted st a z) : z = y := row_one f h.row.1 r.1 (UScalar.eq_of_val_eq (h.row.2.trans r.2.symm))
    simp only [Option.elim]
    by_cases c : a.2.Pairwise (· < ·) ∧ st.i ∈ a.2 ∧ a.2.length = y.1.signers.val ∧ st.c.Serves a.2.toFinset
    · rw [if_pos c, dif_pos ⟨y, r, c⟩, one (Exists.choose_spec _)]; rfl
    · rw [if_neg c, dif_neg fun ⟨z, h⟩ => c (one h ▸ h.set)]
variable [pingo.Keys]
theorem copy_spec (asked : Slice (U8 × Slice Usize)) (n : ℕ) : ∀ (a b : Usize) (out : Vec (U8 × Vec Usize)), a.val + n = b.val → b.val ≤ asked.length →
    out.length + n ≤ 2 ^ 31 → store.copy asked a b out ⦃ r => owned r.val = owned out.val ++ ((asks asked.val).drop a.val).take n ⦄ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b out h1 h2 h3
  have := usize_big
  rw [store.copy]
  step as ⟨i, ei⟩
  split
  · have n1 : n = 1 := by scalar_tac
    subst n1
    have la : a.val < asked.val.length := by simp at h2; omega
    obtain ⟨⟨x, s⟩, ix, ep⟩ := spec_imp_exists (Slice.index_usize_spec asked a la)
    simp only [ix, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Glaze.Dealer.copy_set s) fun v ev => ?_
    refine spec_mono (alloc.vec.Vec.push_spec out (x, v) (by simp at h3; omega)) fun r er => ?_
    rw [er, List.drop_eq_getElem_cons (by simpa [asks] using la)]
    simp [owned, asks, ← ep, ev]
  split
  · have n1 : 2 ≤ n := by scalar_tac
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨half, e3⟩
    refine spec_bind (ih i2.val (by omega) a half out (by omega) (by omega) (by omega)) fun o eo => ?_
    have lo : o.val.length ≤ out.val.length + i2.val := by
      have := congrArg List.length eo
      simp only [owned, List.length_map, List.length_append, List.length_take] at this; omega
    refine spec_mono (ih (n - i2.val) (by omega) half b o (by omega) h2 (by simp at h3 ⊢; omega)) fun r er => ?_
    rw [er, eo, List.append_assoc, e3, ← List.drop_drop, show n = i2.val + (n - i2.val) by omega, List.take_add]
    simp
  · have n0 : n = 0 := by scalar_tac
    simp [n0]
variable {s : store.Store} {st : Store} (h : IsRecord s.record st.x) (hi : s.i.val = st.i)
include h
theorem rising_spec (set : Slice Usize) : store.Store.admit_loop ⟨0#usize, set.len⟩ set s.record.s.class true ⦃ b =>
    (b = true ↔ (nats set.val).Pairwise (· < ·) ∧ ∀ x ∈ nats set.val, x < st.c.N) ⦄ := by
  unfold store.Store.admit_loop
  refine spec_mono (index_loop _ (fun k (b : Bool) => b = true ↔ ∀ x < k, (nats set.val)[x]! < st.c.N ∧ (x ≠ 0 → (nats set.val)[x - 1]! < (nats set.val)[x]!))
    (fun b : Bool => b = true ↔ ∀ x < set.val.length, (nats set.val)[x]! < st.c.N ∧ (x ≠ 0 → (nats set.val)[x - 1]! < (nats set.val)[x]!))
    _ _ _ (by simp) (by simp) ?_ ?_) fun b hb => hb.trans ?_
  · intro x it it' b hx e q
    have hx : x.val < set.val.length := by simpa using hx
    simp only [store.Store.admit_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, eu⟩
    have eu : u.val = (nats set.val)[x.val]! := eu ▸ Pingo.Kg.nats_get rfl _ hx
    refine spec_bind h.setup.cls.n fun n hn => ?_
    rw [Nat.forall_lt_succ_right, ← q, ← eu]
    by_cases c : u.val < st.c.N
    swap
    · rw [if_neg (by scalar_tac)]; simp [c]
    rw [if_pos (by scalar_tac)]
    by_cases z : x.val = 0
    · rw [if_pos (by scalar_tac)]; simp [c, z]
    rw [if_neg (by scalar_tac)]
    simp only [bind_assoc]
    step as ⟨j, ej⟩
    step as ⟨v, ev⟩
    step as ⟨w, ew⟩
    have ev : v.val = (nats set.val)[x.val - 1]! := by rw [ev, ← ej]; exact Pingo.Kg.nats_get rfl _ (by omega)
    have ew : w.val = u.val := by rw [ew, eu]; exact Pingo.Kg.nats_get rfl _ hx
    refine ⟨_, rfl, ?_⟩
    simp [c, z, ← ev, UScalar.lt_equiv, ew]
  · intro it it' b e q
    simp only [store.Store.admit_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using q⟩
  · rw [← nats_length set.val]
    generalize nats set.val = l
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    refine ⟨fun z => ⟨fun i hi => ?_, fun x hx => ?_⟩, fun z x hx => ⟨?_, fun x0 => ?_⟩⟩
    · simpa [getElem!_pos l i (by omega), getElem!_pos l (i + 1) hi] using (z (i + 1) hi).2 (by omega)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simpa [getElem!_pos l i hi] using (z i hi).1
    · rw [getElem!_pos l x hx]; exact z.2 _ (List.getElem_mem _)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero x0
      simpa [getElem!_pos l i (by omega), getElem!_pos l (i + 1) hx] using z.1 i hx
include hi
theorem admit_spec (n : U8) (set : Slice Usize) : s.admit n set ⦃ r =>
    r = if h : ∃ y, Admitted st (n.val, nats set.val) y then .Ok h.choose.1 else .Err .Refused ⦄ := by
  have f := h.setup.cls.facts
  have N := f.sizes
  have nm := h.setup.cls.names
  have cu (x) : core.slice.Slice.contains core.cmp.PartialEqUsize set x = ok (decide (x ∈ set.val)) := by
    convert contains_eq core.cmp.PartialEqUsize (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]) set x
  unfold store.Store.admit
  refine spec_bind (Glaze.Wide.row_spec n) fun o ho => ?_
  have is {y} (a : Admitted st (n.val, nats set.val) y) : o = some y.1 := (ho _).2 ⟨(f.rows y a.row.1).1, UScalar.eq_of_val_eq a.row.2⟩
  cases o with
  | none => rw [dif_neg fun ⟨y, a⟩ => by cases is a]; simp [core.option.Option.ok_or, branch_err, residual_err]
  | some row =>
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, cu]
  refine spec_bind (rising_spec h set) fun b hb => ?_
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (by rw [dif_neg fun ⟨y, a⟩ => c (hb.2 ⟨a.set.1, a.below⟩)])
  rename_i c
  obtain ⟨c1, c2⟩ := hb.1 c
  have own : s.i ∈ set.val ↔ st.i ∈ nats set.val := by rw [← hi, Glaze.Start.mem_nats]
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (by rw [dif_neg fun ⟨y, a⟩ => c (by simpa using own.2 a.set.2.1)])
  rename_i c3
  refine spec_bind (Glaze.Start.serves_spec _ row set) fun g hg => ?_
  rw [nm.1, nm.2, mask_word _ fun x hx => (c2 x hx).trans_le (by show st.x.s.c.N ≤ _; omega)] at hg
  split
  swap
  · rename_i c
    suffices z : ¬ ∃ y, Admitted st (n.val, nats set.val) y from (spec_ok _).2 (by rw [dif_neg z])
    rintro ⟨y, a⟩
    refine c (hg.2 ?_)
    cases is a
    refine ⟨List.mem_map_of_mem a.row.1, by simpa using a.set.2.2.1, ?_⟩
    have := a.set.2.2.2.2
    split at this
    exacts [.inl ‹_›, .inr this]
  rename_i c
  obtain ⟨g1, g2, g3⟩ := hg.1 c
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 g1
  have er : y.1 = row := Option.some.inj ((ho _).2 ⟨(f.rows y hy).1, (UScalar.eq_of_val_eq ey).trans ((ho row).1 rfl).2⟩).symm
  have a : Admitted st (n.val, nats set.val) y := by
    refine ⟨⟨hy, by rw [er, ((ho row).1 rfl).2]⟩, c1, own.1 (by simpa using c3), by simpa [er] using g2, fun x hx => by simpa using c2 x (by simpa using hx), ?_⟩
    split
    · rw [List.toFinset_card_of_nodup (c1.imp ne_of_lt), nats_length, g2, ← er]; exact (f.rows y hy).2.2.2.2.2.2
    · exact g3.resolve_left ‹_›
  refine (spec_ok _).2 ?_
  rw [dif_pos ⟨y, a⟩]
  cases is (Exists.choose_spec ⟨y, a⟩)
  rfl
theorem admit_all_does (asked : Slice (U8 × Vec Usize)) (hl : asked.length ≤ 2 ^ 30) : Doing (fun r ys => r.1.val = ys.map (·.1) ∧
    nats r.2.val = (owned asked.val).map (fun a => word a.2.toFinset) ∧ List.Forall₂ (Admitted st) (owned asked.val) ys)
    (s.admit_all asked) ((owned asked.val).mapM st.admit) := by
  intro m
  have f := h.setup.cls.facts
  have N := f.sizes
  have := usize_big
  have ln : (owned asked.val).length = asked.len.val := by simp [owned]
  unfold store.Store.admit_all store.Store.admit_all_loop
  simp only [space_eq, branch_ok, bind_tc_ok]
  rw [Pingo.Kg.mapM_range, ln]
  refine Pingo.mapM_loop _ _ (fun ys t (x : Vec glaze.params.Row × Vec U32) => t = m ∧ x.1.val = ys.map (·.1) ∧
    nats x.2.val = ((owned asked.val).take ys.length).map (fun a => word a.2.toFinset) ∧ List.Forall₂ (Admitted st) ((owned asked.val).take ys.length) ys)
    _ _ _ m ⟨rfl, rfl, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨rows, masks⟩ ys t hk e lk ⟨rfl, h1, h2, h3⟩
    dsimp only at h1 h2
    have hk : k.val < asked.val.length := by simpa using hk
    have l1 : rows.val.length = k.val := by rw [h1, List.length_map, lk]
    have l2 : masks.val.length ≤ k.val := by rw [← nats_length, h2, List.length_map, lk]; exact List.length_take_le ..
    obtain ⟨⟨x, v⟩, ex⟩ : ∃ p, asked.val[k.val] = p := ⟨_, rfl⟩
    have ix : Slice.index_usize asked k = ok (x, v) := by
      obtain ⟨p, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec asked k hk)
      rw [e1, e2, ex]
    have eo : (owned asked.val)[k.val]! = (x.val, nats v.deref.val) := by
      rw [getElem!_pos _ _ (by simpa [owned] using hk)]; simp [owned, ex]
    have tk : (owned asked.val).take (k.val + 1) = (owned asked.val).take k.val ++ [(x.val, nats v.deref.val)] := by
      rw [List.take_succ_eq_append_getElem (by simpa [owned] using hk), ← eo, getElem!_pos]
    simp only [store.Store.admit_all_loop.body, e, ix, bind_tc_ok, uncurry_apply_pair, eo, admit_run st f]
    refine spec_bind (admit_spec h hi x v.deref) ?_
    rintro _ rfl
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact ⟨_, rfl, rfl⟩
    rename_i c
    have a := c.choose_spec
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec rows _ (by simp at hl; omega)) fun r1 e1 => spec_bind (Glaze.Start.mask_spec v.deref) fun w ew => ?_
    refine spec_bind (alloc.vec.Vec.push_spec masks _ (by simp at hl; omega)) fun r2 e2 => (spec_ok _).2 ⟨_, rfl, trivial, by simp [e1, h1], ?_, ?_⟩
    · rw [List.length_append, List.length_singleton, lk, tk, List.map_append, ← lk, ← h2, e2, nats_append, List.map_singleton,
        ← mask_word _ fun x hx => (a.below x hx).trans_le (by show st.x.s.c.N ≤ _; omega), ← ew]; rfl
    · rw [List.length_append, List.length_singleton, lk, tk, ← lk]
      exact List.rel_append h3 (.cons a .nil)
  · rintro it it' ⟨rows, masks⟩ ys t e lk ⟨rfl, h1, h2, h3⟩
    simp only [store.Store.admit_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [lk, ← ln, List.take_length] at h2 h3
    exact ⟨_, rfl, ⟨h1, h2, h3⟩, rfl⟩
end Sto

end Refine.GlazeKeygen
