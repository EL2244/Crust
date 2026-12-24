import Refine.SeedEngineFirm.Proof.Party.Tally
/-! # Firm parties: the list of a tally, and words -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {s : run.firm.State}

theorem not_mem_take {l : List ℕ} (nd : l.Nodup) {i : ℕ} (hi : i < l.length) : l[i] ∉ l.take i := fun c => by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem c
  rw [List.getElem_take] at e
  have := (List.Nodup.getElem_inj_iff nd).1 e
  simp at hk; omega
theorem besides_eq (U j : ℕ) : besides U j = (listed U).erase j := rfl
/-- The members before rank i that are not j. -/
theorem idx_besides {U j i : ℕ} (hi : i < (listed U).length) (ne : (listed U)[i] ≠ j) :
    (besides U j).idxOf (listed U)[i] = (((listed U).take i).erase j).length := by
  have nd := listed_nodup U
  rw [besides_eq]
  generalize listed U = l at *
  have e : l = l.take i ++ l[i] :: l.drop (i + 1) := by simp
  have no := not_mem_take nd hi
  by_cases c : j ∈ l.take i
  · conv_lhs => arg 2; rw [e, List.erase_append_left _ c]
    rw [List.idxOf_append_of_notMem fun h => no (List.mem_of_mem_erase h), List.idxOf_cons_self]; rfl
  · conv_lhs => arg 2; rw [e, List.erase_append_right _ c, List.erase_cons_tail (by simpa using ne)]
    rw [List.idxOf_append_of_notMem no, List.erase_of_not_mem c]; simp
theorem erase_take_succ {l : List ℕ} (nd : l.Nodup) {j i : ℕ} (hi : i < l.length) :
    ((l.take (i + 1)).erase j).length = ((l.take i).erase j).length + if l[i] = j then 0 else 1 := by
  have no := not_mem_take nd hi
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  by_cases c : j ∈ l.take i
  · rw [List.erase_append_left _ c, if_neg fun e : l[i] = j => no (e ▸ c)]; simp
  · rw [List.erase_append_right _ c]; split <;> simp_all [List.erase_of_not_mem] <;> omega

theorem entries_spec (W : Words64) {U : ℕ} (all : Slice Usize) (me : Usize) (own list : Slice U8) (ha : nats all.val = listed U)
    (hm : me.val ∈ listed U) (hl : list.val.length = own.val.length * ((listed U).length - 1)) :
    run.firm.entries all me own list ⦃ o => o.val.map (bytes ·.val) = withOwn U me.val own.val.length (bytes own.val) (bytes list.val) ⦄ := by
  have um := umax W
  have la : all.val.length = (listed U).length := by rw [← ha, nats_length]
  have l32 : (listed U).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  have whole : ((listed U).erase me.val).length = (listed U).length - 1 := List.length_erase_of_mem hm
  unfold run.firm.entries run.firm.entries_loop
  refine index_loop _ (fun k (a : alloc.vec.Vec (alloc.vec.Vec U8) × Usize) =>
    a.1.val.map (bytes ·.val) = (withOwn U me.val own.val.length (bytes own.val) (bytes list.val)).take k ∧ a.1.val.length = k ∧
      a.2.val = own.val.length * (((listed U).take k).erase me.val).length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, a⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < all.val.length := by simpa using hi
    have hi' : i.val < (listed U).length := la ▸ hi
    have nx := erase_take_succ (listed_nodup U) (j := me.val) hi'
    have le : (((listed U).take (i.val + 1)).erase me.val).length ≤ (listed U).length - 1 :=
      whole ▸ ((List.take_sublist _ _).erase _).length_le
    simp only [run.firm.entries_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    have q : j.val = (listed U)[i.val] := by simp [← ha, nats, hj]
    simp only at h1 h2 h3
    split
    · rename_i c
      step as ⟨v, hv⟩
      step as ⟨o', ho⟩
      have c : (listed U)[i.val] = me.val := by rw [← q, c]
      refine ⟨_, rfl, ?_, by simp [ho, h2], by rw [nx, if_pos c]; exact h3⟩
      simp [ho, h1, hv, List.take_add_one, withOwn, hi', c]
    · rename_i c
      have c : (listed U)[i.val] ≠ me.val := fun e => c (UScalar.eq_of_val_eq (q.trans e))
      rw [if_neg c] at nx
      have fit : a.val + own.val.length ≤ list.val.length := by rw [h3, hl, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      have := list.property
      step as ⟨b, hb⟩
      step as ⟨p, hp, hp'⟩
      step as ⟨v, hv⟩
      step as ⟨o', ho⟩
      step as ⟨b', hb'⟩
      refine ⟨_, rfl, ?_, by simp [ho, h2], by simp only [hb', nx, h3, Slice.len_val, Slice.length]; ring⟩
      simp only [ho, List.map_append, h1, List.take_add_one, withOwn, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
        if_neg c, idx_besides hi' c, ← h3, Option.toList_some, List.map_cons, List.map_nil, hv, hp, piece]
      simp [List.slice, hb, bytes_take, bytes_drop]
  · rintro it it' ⟨o, a⟩ e ⟨h1, -⟩
    simp only [run.firm.entries_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [withOwn, la])]⟩

theorem tally_ok {rings : List Ring} (h : TallyRings rings) : (∀ a ∈ rings, CheckRing a) ∧ rings.length < cap := by
  obtain ⟨n, n1, n2, nd, h⟩ := h
  refine ⟨fun a ha => ?_, lt_of_le_of_lt (nd.subperm h).length_le (by simp [cap_eq])⟩
  have := h a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl <;> simp [CheckRing, n1, n2]

theorem take_list_spec (B : Below) (W : Words64) (R : Acts r x) (rings : Slice Ring) (list : Slice U8) (hr : TallyRings rings.val) :
    run.firm.Run.take_list r rings list ⦃ b r' => (b = true ↔ x.Passes rings.val (bytes list.val)) ∧ Acts r' { x with tally := none } ⦄ := by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  have um := umax W
  have A := R.tally e (p := none) .none
  unfold run.firm.Run.take_list firm.rule.COMMIT
  step as ⟨u, hu⟩
  simp only [holds_eq, state_mut_eq e, bind_tc_ok, Std.uncurry_apply_pair, core.option.Option.take, Member.Passes]
  have T := S.tally
  generalize hp : s.pending = p at T
  generalize hy : x.tally = y at T
  cases T with
  | none => simpa using A
  | @some p y T =>
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := T
    have pl : p.entry.val.length = y.entry.length := by rw [← t3, bytes_length]
    have pp : r.plan.parties.preparers.val = preparers x.plan := by rw [R.fixed.1]; rfl
    have m := R.bounds.1
    have l1 := List.length_pos_of_mem m
    have l32 : (listed (preparers x.plan)).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', ← t5]
    step as ⟨all, ha⟩
    have la : all.val.length = (listed (preparers x.plan)).length := by rw [← pp, ← ha, nats_length]
    cases rv : p.revealed
    · simpa using A
    simp only [if_true, true_and]
    step as ⟨a, h1⟩
    have : p.entry.val.length * a.val ≤ 2 ^ 32 * 32 := Nat.mul_le_mul (by rw [cap_eq] at t6; omega) (by simp at h1; omega)
    step as ⟨b, h2⟩
    have hb : b.val = y.entry.length * ((listed (preparers x.plan)).length - 1) := by simp [h2, h1, pl, la]
    split
    · rename_i c
      have c : list.val.length ≠ b.val := by simpa [nums] using c
      simpa [← hb, c] using A
    rename_i c
    have c : list.val.length = b.val := by simpa [nums] using c
    step with entries_spec W (U := preparers x.plan) all.deref r.me p.entry.deref list (by rw [deref_val, ha, pp]) (R.fixed.2.1 ▸ m)
      (by rw [deref_val, c, hb, pl]) as ⟨en, he⟩
    simp only [deref_val, pl, t3, R.fixed.2.1] at he
    have le : en.val.length = (listed (preparers x.plan)).length := by simpa [withOwn] using congrArg List.length he
    step with ((B.commits W).2 p.«name» p.view r.me r.me list).2.2.2.2 r.plan.parties.preparers en.deref
      (by simp [le, pp, listed_length]) as ⟨g, hg⟩
    step with core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
      (fun a b => (array_eq a b).trans (congrArg ok (decide_eq_decide.2 Iff.rfl))) as ⟨z, hz⟩
    have zip : List.zipWith (fun j e => commitOf (bytes p.«name».val) (bytes p.view.val) j (bytes e.val)) (listed (preparers x.plan)) en.val =
        List.zipWith (commitOf y.label y.view) (listed (preparers x.plan)) (en.val.map (bytes ·.val)) := by
      rw [List.zipWith_map_right, t1, t2]
    rw [deref_val, pp, zip, he, t1, t2] at hg
    have same : some g = p.root ↔ y.root = some (bytes g.val) := by
      rw [← t4]; cases p.root <;> simp [bytes_inj, eq_comm]
      exact ⟨fun h => by rw [h], fun h => Std.Array.ext _ _ h.symm⟩
    rw [← hg, ← same, bytes_length, c, hb]
    split
    · rename_i ok'
      have ok' : some g = p.root := by simpa [hz] using ok'
      step with (B.entries W rings (tally_ok hr).1 (tally_ok hr).2).2 en.deref hr as ⟨o, ho⟩
      rw [deref_val, show (en.val.mapM fun e => entryOf rings.val (bytes e.val)) = (en.val.map (bytes ·.val)).mapM (entryOf rings.val) by
        rw [List.mapM_map]; rfl, he] at ho
      generalize List.mapM (entryOf rings.val) _ = w at ho
      cases o <;> cases w <;> simp only [Matches, orElse] at ho
      · rename_i u v
        cases u <;> simp_all
      · simpa [ok'] using A
    · rename_i no
      have no : ¬ some g = p.root := by simpa [hz] using no
      simpa [no] using A

end Refine.SeedEngineFirm.Proof
