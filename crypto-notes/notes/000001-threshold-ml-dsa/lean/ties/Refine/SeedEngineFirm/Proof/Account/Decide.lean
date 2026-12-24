import Refine.SeedEngineFirm.Statement.Account
import Refine.SeedEngineFirm.Proof.Fit
import Refine.SeedEngineFirm.Proof.Base
import Refine.SeedEngineFirm.Proof.Tally.Entries
import Refine.SeedEngineFirm.Proof.Mirror.Blanks
import Mathlib.Combinatorics.Colex
/-! # The decision of an account -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Decide
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Fit
open Common (Bytes)
open seed_engine.firm.account.holder (Heard)
open seed_engine.firm.account.prover (Account)

theorem val_of_members (U : U32) {s : Finset ℕ} (h : members U.val = s) : U.val = ∑ l ∈ s, 2 ^ l := Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 <| by
  rw [← Nat.mem_bitIndices (n := ∑ l ∈ s, 2 ^ l), ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow, ← h, mem_members]
  exact ⟨fun c => ⟨(Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit c).trans_lt U.hBounds), c⟩, And.right⟩
theorem mapM_none {α β : Type} {f : α → Option β} {l : List α} {a} (ha : a ∈ l) (h : f a = none) : l.mapM f = none := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | m
    · simp [h]
    · cases e : f b <;> simp [e, ih m]
/-- The values in the first answer of holder l. -/
def said (rings : List program.Ring) (L : List (ℕ × Bytes)) (l : ℕ) : Option (Option (List Vec)) :=
  (L.find? (·.1 = l)).map fun a => if a.2.length = eachBytes rings then eachOf rings a.2 else none
theorem said_next (rings L a l) : said rings (L ++ [a]) l = (said rings L l).or (said rings [a] l) := by
  simp only [said, List.find?_append, Option.map_or]
/-- The holders other than j whose first answer meets p. -/
def whose (n j : ℕ) (rings : List program.Ring) (L : List (ℕ × Bytes)) (p : Option (List Vec) → Prop) : Finset ℕ :=
  {l ∈ range n | l ≠ j ∧ ∃ v ∈ said rings L l, p v}
theorem mem_whose {n j rings L p l} : l ∈ whose n j rings L p ↔ l < n ∧ l ≠ j ∧ ∃ v, said rings L l = some v ∧ p v := by simp [whose]
/-- What the code holds after the answers L. -/
structure Holds (n j : ℕ) (rings : List program.Ring) (h : Heard) (L : List (ℕ × Bytes)) : Prop where
  size : h.«by».val.length = n
  holders : members h.holders.val = insert j (whose n j rings L (·.isSome))
  named : members h.named.val = whose n j rings L (· = none)
  values : ∀ l < n, l ≠ j → ∀ v, said rings L l = some (some v) → AreEach rings h.«by».val[l]! v
variable {n j : ℕ} {rings : List program.Ring} {h : Heard} {L L' : List (ℕ × Bytes)}
theorem Holds.same (k : Holds n j rings h L) (e : ∀ l < n, l ≠ j → said rings L' l = said rings L l) : Holds n j rings h L' :=
  have same (p) : whose n j rings L p = whose n j rings L' p := Finset.ext fun l => by
    simp only [mem_whose]; exact and_congr_right fun a => and_congr_right fun b => by rw [e l a b]
  ⟨k.size, same _ ▸ k.holders, same _ ▸ k.named, fun l a b v c => k.values l a b v (e l a b ▸ c)⟩

theorem take_spec (W : Words64) (c : Usize) (rs : Slice program.Ring) (l : Usize) (b : Slice U8) (hn : c.val ≤ 32) (hr : ∀ r ∈ rs.val, CheckRing r)
    (hl : rs.val.length < 2 ^ 48) (k : Holds c.val j rs.val h L) : Heard.take h c rs l b ⦃ r => Holds c.val j rs.val r (L ++ [(l.val, bytes b.val)]) ⦄ := by
  have other (q) (ne : q ≠ l.val) : said rs.val (L ++ [(l.val, bytes b.val)]) q = said rs.val L q := by simp [said, ne.symm]
  unfold Heard.take
  split <;> rename_i c1
  swap
  · exact (spec_ok _).2 (k.same fun q lt _ => other q (by scalar_tac))
  have lt : l.val < c.val := by scalar_tac
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨z, hz⟩
  have bit := bit_one ha hz
  have mem : i.val.testBit l.val = true ↔ l.val = j ∨ (said rs.val L l.val).isSome := by
    have := (mem_members (U := i.val) (j := l.val)).symm
    rw [and_iff_right (by omega), hi, UScalar.val_or, members_or, k.holders, k.named] at this
    rw [hi, UScalar.val_or, this]
    simp only [mem_union, mem_insert, mem_whose]
    by_cases e : l.val = j <;> rcases said rs.val L l.val with _ | _ | _ <;> simp [e, lt]
  split <;> rename_i c2
  swap
  · refine (spec_ok _).2 (k.same fun q _ ne => ?_)
    by_cases e : q = l.val
    · have := (mem.1 (by by_contra g; exact c2 (UScalar.eq_of_val_eq (by rw [bit, Bool.eq_false_iff.2 g]; rfl)))).resolve_left (e ▸ ne)
      rw [said_next, e, Option.or_of_isSome this]
    · exact other q e
  have new : l.val ≠ j ∧ said rs.val L l.val = none := by
    have : ¬ i.val.testBit l.val = true := fun g => by simp [c2, g] at bit
    simpa [mem] using this
  have here : said rs.val (L ++ [(l.val, bytes b.val)]) l.val = some (if (bytes b.val).length = eachBytes rs.val then eachOf rs.val (bytes b.val) else none) := by
    rw [said_next, new.2]; simp [said]
  have read : firm.account.holder.values rs b ⦃ r => Matches (AreEach rs.val) r
      (orElse .Malformed (if (bytes b.val).length = eachBytes rs.val then eachOf rs.val (bytes b.val) else none)) ⦄ := by
    unfold firm.account.holder.values
    step with elements_spec W rs hr hl as ⟨e, he⟩
    split
    · rw [if_neg (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
    · rw [if_pos (by rw [bytes_length]; scalar_tac)]; exact Entries.each_spec W rs hr b (by scalar_tac)
  step with read as ⟨r, hr'⟩
  generalize (if (bytes b.val).length = eachBytes rs.val then eachOf rs.val (bytes b.val) else none) = o at here hr'
  have grown (p : Option (List Vec) → Prop) : whose c.val j rs.val (L ++ [(l.val, bytes b.val)]) p =
      whose c.val j rs.val L p ∪ if p o then {l.val} else ∅ := by
    ext q
    by_cases e : q = l.val
    · subst e; by_cases g : p o <;> simp [mem_whose, here, new.1, new.2, lt, g]
    · by_cases g : p o <;> simp [mem_whose, other q e, e, g]
  have size := k.size
  cases o <;> rcases matches_cases hr' with ⟨x, rfl, e⟩ | ⟨x, v, rfl, e, each⟩ <;> cases e
  · step as ⟨s, hs⟩
    simp only [Std.lift, bind_tc_ok, spec_ok]
    refine ⟨k.size, by rw [grown, k.holders]; simp, by rw [grown, UScalar.val_or, members_or, k.named, shift_one (by omega) hs]; simp, fun q a b v c => ?_⟩
    exact k.values q a b v (other q (fun e => by simp [e, here] at c) ▸ c)
  · step as ⟨_, back, _, hb⟩
    step as ⟨s, hs⟩
    simp only [Std.lift, bind_tc_ok, spec_ok]
    refine ⟨by simp [hb, k.size], by rw [grown, UScalar.val_or, members_or, k.holders, shift_one (by omega) hs]; simp [insert_union],
      by rw [grown, k.named]; simp, fun q a b v c => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    by_cases e : q = l.val
    · subst e
      obtain rfl : _ = v := by simpa [here] using c
      rwa [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
    · simpa [List.getElem!_eq_getElem?_getD, Ne.symm e] using k.values q a b v (other q e ▸ c)

theorem decides : Decides := by
  intro W t a answers hv few hj _ sub
  have s := sizes hv
  have := umax W
  have check (r) (m : r ∈ a.rings.val) : CheckRing r ∧ Served r ∧ r ≠ .Bit ∧ ∀ n, r ≠ .Z n := by
    have := sub.subset m
    simp only [accountRings, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [CheckRing, Served]
  have len : a.rings.val.length ≤ 6 := sub.length_le
  generalize hL : (answers.val.map fun x => (x.1.val, bytes x.2.val)) = L
  have heard : Heard.of t.n a answers ⦃ h => Holds t.n.val a.j.val a.rings.val h L ⦄ := by
    unfold Heard.of Heard.of_loop
    step as ⟨u, hu⟩
    have empty : firm.account.holder.empty t.n ⦃ v => v.val.length = t.n.val ⦄ := by
      unfold firm.account.holder.empty firm.account.holder.empty_loop
      refine spec_mono (list_loop _ (fun _ => ()) (fun _ => ()) (fun _ => True) t.n _ rfl ?_ fun it it' x e => by simp [firm.account.holder.empty_loop.body, e])
        fun r k => by simpa using congrArg List.length k.1
      intro i it it' x hi e lx
      simp only [firm.account.holder.empty_loop.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      exact ⟨_, _, rfl, hy⟩
    step with empty as ⟨v, lv⟩
    refine index_loop _ (fun i h => Holds t.n.val a.j.val a.rings.val h (L.take i)) _ _ _ _ (by simp)
      ⟨lv, by simp [whose, said, shift_one (by omega) hu], by simp [whose, said, members_zero], by simp [said]⟩ ?_ ?_
    · intro i it it' h hi e k
      have hi : i.val < answers.val.length := by simpa using hi
      simp only [Heard.of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨l, _, h1⟩
      step as ⟨_, b, h2⟩
      step with take_spec W t.n a.rings.deref l b.deref (by omega) (fun r m => (check r (by simpa using m)).1) (by simp; omega) (deref_val _ ▸ k) as ⟨r, hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa [← hL] using hi)]
      simp only [← hL, List.getElem_map, deref_val] at hr ⊢
      rwa [← (Prod.ext_iff.1 h1).1, ← (Prod.ext_iff.1 h2).2]
    · intro it it' h e k
      simp only [Heard.of_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← hL])] at k⟩
  unfold firm.account.holder.decide
  step with heard as ⟨h, k⟩
  have inn : members h.holders.val ⊆ range t.n.val := k.holders ▸ insert_subset (mem_range.2 hj) fun _ m => mem_range.2 (mem_whose.1 m).1
  let f (i : ℕ) := agreed t a.rings.val[i]! 1 h.holders.val fun l => if l = a.j.val then .zero a.rings.val[i]! 1 else ((said a.rings.val L l).join.getD [])[i]!
  have off : Heard.off h t a ⦃ r => r.map (·.val) = ((List.range a.rings.val.length).mapM f).map (·.foldl (fun U S => U ||| (h.holders.val - S)) 0) ⦄ := by
    unfold Heard.off Heard.off_loop
    step as ⟨list, hlist⟩
    refine span_loop stepsSize _ (fun i (x : U32) => ∃ l, (List.range i).mapM f = some l ∧ x.val = l.foldl (fun U S => U ||| (h.holders.val - S)) 0) _ _ _ _
      ⟨[], rfl, rfl⟩ ?_ ?_
    · rintro i it it' x - hi e ⟨l, l1, l2⟩
      have hi : i.val < a.rings.val.length := by simpa using hi
      have ring := check _ (at_mem hi)
      have points : Heard.points h a list.deref i ⦃ d => ArePoints t a.rings.val[i.val]! 1 h.holders.val d.val
          fun l => if l = a.j.val then .zero a.rings.val[i.val]! 1 else ((said a.rings.val L l).join.getD [])[i.val]! ⦄ := by
        unfold Heard.points Heard.points_loop
        refine part_loop _ (fun M (d : alloc.vec.Vec store.Data) => List.Forall₂ (fun z l =>
          let y := if l = a.j.val then Vec.zero a.rings.val[i.val]! 1 else ((said a.rings.val L l).join.getD [])[i.val]!
          IsVec (degreeOf t) (degreeOf t) a.rings.val[i.val]! 1 z y ∧ y.There) d.val M) _ hlist subset_rfl _ (by simp) _ .nil ?_ ?_
        · intro q it it' d M k1 _ _ m l32 e hd
          simp only [Heard.points_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at list.deref q (by simpa using k1), deref_val, (mem_members.1 m).2, if_true]
          generalize list.val[q.val]! = l at m ⊢
          have point : Heard.point h a l i ⦃ z => let y := if l.val = a.j.val then .zero a.rings.val[i.val]! 1 else ((said a.rings.val L l.val).join.getD [])[i.val]!
              IsVec (degreeOf t) (degreeOf t) a.rings.val[i.val]! 1 z y ∧ y.There ⦄ := by
            unfold Heard.point
            simp only [alloc.vec.Vec.index_slice_index, vec_at a.rings i hi, bind_tc_ok, UScalar.eq_equiv]
            split <;> rename_i c
            · refine spec_mono (Mirror.zeros_spec W _ 1#usize 1#usize 2 (by decide) (Entries.check_ok ring.1) ring.2.1 (by decide)) fun z hz =>
                ⟨hz.1.other ring.2.2.1 _ _ ring.2.2.2, ?_⟩
              cases a.rings.val[i.val]! <;> exact nofun
            · obtain ⟨lt, -, o, e, some⟩ := by simpa only [k.holders, mem_insert, c, false_or, mem_whose] using m
              obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 some
              have each := k.values _ lt c v e
              have has : (v[i.val]!).There := by
                obtain ⟨x, -, ex⟩ := Option.map_eq_some_iff.1 e
                split at ex
                · have := (List.forall₂_iff_get.1 (Entries.has_of_each (fun r m => (check r m).1) ex)).2 i.val hi (each.2.1 ▸ hi)
                  rw [getElem!_pos v _ (each.2.1 ▸ hi)]; exact this.there
                · cases ex
              have one := each.2.2 i.val (each.1 ▸ hi)
              rw [← getElem!_pos (h.«by».val[l.val]!).val _ (each.1 ▸ hi)] at one
              rw [vec_at _ l (k.size ▸ lt), bind_tc_ok, vec_at _ i (each.1 ▸ hi), bind_tc_ok, copy_eq _ fun x c => ring.2.1.2 (by
                rw [c] at one; cases g : v[i.val]! <;> rw [g] at one <;> first | exact one.1 | exact one.elim), spec_ok, show said _ L l.val = _ from e]
              exact ⟨one.other ring.2.2.1 _ _ ring.2.2.2, has⟩
          step with point as ⟨z, z1, z2⟩
          step with alloc.vec.Vec.push_spec d z (by rw [hd.length_eq]; omega) as ⟨w, hw⟩
          exact ⟨_, rfl, hw ▸ List.rel_append hd (.cons ⟨z1, z2⟩ .nil)⟩
        · intro it it' d e hd
          simp only [Heard.points_loop.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, hd⟩
      simp only [Heard.off_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at a.rings i hi]
      step with points as ⟨d, hd⟩
      step with (fitCalls_holds W t _ 1#usize h.holders d.deref _ ⟨hv, lt_of_members h.holders.hBounds inn, ⟨Entries.check_ok ring.1, ring.2.1⟩, by decide,
        small_count⟩ (by rw [deref_val]; exact hd)).2.2.2 (by have := card_le_card inn; simp at this; omega) as ⟨o, ho⟩
      replace ho : o.map (·.val) = f i.val := ho
      cases o with
      | none =>
        simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
        exact .inr ⟨_, rfl, by rw [mapM_none (List.mem_range.2 hi) ho.symm]; rfl⟩
      | some S =>
        have inside : S.val &&& h.holders.val = S.val := by
          have e := ho.symm
          simp only [f, agreed, Option.map_some, Option.dite_none_right_eq_some, Option.some.injEq] at e
          obtain ⟨q, e⟩ := e
          exact e ▸ q.choose_spec.1.1
        simp only [branch_some, bind_tc_ok, Std.lift, spec_ok]
        exact .inl ⟨_, rfl, l ++ [S.val], by simp [List.range_succ, List.mapM_append, l1, ← ho],
          by rw [UScalar.val_or, and_not rfl rfl inside, List.foldl_concat, l2]⟩
    · rintro it it' x e ⟨l, l1, l2⟩
      simp only [Heard.off_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp at l1; simp [l1, l2]⟩
  step with off as ⟨o, ho⟩
  have eH := val_of_members _ k.holders
  rw [sum_insert (by simp [mem_whose]), add_comm] at eH
  have eN := val_of_members _ k.named
  have e : decided t a.j.val a.rings.val L = ((List.range a.rings.val.length).mapM f).elim (none, h.named.val) fun l =>
      let off := l.foldl (fun U S => U ||| (h.holders.val - S)) 0; (some (!off.testBit a.j.val), h.named.val ||| off) := by
    simp only [f, eH, eN]; rfl
  rw [e]
  cases o <;> cases g : (List.range a.rings.val.length).mapM f <;> rw [g] at ho
  · exact (spec_ok _).2 rfl
  · cases ho
  · cases ho
  · replace ho := Option.some.inj ho
    step as ⟨i, hi⟩
    step as ⟨b, hb⟩
    have bit := bit_one hi hb
    simp only [Std.lift, bind_tc_ok, spec_ok, Option.elim_some, UScalar.val_or, ← ho, UScalar.eq_equiv, bit]
    congr 2
    cases Nat.testBit _ _ <;> rfl

end Refine.SeedEngineFirm.Proof.Decide
