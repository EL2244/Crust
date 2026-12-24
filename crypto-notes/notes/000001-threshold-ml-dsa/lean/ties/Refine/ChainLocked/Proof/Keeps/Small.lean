import Refine.ChainLocked.Proof.Boards
/-! # The small calls on the records -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest ascii faults quorum epochOf IsLast)
open Refine.Chain (dig num toHeader toCommittee toProposal Formed)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be numberAt readTerms readCard newMembers vouchBody)
open Refine.RangeKeys (Wide Gives A64 sto sfrom srange vext aext sidx)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps
open alloc.collections.btree.map (BTreeMap)

theorem key_dig (x : A48) : key x = recordsOf.numbersOf (dig x).1 := by
  simp [key_array, recordsOf.numbersOf, dig, bytes, Function.comp_def]
theorem numbers_inj {x y : Bytes} : recordsOf.numbersOf x = recordsOf.numbersOf y ↔ x = y :=
  (List.map_injective_iff.2 Fin.val_injective).eq_iff
theorem blocks_dig (r : record.Records) (x : A48) : (recordsOf r).blocks (dig x).1 = (look r.blocks.items (key x)).map afterOf := by
  rw [key_dig]; rfl
theorem funOf_put {ty V W} (f : V → W) {m m' : BTreeMap (UScalar ty) V Global} {k v} (h : m'.items = Maps.put m.items k v) :
    funOf f m' = fun j => if j = k.val then some (f v) else funOf f m j := by
  funext j; rw [funOf, h, look_put, key_scalar]; split <;> rfl
theorem funOf_drop {ty V W} (f : V → W) {m m' : BTreeMap (UScalar ty) V Global} {k : ℕ} (h : m'.items = Maps.drop m.items k) :
    funOf f m' = fun j => if j = k then none else funOf f m j := by
  funext j; rw [funOf, h, look_drop]; split <;> rfl
theorem funOf_keep {V W} (f : V → W) {m m' : BTreeMap U64 V Global} {least stop}
    (h : m'.items = m.items.filter fun x => Inside least stop x.1.val) :
    funOf f m' = fun j => if Inside least stop j then funOf f m j else none := by
  funext j; rw [funOf, h]; erw [look_filter (Inside least stop)]; split <;> rfl
theorem board_inj {a b : record.Board} : boardOf a = boardOf b ↔
    a.retired = b.retired ∧ a.running.val = b.running.val ∧ a.next.val = b.next.val := by
  simp only [boardOf, bytesOf, Board.mk.injEq, bytes_inj]; tauto
@[step] theorem board_eq_spec (a b : record.Board) :
    record.Board.Insts.CoreCmpPartialEqBoard.eq a b ⦃ r => r = true ↔ boardOf a = boardOf b ⦄ := by
  unfold record.Board.Insts.CoreCmpPartialEqBoard.eq bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq
  rw [board_inj]
  by_cases p : a.retired = b.retired <;> by_cases q : a.running.val = b.running.val <;> simp [p, q]

theorem found_spec (height : U64) (stored) :
    record.found height stored ⦃ r => (r.1.val, boardOf r.2) = found height.val (stored.map storedOf) ⦄ := by
  unfold record.found
  rcases stored with _ | ⟨a, before, after⟩
  · step as ⟨b, hb⟩
    simp [found, hb]
  · simp only [uncurry_apply_pair, Option.map_some, storedOf, found]
    split
    · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])
theorem below_spec (e : U64) (signs served : Bool) (h : e.val + 1 < 2 ^ 64) :
    record.below e signs served ⦃ r => r.val = Spec.below e.val signs served ⦄ := by
  unfold record.below Spec.below
  cases signs
  · simp [core.num.U64.MAX, U64.rMax]
  · simp only [if_true, lift, bind_tc_ok]
    have v : (core.convert.num.FromU64Bool.from (decide ¬ served = true)).val = if served then 0 else 1 := by cases served <;> rfl
    refine spec_mono (U64.add_spec (by rw [v]; split <;> scalar_tac)) fun r hr => by rw [hr, v]

variable [X : Ext]
theorem fits_spec (L height a : U64) (hL : 2 ≤ L.val) (h : height.val + 1 < 2 ^ 64) (ha : a.val + 1 < 2 ^ 64) :
    record.fits L height a ⦃ b => b = true ↔ Fits L.val height.val a.val ⦄ := by
  unfold record.fits Fits
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨e, he⟩
  have : e.val * L.val ≤ j.val := by rw [he, epochOf]; exact Nat.div_mul_le_self _ _
  step as ⟨m, hm⟩
  rw [← hj, ← he, ← hm, ← hi]
  split
  · step as ⟨k, hk⟩
    simp only [decide_eq_true_eq]; scalar_tac
  · exact (spec_ok _).2 ⟨nofun, fun w => by have := w.1; scalar_tac⟩

omit X in
theorem find_spec (kept : Slice _) (tab : A64) :
    record.find kept tab ⦃ r => r.map (·.val) = kept.val.findIdx? (·.1.val.tab = tab) ⦄ := by
  have l : record.find_loop kept tab 0#usize ⦃ a => a.val = kept.val.findIdx (·.1.val.tab = tab) ⦄ := by
    unfold record.find_loop
    refine loop.spec_decr_nat (fun a => kept.val.length - a.val) (fun a => a.val ≤ kept.val.findIdx (·.1.val.tab = tab)) _ _ _ ?_ (by simp)
    intro a ha
    have top := List.findIdx_le_length (p := (·.1.val.tab = tab)) (xs := kept.val)
    unfold record.find_loop.body
    dsimp only
    split
    · have lt : a.val < kept.val.length := by scalar_tac
      step with Slice.index_usize_spec as ⟨t, z, ht⟩
      simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, array_ne]
      split
      · step as ⟨b, hb⟩
        refine ⟨?_, by omega⟩
        by_contra c
        have e : a.val = kept.val.findIdx (·.1.val.tab = tab) := by omega
        have := List.findIdx_getElem (p := (·.1.val.tab = tab)) (xs := kept.val) (w := e ▸ lt)
        simp only [← e, ← ht] at this
        simp_all
      · refine (spec_ok _).2 (le_antisymm ha ?_)
        by_contra c
        have := List.not_of_lt_findIdx (p := (·.1.val.tab = tab)) (xs := kept.val) (i := a.val) (by omega)
        simp only [← ht] at this
        simp_all
    · exact (spec_ok _).2 (by scalar_tac)
  unfold record.find
  step with l as ⟨a, ha⟩
  rw [List.findIdx?_eq_guard_findIdx_lt, ← ha]
  split
  · exact (spec_ok _).2 (by simp [Option.guard]; scalar_tac)
  · exact (spec_ok _).2 (by simp [Option.guard]; scalar_tac)

omit X in
theorem recall_spec (r : record.Records) (hr : RecordsGood r) (card : Slice U8) : r.recall card ⦃ z =>
    recordsOf z = { recordsOf r with cards := Records.withCard (recordsOf r).cards (bytesOf card) } ∧ RecordsGood z ⦄ := by
  unfold record.Records.recall
  step as ⟨s, hs⟩
  step with served_spec as ⟨o, ho⟩
  rw [hs] at ho
  unfold Records.withCard
  rw [← ho]
  rcases o with _ | e
  · exact (spec_ok _).2 ⟨by simp, hr⟩
  have := hr.2.1
  step as ⟨b, hb⟩
  step as ⟨_, m, _, hm⟩
  refine ⟨?_, hr.1, hm ▸ this.put _ _, hr.2.2⟩
  simp only [recordsOf, funOf_put _ hm, hb, Option.map_some, Option.some.injEq, eq_comm (a := e.val)]

omit X in
theorem records_new_spec (stored) :
    record.Records.new stored ⦃ r => recordsOf r = .new (stored.map storedOf) ∧ RecordsGood r ⦄ := by
  unfold record.Records.new
  step as ⟨bl, hbl⟩
  step as ⟨cs, hcs⟩
  step as ⟨b, hb⟩
  have g : RecordsGood ⟨bl, none, cs, (0#u64, b), none⟩ := ⟨by simp [hbl], by simp [hcs], by simp⟩
  have e : recordsOf ⟨bl, none, cs, (0#u64, b), none⟩ = .new none := by
    simp only [recordsOf, Records.new, hbl, hb, look_nil]
    congr 1
    funext k; simp [funOf, hcs]
  rcases stored with _ | ⟨a, before, after⟩
  · exact (spec_ok _).2 ⟨e, g⟩
  simp only [uncurry_apply_pair]
  step with recall_spec _ g as ⟨r1, e1, g1⟩
  step with recall_spec _ g1 as ⟨r2, e2, g2⟩
  step with recall_spec _ g2 as ⟨r3, e3, g3⟩
  refine spec_mono (recall_spec _ g3 _) fun r ⟨e4, g4⟩ => ⟨?_, g4⟩
  rw [e4, e3, e2, e1, e]; rfl

variable (r : record.Records) (hr : RecordsGood r)
include hr
theorem note_record_spec (x : A48) (height : U64) (b : record.Board) (locked : Bool) : r.note x height b locked ⦃ z =>
    recordsOf z = (recordsOf r).note (dig x).1 ⟨height.val, boardOf b, locked⟩ ∧ RecordsGood z ⦄ := by
  have := hr.1
  unfold record.Records.note
  step as ⟨_, m, _, hm⟩
  refine ⟨?_, hm ▸ this.put _ _, hr.2⟩
  simp only [recordsOf, Records.note, hm]
  congr 1
  funext y
  rw [look_put, key_dig, Function.update_apply]
  by_cases c : y = (dig x).1 <;> simp [c, numbers_inj, afterOf]

theorem locked_spec (x : Slice U8) : r.locked x ⦃ b => b = true ↔ (recordsOf r).Locked (bytesOf x) ⦄ := by
  have := hr.1
  have d := Refine.Chain.DIGEST_val
  unfold record.Records.locked Records.Locked
  dsimp only
  split
  · refine (spec_ok _).2 ⟨nofun, fun ⟨a, ha, _⟩ => ?_⟩
    by_contra
    have n : look r.blocks.items (recordsOf.numbersOf (bytesOf x)) = none := look_eq_none.2 fun y _ e => by
      have := congrArg List.length e
      simp [key_array, recordsOf.numbersOf] at this
      scalar_tac
    simp [recordsOf, n] at ha
  · step as ⟨a, ha⟩
    step as ⟨o, ho⟩
    have : bytesOf x = (dig a).1 := by
      show _ = bytes a.val
      rw [ha, List.drop_zero, List.take_of_length_le (by scalar_tac)]
    rw [this, blocks_dig, ← ho]
    cases o <;> simp [afterOf]

end Refine.ChainLocked
