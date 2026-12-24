import Refine.Frazil.Statement.Party
import Refine.Frazil.Proof.Stock
import Refine.Frazil.Proof.Profile.Calls
import Refine.Frazil.Proof.View.Digests
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party)
open frazil.stock (Held Mark)

theorem eq_of_spec {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := (spec_imp_exists h).elim fun _ h => h.2 ▸ h.1
theorem holds_ok {r : Result U64} (h : r ⦃ _ => True ⦄) {β : Type} (s : list.Signer) (f : Bool → Result β) :
    (do let i ← r; let b ← list.Signer.holds s i; f b) = f true := by
  obtain ⟨i, e, -⟩ := spec_imp_exists h
  rcases hw : s.without with ⟨a, b⟩
  simp [e, list.Signer.holds, Proof.holds_eq, hw]
variable [X : Ext]
theorem three_eq (s : list.Signer) : party.three s = ok (decide (Three s.share.group.profile)) := by
  simp only [party.three, Proof.form_eq]
  exact congrArg ok (decide_eq_decide.2 Iff.rfl)
@[simp] theorem held_val : party.MOST_HELD.val = 64 := by simp [party.MOST_HELD]
@[simp] theorem entries_val : party.MOST_ENTRIES.val = 1024 := by simp [party.MOST_ENTRIES]
@[simp] theorem list_val : view.LIST.val = 0 := by simp [view.LIST]
@[simp] theorem show_val : view.SHOW.val = 2 := by simp [view.SHOW]
@[simp] theorem spend_val : view.SPEND.val = 4 := by simp [view.SPEND]
@[simp] theorem index_list_val : view.INDEX_LIST.val = 5 := by simp [view.INDEX_LIST]
@[simp] theorem respond_val : view.RESPOND.val = 6 := by simp [view.RESPOND]
omit X in
theorem byteAt_eq {l : List U8} {i : ℕ} (h : i < l.length) : byteAt (bytes l) i = l[i].val := bytes_getD h
omit X in
theorem byteAt_lt (b : Common.Bytes) (i : ℕ) : byteAt b i < 256 := (b.getD i 0).isLt
omit X in
theorem byteAt_drop (b : Common.Bytes) (n i : ℕ) : byteAt (b.drop n) i = byteAt b (n + i) := by simp [byteAt, List.getD_eq_getElem?_getD]
omit X in
theorem byteAt_out {b : Common.Bytes} {i : ℕ} (h : b.length ≤ i) : byteAt b i = 0 := by
  simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
@[step] theorem byte_spec (b : Slice U8) (i : Usize) (h : i.val < b.val.length) :
    Slice.index_usize b i ⦃ r => r.val = byteAt (bytes b.val) i.val ⦄ := by
  rw [slice_index_eq b i h, spec_ok, byteAt_eq h]
@[step] theorem index_spec (b : Slice U8) (h : 2 ≤ b.val.length) : party.index b ⦃ r => r.val = number ((bytes b.val).take 2) ⦄ := by
  obtain ⟨x, y, l, e⟩ : ∃ x y l, b.val = x :: y :: l := by
    match b.val, h with
    | x :: y :: l, _ => exact ⟨x, y, l, rfl⟩
  unfold party.index
  rw [slice_index_eq b 0#usize (by simpa using by omega), slice_index_eq b 1#usize (by simpa using by omega)]
  simp only [bind_tc_ok, lift]
  have hx := x.hBounds
  have hy := y.hBounds
  simp only [e]
  step*
  simp [number, Nat.ofDigits, *]
theorem answers_eq (b : Slice U8) (i : Usize) :
    party.levers.answers b i = ok (decide (byteAt (bytes b.val) i.val = 5 ∨ byteAt (bytes b.val) i.val = 6)) := by
  unfold party.levers.answers
  by_cases c : i.val < b.val.length
  · have c' : i < Slice.len b := by scalar_tac
    simp only [if_pos c', slice_index_eq b i c, bind_tc_ok, byteAt_eq c, UScalar.eq_equiv, index_list_val, respond_val]
    split <;> simp [*]
  · have c' : ¬ i < Slice.len b := by scalar_tac
    rw [if_neg c', byteAt_out (b := bytes b.val) (i := i.val) (by simpa using c)]
    simp
theorem settles_eq (b : Slice U8) (i : Usize) : party.settles b i = ok (decide (¬ Last ((bytes b.val).drop i.val))) := by
  have show_is := show_val
  unfold party.settles Last
  rw [answers_eq, byteAt_drop, Nat.add_zero, bind_tc_ok]
  by_cases z : byteAt (bytes b.val) i.val = 5 ∨ byteAt (bytes b.val) i.val = 6
  · simp [z]
  simp only [z, decide_false, Bool.false_eq_true, if_false, or_false]
  by_cases c : i.val < b.val.length
  · have c' : i < Slice.len b := by scalar_tac
    simp only [if_pos c', slice_index_eq b i c, bind_tc_ok, byteAt_eq c]
    congr 1
    rw [decide_eq_decide]
    scalar_tac
  · have c' : ¬ i < Slice.len b := by scalar_tac
    rw [if_neg c', byteAt_out (b := bytes b.val) (i := i.val) (by simpa using c)]
    simp
theorem hits_eq (x : view.Name) (first : Slice U8) (kind : U8) (i : Usize) (this : Bool) (h : first.val.length ≤ 64) :
    party.hits x first kind i this =
      ok (decide (bytes first.val <+: (ident x).1 ∧ (kind.val = 3 ∨ this = true ∧ (ident x).2 = i.val))) := by
  unfold party.hits
  rw [begins_eq _ _ h]
  have e : kind = 3#u8 ↔ kind.val = 3 := by scalar_tac
  by_cases c : bytes first.val <+: bytes x.batch.val <;> by_cases k : kind.val = 3 <;> cases this <;> simp [c, k, e, ident, UScalar.eq_equiv]

/-- The names of the positions of a list. -/
abbrev both (l : List (view.Name × view.Name)) : List (Ident × Ident) := l.map fun x => (ident x.1, ident x.2)
theorem names_spec (l : list.List) (p : Profile) (first : Slice U8) (kind : U8) (i : Usize) (h : first.val.length ≤ 64) :
    party.names l (decide (Three p)) first kind i ⦃ r => (r = true ↔ Named p (bytes first.val, i.val) kind.val (opened l)) ⦄ := by
  unfold party.names party.names_loop
  simp only [hits_eq _ _ _ _ _ h, bind_tc_ok]
  have e (n : ℕ) (a : U8) (ha : a.val = n) : (decide (kind = a) = true) ↔ kind.val = n := by simp [UScalar.eq_equiv, ha]
  let hit (y : Ident) (k : ℕ) := bytes first.val <+: y.1 ∧ (kind.val = 3 ∨ kind.val = k ∧ y.2 = i.val)
  refine index_loop _ (fun k (o : Bool) => o = true ↔ hit (ident l.coin) 2 ∨ ∃ y ∈ (both l.positions.val).take k, hit y.1 0 ∨ Three p ∧ hit y.2 1)
    _ _ _ _ (by simp) (by simp [hit, e 2 2#u8 rfl]) ?_ ?_
  · intro k it it' o hk en ho
    have hk : k.val < l.positions.val.length := by simpa using hk
    simp only [party.names_loop.body, en, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hk]
    rw [List.take_succ_eq_append_getElem (by simpa using hk)]
    rcases hx : l.positions.val[k.val] with ⟨a, b⟩
    simp only [uncurry_apply_pair, index_eq _ _ hk, hits_eq _ _ _ _ _ h, bind_tc_ok, List.getElem_map, hx, List.mem_append, List.mem_singleton, or_and_right, exists_or,
      exists_eq_left, ← or_assoc, ← ho]
    by_cases t : Three p <;> simp only [t, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, bind_tc_ok, spec_ok] <;>
      exact ⟨_, rfl, by simp [hit, e 0 0#u8 rfl, e 1 1#u8 rfl, or_assoc]⟩
  · intro it it' o en ho
    simp only [party.names_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [ho, List.take_of_length_le (by simp)]
    rfl

theorem leave_spec (s : list.Signer) (st : stock.Stock) (x : view.Name × view.Name) (frees : Bool) (c : Prop) (h : frees = true ↔ c) :
    party.leave s st x frees true ⦃ r => r.val = leave s.share.group.profile c st.val (ident x.1, ident x.2) ⦄ := by
  obtain ⟨a, b⟩ := x
  unfold party.leave leave
  have hk := holds_ok Proof.rule_KIT_MARK s fun b => if b then ok (none : Option Mark) else ok (if frees then some Mark.Free else none)
  have hc : (if c then some Mark.Free else none) = if frees then some Mark.Free else none := by simp [h]
  rw [hc]
  have h1 : (if frees = true then ok (some Mark.Free) else ok none) = ok (if frees then some Mark.Free else none) := by cases frees <;> rfl
  simp only [h1, bind_tc_ok, uncurry_apply_pair, kit_mark_eq, marked_eq, hk, three_eq, if_true]
  obtain ⟨s1, e1, h1⟩ := spec_imp_exists (mark_attempt_spec st a (if frees then some Mark.Free else none))
  by_cases m : Store.kitMark st.val (ident b) = some .Masked <;> by_cases t : Three s.share.group.profile <;>
    simp only [m, t, e1, decide_true, decide_false, if_true, if_false, bind_tc_ok, Bool.false_eq_true, spec_ok, h1] <;>
    exact spec_mono (mark_kit_spec _ _ _) fun _ h => by rw [h, h1]

/-- P' is P with the memory m. -/
def Same (P P' : Party) (m : Memory) : Prop := P' = { P with stock := P'.stock, lists := P'.lists } ∧ memory P' = m
omit X in
theorem Same.refl (P : Party) : Same P P (memory P) := ⟨rfl, rfl⟩
omit X in
theorem Same.trans {P P' P'' : Party} {m m'} (h : Same P P' m) (h' : Same P' P'' m') : Same P P'' m' :=
  ⟨by rw [h'.1, h.1], h'.2⟩
omit X in
theorem Same.signer {P P' : Party} {m} (h : Same P P' m) : P'.signer = P.signer := by rw [h.1]
omit X in
theorem Same.fit {P P' : Party} {m} (h : Same P P' m) (hP : FitParty P)
    (hm : FitMemory P.signer.share.group.profile P.signer.share.me.val m ∧ m.store.length ≤ (memory P).store.length) : With P P' m := by
  refine ⟨h.1, h.2, h.signer ▸ hP.signer, by rw [h.signer, h.2]; exact hm.1, fun w => ?_, by rw [h.1]; exact hP.named⟩
  have := hP.room (by rw [h.1] at w; exact w)
  have e := hm.2
  rw [← h.2] at e
  exact lt_of_le_of_lt e this
omit X in
theorem lists_at (P : Party) {i : ℕ} (h : i < P.lists.val.length) : (memory P).lists[i]? = some (opened P.lists.val[i]) := by
  simp [memory, h]

theorem close_spec (P : Party) (i keep : Usize) (h : i.val < P.lists.val.length) :
    Party.close P i keep ⦃ P' => Same P P' ((memory P).close P.signer.share.group.profile i.val keep.val) ⦄ := by
  unfold Party.close Party.close_loop
  rw [holds_ok Proof.rule_FORGET]
  obtain ⟨w, ew, hw⟩ := remove_eq Global P.lists i h
  simp only [index_eq _ _ h, bind_tc_ok, Bool.true_or, if_true, ew, uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r => r.val = (both P.lists.val[i.val].positions.val).zipIdx.foldl
    (fun s x => leave P.signer.share.group.profile (keep.val ≤ x.2) s x.1) P.stock.val) ?_ fun st hst => ?_
  · refine index_loop _ (fun k (r : stock.Stock) => r.val = ((both P.lists.val[i.val].positions.val).zipIdx.take k).foldl
      (fun s x => leave P.signer.share.group.profile (keep.val ≤ x.2) s x.1) P.stock.val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' st hk en hst
      have hk : k.val < P.lists.val[i.val].positions.val.length := by simpa using hk
      simp only [Party.close_loop.body, en, bind_tc_ok, uncurry_apply_pair, index_eq _ _ h, index_eq _ _ hk]
      refine spec_bind (leave_spec _ _ _ _ (keep.val ≤ k.val) (by simp)) fun r hr => ?_
      rw [spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hk), List.foldl_append, ← hst, hr]
      simp
    · intro it it' st en hst
      simp only [Party.close_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rw [hst, List.take_of_length_le (by simp)]⟩
  · refine spec_bind (sweep_spec st) fun r hr => ?_
    rw [spec_ok]
    refine ⟨rfl, ?_⟩
    rw [Memory.close, lists_at P h]
    simp only [memory, Option.elim, forget, hr, hst, hw, List.eraseIdx_map]
    rfl

theorem list_spec (P : Party) (b : Slice U8) (h : 10 ≤ b.val.length) :
    Party.list P b ⦃ r => r.map (·.val) = (memory P).find (shortName (bytes b.val)) ⦄ := by
  unfold Party.list Party.list_loop
  let f (o : Opened) := decide ((shortName (bytes b.val)).1 <+: o.coin.1 ∧ o.coin.2 = (shortName (bytes b.val)).2)
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) = ((P.lists.val.map opened).take k).findIdx? f) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < P.lists.val.length := by simpa using hi
    simp only [Party.list_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    rw [findIdx_take _ _ _ (by simpa using hi), ← ho]
    cases o with
    | some x => simp
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨s, hs⟩
      step as ⟨t, ht⟩
      have hs' : bytes s.val = (shortName (bytes b.val)).1 := by simp [hs, shortName, List.slice, bytes_take]
      have ht' : bytes t.val = (bytes b.val).drop 8 := by simp [ht, bytes_drop]
      step as ⟨n, hn⟩
      have g : party.hits P.lists.val[i.val].coin s 2#u8 n true = ok (f (opened P.lists.val[i.val])) := by
        rw [hits_eq _ _ _ _ _ (by simp [hs, List.slice]), hs', hn, ht']
        exact congrArg ok (decide_eq_decide.2 (by simp [opened, shortName]))
      simp only [g, bind_tc_ok, List.getElem_map]
      cases f (opened P.lists.val[i.val]) <;> simp
  · intro it it' o e ho
    simp only [Party.list_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp)]; rfl⟩
omit X in
theorem find_lt {P : Party} {x i} (h : (memory P).find x = some i) : i < P.lists.val.length := by
  simpa [memory] using (List.findIdx?_eq_some_iff_getElem.1 h).1

end Refine.Frazil.Holder
