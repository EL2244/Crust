import Refine.OwnKeys.Statement.Board
import Refine.OwnKeys.Proof.Table
import Refine.OwnKeysHash.Proof.Digests
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Listed
/-! # The helpers of the board -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys.Board
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
open Common (Bytes)
open Refine.Mldsa (par used read)
open Refine.OwnKeysHash (ascii strings stream Input)

theorem committee_spec (set c) (source : Slice U8) (hs : Short source) (keys : Slice (alloc.vec.Vec U8)) (h : ∀ k ∈ keys.val, k.val.length < 2 ^ 61) :
    board.committee set c source keys ⦃ y => bytes y.val = read (stream "committee" (members set c (bytes source.val) (owned keys.val))) 0 64 ⦄ := by
  unfold board.committee board.committee_loop
  simp only [lift, bind_tc_ok]
  refine WP.spec_bind (OwnKeysHash.start "committee" _ (by decide) (by simp)) fun x hx => ?_
  step as ⟨n, hn⟩
  refine WP.spec_bind (OwnKeysHash.feed x _ hx (by simp)) fun x1 h1 => ?_
  refine WP.spec_bind (OwnKeysHash.feed x1 _ h1 (by simp)) fun x2 h2 => WP.spec_bind (OwnKeysHash.feed x2 _ h2 (by simp)) fun x3 h3 => ?_
  refine WP.spec_bind (OwnKeysHash.feed x3 _ h3 (by simp)) fun x4 h4 => ?_
  refine WP.spec_bind (OwnKeysHash.feed x4 _ h4 (by simp)) fun x5 h5 => WP.spec_bind (OwnKeysHash.feed x5 _ h5 hs) fun x6 h6 => ?_
  refine WP.spec_bind (index_loop _ (fun i y => OwnKeysHash.Fed y "committee" (members set c (bytes source.val) (owned (keys.val.take i))))
    (fun y => OwnKeysHash.Fed y "committee" (members set c (bytes source.val) (owned keys.val))) _ _ _ (by simp) ?_ ?_ ?_) fun y hy => OwnKeysHash.out64 y hy
  · simp only [to_slice_val, u64_to_le, usize_cast_u64, hn] at h6
    exact h6
  · intro i it it' y hi e hy
    have hi : i.val < keys.val.length := by simpa [nums] using hi
    simp only [board.committee_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    have m : v ∈ keys.val := hv ▸ List.getElem_mem hi
    step with OwnKeysHash.feed y v.deref hy (by simpa using h v m) as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi, ← hv]
    simpa [members, owned] using hz
  · intro it it' y e hy
    simp only [board.committee_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hy⟩

/-- Some outside calls, for lemmas that name them and do not use them. -/
@[reducible] def idle : Ext := by constructor <;> intros <;> exact fail .panic
theorem salt_spec (e : table.Epoch) (seed : Slice U8) (h : Short seed) :
    board.salt_of e seed ⦃ y => bytes y.val = read (stream "salt" [epochBytes e, bytes seed.val]) 0 32 ⦄ := by
  unfold board.salt_of
  simp only [lift, bind_tc_ok]
  refine WP.spec_bind (OwnKeysHash.start "salt" _ (by decide) (by simp)) fun x hx => ?_
  refine WP.spec_bind (@epoch_spec idle e) fun v hv => ?_
  refine WP.spec_bind (OwnKeysHash.feed x v.deref hx (by rw [deref_val, ← bytes_length, hv, @epoch_length idle]; decide)) fun x1 h1 => ?_
  rw [deref_val, hv] at h1
  exact WP.spec_bind (OwnKeysHash.feed x1 _ h1 h) fun x2 h2 => OwnKeysHash.out32 x2 h2
theorem erased_spec (x : Slice U8) : board.erased x ⦃ b => (b ↔ ∀ y ∈ x.val, y.val = 0) ⦄ := by
  unfold board.erased board.erased_loop
  refine WP.spec_bind (index_loop _ (fun k s : _ => (s.val = 0 ↔ ∀ y ∈ x.val.take k, y.val = 0)) (fun s : U8 => (s.val = 0 ↔ ∀ y ∈ x.val, y.val = 0))
    _ _ _ (by simp) (by simp) ?_ ?_) fun s hs => ?_
  · intro i it it' s hi e hs
    have hi : i.val < x.val.length := by simpa [nums] using hi
    simp only [board.erased_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ea⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, hs, List.take_add_one, List.getElem?_eq_getElem hi, ea]
    simp only [Option.toList_some, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  · intro it it' s e hs
    simp only [board.erased_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
  · step as ⟨b, hb⟩
    rw [hb, decide_eq_true_eq, ← hs]
    exact ⟨congrArg _, fun q => UScalar.eq_of_val_eq q⟩

def Blank (n : ℕ) (l : Batches) : Prop := owned l = .replicate n []
theorem nothing_spec (n : Usize) : board.nothing n ⦃ v => Blank n.val v.val ⦄ := by
  unfold board.nothing board.nothing_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8)) => Blank k v.val) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have l : v.val.length = i.val := by simpa [owned] using congrArg List.length hv
    simp only [board.nothing_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [Blank, hw, owned, List.map_append, List.replicate_succ']
    exact congrArg (· ++ [[]]) hv
  · intro it it' v e hv
    simp only [board.nothing_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hv⟩
theorem Blank.counted {F p salt l} (h : Blank p.epoch.n.val l) : Counted F p salt l := by
  have len : l.length = p.epoch.n.val := by simpa [owned] using congrArg List.length h
  refine ⟨len, fun j hj => .inl ?_⟩
  have m : bytes l[j].val ∈ owned l := List.mem_map_of_mem (List.getElem_mem hj)
  have := List.eq_of_mem_replicate ((show owned l = _ from h) ▸ m)
  rw [getElem!_pos l j hj]
  exact List.length_eq_zero_iff.1 (by rw [← bytes_length, this]; rfl)

theorem unseen_spec (n : Usize) : board.unseen n ⦃ v => v.val = .replicate n.val last ⦄ := by
  unfold board.unseen board.unseen_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec board.Place) => v.val = .replicate k last) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have l : v.val.length = i.val := by simp [hv]
    simp only [board.unseen_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, hv, List.replicate_succ']; rfl⟩
  · intro it it' v e hv
    simp only [board.unseen_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hv⟩
theorem before_spec (a b : board.Place) : board.before a b ⦃ r => (r ↔ Before a b) ⦄ := by
  unfold board.before Before
  split
  · exact (WP.spec_ok _).2 (iff_of_true rfl (.inl (by scalar_tac)))
  split
  · rename_i h e
    exact (WP.spec_ok _).2 (by rw [decide_eq_true_eq, or_iff_right (by scalar_tac), and_iff_right e]; rfl)
  · rename_i h e
    exact (WP.spec_ok _).2 (iff_of_false (by simp) (by rintro (c | c); exacts [h c, e c.1]))

theorem item_spec (n : Usize) (x : Slice U8) (a : Usize) (h : n.val * a.val + n.val ≤ x.val.length) :
    board.item n x a ⦃ y => y.val = item n.val a.val x.val ⦄ := by
  have : x.val.length ≤ Usize.max := x.property
  unfold board.item
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨s, es, ls⟩
  have l : s.val.length = n.val := by rw [es]; simp [List.slice]; omega
  step as ⟨s2, e2⟩
  rw [Array.from_slice_val _ _ (by rw [e2, l]), e2, es, List.slice, hi, h2, h1, item, Nat.add_sub_cancel_left]

theorem table_eq (B : board.Board) (u : U64) (l : B.tables.val.length = B.views.val.length) : B.planned u = ok (tableAt B u) := by
  have : B.views.val.length ≤ Usize.max := B.views.property
  have run : board.Board.planned_loop B u 0#usize ⦃ r => r.1 = B.views ∧ r.2.1 = B.tables ∧ r.2.2.val = B.views.val.idxOf u ⦄ := by
    unfold board.Board.planned_loop
    refine loop.spec_decr_nat (fun a => B.views.val.length - a.val) (fun a => a.val ≤ B.views.val.idxOf u) _ _ _ ?_ (by simp)
    intro a h
    have top : B.views.val.idxOf u ≤ B.views.val.length := List.idxOf_le_length
    unfold board.Board.planned_loop.body
    dsimp only
    split
    · have lt : a.val < B.views.val.length := by scalar_tac
      step as ⟨x, hx⟩
      split
      · rename_i ne
        step as ⟨b, hb⟩
        suffices a.val ≠ B.views.val.idxOf u from ⟨by omega, by omega⟩
        intro e
        have := List.getElem_idxOf (e ▸ lt : B.views.val.idxOf u < _)
        simp only [← e, ← hx] at this
        simp [this] at ne
      · rename_i ne
        have e : x = u := UScalar.eq_of_val_eq (by simpa using ne)
        refine (WP.spec_ok _).2 ⟨rfl, rfl, le_antisymm h (not_lt.1 fun (c : a.val < _) => ?_)⟩
        have := List.not_of_lt_findIdx c
        rw [← hx, e] at this
        simp at this
    · exact (WP.spec_ok _).2 ⟨rfl, rfl, show a.val = _ by scalar_tac⟩
  refine (WP.spec_imp_exists (P := (· = tableAt B u)) ?_).elim fun _ h => h.2 ▸ h.1
  unfold board.Board.planned
  refine WP.spec_bind run ?_
  rintro ⟨v, w, a⟩ ⟨rfl, rfl, ha⟩
  dsimp only at ha
  have top : B.views.val.idxOf u ≤ B.views.val.length := List.idxOf_le_length
  show WP.spec (if a = B.views.len then _ else _) _
  split
  · exact (WP.spec_ok _).2 (by rw [tableAt, List.getElem?_eq_none (by scalar_tac)]; rfl)
  have lt : a.val < B.tables.val.length := by scalar_tac
  step as ⟨o, ho⟩
  have e : tableAt B u = o := by rw [tableAt, ← ha, List.getElem?_eq_getElem lt, ho]; rfl
  cases o <;> exact (WP.spec_ok _).2 e.symm

variable [X : Ext] {F : Funs}
/-- The digest of a batch, on items of any length. -/
theorem batch_any (h : F.Are X) (e : table.Epoch) (j : Usize) (views : Slice U64) (salt) (items : Slice U8) (hv : views.val.length ≤ 2 ^ 16) :
    e.batch j views salt items ⦃ y => y = if views.val ≠ [] ∧ (nats views.val).IsChain (· < ·) ∧ items.val.length = views.val.length * size salt
      then some (F.batch (batchString e j.val salt views.val (bytes items.val))) else none ⦄ := by
  have s : 0 < size salt ∧ size salt ≤ 1568 := by unfold size; split <;> omega
  by_cases c : items.val.length ≤ 2 ^ 29
  · exact batches.1 F.batch h.batch e j views salt items (by omega)
  have ne : items.val.length / size salt ≠ views.val.length := fun q => by
    have := Nat.lt_mul_div_succ items.val.length s.1
    rw [q] at this
    have := Nat.mul_le_mul s.2 (show views.val.length + 1 ≤ 2 ^ 16 + 1 by omega)
    omega
  rw [if_neg fun q => ne (by rw [q.2.2, Nat.mul_div_cancel _ s.1])]
  unfold table.Epoch.batch
  have sz : (if salt.isSome = true then ok table.KEM_BYTES else ok 32#usize) ⦃ s => s.val = size salt ⦄ := by
    cases salt <;> simp [table.KEM_BYTES, size]
  simp only [lift, bind_tc_ok]
  refine WP.spec_bind sz fun n hn => ?_
  step as ⟨count, hc⟩
  step as ⟨up, _⟩
  split
  · rw [if_pos (by simp only [nums]; rw [hc, hn]; simpa using ne)]; simp
  · simp
theorem signed_spec (h : F.Are X) {p} (s : Sound F p) (j : Usize) (hj : j.val < p.epoch.n.val) (salt) (items sig : Slice U8) :
    board.Plan.signed p j salt items sig ⦃ b => (b ↔ Valid F p j.val salt (bytes items.val) (bytes sig.val)) ⦄ := by
  unfold board.Plan.signed
  have := s.parties.2.2
  step as ⟨u, hu⟩
  refine WP.spec_bind (Mldsa.filled_spec ..) fun f hf => ?_
  rw [deref_val, hu, ← getElem!_pos p.keys.val j.val (by omega)] at hf
  cases f
  · exact (WP.spec_ok _).2 (iff_of_false (by simp) fun v => of_decide_eq_false hf.symm v.2.1)
  rw [if_pos rfl]
  step with batch_any h p.epoch j p.views.deref salt items (by simpa using s.plan.2.2.1) as ⟨o, ho⟩
  simp only [deref_val] at ho
  split_ifs at ho with c <;> subst ho
  · step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    refine WP.spec_mono (Mldsa.verify_spec ..) fun b hb => ?_
    rw [hb, Valid, bytes_length, and_iff_right c.2.2, and_iff_right (of_decide_eq_true hf.symm), deref_val, to_slice_val, batches.2.2, hv, getElem!_pos _ _ (by omega)]; rfl
  · exact (WP.spec_ok _).2 (iff_of_false (by simp) fun v => c ⟨s.plan.1, s.plan.2.1, bytes_length _ ▸ v.1⟩)

theorem release_spec (h : F.Are X) (root cx) (j : Usize) : table.release root cx j ⦃ r => r = F.release root cx j.val ⦄ :=
  run_spec (by rw [batches.2.1, h.release, usize_cast_u64])
theorem digest_spec (h : F.Are X) (cx) (j : Usize) (r) : table.digest_of cx j r ⦃ y => y = F.announce cx j.val r ⦄ := by
  unfold table.digest_of
  simp only [lift, bind_tc_ok, hash.announce, h.announce, usize_cast_u64, ct.open, WP.spec_ok]
theorem announce_spec (h : F.Are X) (cx) (j : Usize) (r) : hash.announce cx (UScalar.cast .U64 j) r ⦃ y => y = F.announce cx j.val r ⦄ := by
  simp only [hash.announce, h.announce, usize_cast_u64, WP.spec_ok]
theorem key_spec (h : F.Are X) (cx salt) (j : Usize) (r) : table.key_of cx salt j r ⦃ y => y = F.key cx salt j.val r ⦄ := by
  obtain ⟨s, e1, e2⟩ := h.key cx salt (UScalar.cast .U64 j) r
  unfold table.key_of table.make_key
  simp only [lift, bind_tc_ok, hash.seed, ext.public_key, e1, e2, usize_cast_u64]
  step
  step as ⟨y, e⟩
  exact e
theorem flat_length {α : Type} {n : Usize} (l : List α) (f : α → Array U8 n) : (l.flatMap fun u => bytes (f u).val).length = l.length * n.val := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, bytes_length, (f a).property, List.length_cons]; ring
theorem item_flat {α : Type} {n : Usize} (f : α → Array U8 n) : ∀ (l : List α) (a : ℕ) (u), l[a]? = some u →
    item n.val a (l.flatMap fun u => bytes (f u).val) = bytes (f u).val
  | x :: l, 0, u, h => by
    obtain rfl : x = u := by simpa using h
    rw [item, Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.take_left' (by rw [bytes_length, (f x).property])]
  | x :: l, a + 1, u, h => by
    rw [← item_flat f l a u (by simpa using h), item, item, List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop,
      List.drop_left' (by rw [bytes_length, (f x).property])]

theorem digests_spec (h : F.Are X) {p} (s : Sound F p) (j : Usize) (root) :
    board.Plan.digests_of p j root ⦃ v => bytes v.val = digestsOf F p j.val root ⦄ := by
  have big := usize_big
  have few := s.plan.2.2.1
  unfold board.Plan.digests_of board.Plan.digests_of_loop
  step as ⟨c, _⟩
  refine index_loop _ (fun i (v : alloc.vec.Vec U8) => bytes v.val = (p.views.val.take i).flatMap fun u =>
    bytes (F.announce (F.context (epochBytes p.epoch) u) j.val (releaseOf F p j.val root u)).val) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < p.views.val.length := by simpa [nums] using hi
    have l := congrArg List.length hv
    rw [bytes_length, flat_length, List.length_take] at l
    simp only [board.Plan.digests_of_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step with contexts.1 F.context h.context p.epoch u as ⟨cx, hc⟩
    step with release_spec h root cx j as ⟨r, hr⟩
    step with announce_spec h cx j r as ⟨d, hd⟩
    step as ⟨w, hw⟩
    step
    refine ⟨_, rfl, ?_⟩
    rw [hw, bytes_append, hv, List.take_add_one, List.getElem?_eq_getElem hi, ← hu, hd, hr, hc, List.flatMap_append]
    simp [releaseOf]
  · intro it it' v e hv
    simp only [board.Plan.digests_of_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa [digestsOf] using hv⟩
theorem keys_spec (h : F.Are X) {p} (s : Sound F p) (j : Usize) (salt root) :
    board.Plan.keys_of p j salt root ⦃ v => bytes v.val = keysOf F p salt j.val root ⦄ := by
  have big := usize_big
  have few := s.plan.2.2.1
  unfold board.Plan.keys_of board.Plan.keys_of_loop table.KEM_BYTES
  step as ⟨c, _⟩
  refine index_loop _ (fun i (v : alloc.vec.Vec U8) => bytes v.val = (p.views.val.take i).flatMap fun u =>
    bytes (F.key (F.context (epochBytes p.epoch) u) salt j.val (releaseOf F p j.val root u)).val) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < p.views.val.length := by simpa [nums] using hi
    have l := congrArg List.length hv
    rw [bytes_length, flat_length, List.length_take] at l
    simp only [board.Plan.keys_of_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step with contexts.1 F.context h.context p.epoch u as ⟨cx, hc⟩
    step with release_spec h root cx j as ⟨r, hr⟩
    step with key_spec h cx salt j r as ⟨d, hd⟩
    step as ⟨w, hw⟩
    step
    refine ⟨_, rfl, ?_⟩
    rw [hw, bytes_append, hv, List.take_add_one, List.getElem?_eq_getElem hi, ← hu, hd, hr, hc, List.flatMap_append]
    simp [releaseOf]
  · intro it it' v e hv
    simp only [board.Plan.keys_of_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa [keysOf] using hv⟩
end Refine.OwnKeys.Board
