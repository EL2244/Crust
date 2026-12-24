import Refine.PingoHelped.Proof.Dealt.DeskHand
/-! # The calls of the coordinator on a pool -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)
variable {G : Group} {co : Coordinator} {D : Desk}

theorem opens : Opens := by
  intro _ hw g ℓ G T hg e1 e2 hT
  have m := hw.max
  have most : params.MOST_ATTEMPTS = ok 65536#usize := by
    obtain ⟨r, e, h⟩ := spec_imp_exists (show params.MOST_ATTEMPTS ⦃ r => r.val = 65536 ⦄ by
      have : System.Platform.numBits = 64 := hw
      unfold params.MOST_ATTEMPTS; step*)
    rw [e]; exact congrArg ok (UScalar.eq_of_val_eq h)
  unfold Coordinator.new
  simp only [most, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, glaze_helped.rows.Plan.impl.row, bind_tc_ok, hg.row.2.2.2.1, if_true, hT]
  by_cases c1 : ℓ.blocks < 65536#usize
  swap
  · simp only [c1, if_false, bind_tc_ok, Bool.false_eq_true, spec_ok]
    exact ⟨trivial, fun l => c1 (by have := l.2.2.1; scalar_tac)⟩
  by_cases c2 : ℓ.attempts < 65536#usize
  swap
  · simp only [c1, c2, if_true, if_false, bind_tc_ok, Bool.false_eq_true, spec_ok, decide_false]
    exact ⟨trivial, fun l => c2 (by have := l.2.2.2.1; scalar_tac)⟩
  simp only [c1, c2, if_true, bind_tc_ok, decide_true]
  have b1 : G.blocks < 2 ^ 16 := by scalar_tac
  have b2 : G.size < 2 ^ 16 := by scalar_tac
  have : G.blocks * G.size < 2 ^ 16 * 2 ^ 16 := Nat.mul_lt_mul'' b1 b2
  have cnt : engine.Layout.count ℓ ⦃ n => n.val = G.blocks * G.size ⦄ := by
    unfold engine.Layout.count
    step as ⟨n, hn⟩
    rw [hn, e1, e2]
  obtain ⟨n, en, hn⟩ := spec_imp_exists cnt
  simp only [en, bind_tc_ok]
  split
  · exact (spec_ok _).2 ⟨rfl, fun l => by have := l.2.2.2.2.1; scalar_tac⟩
  split
  · exact (spec_ok _).2 ⟨rfl, fun l => by have := l.2.2.2.2.2; scalar_tac⟩
  have hl : IsLayout ℓ G := ⟨e1, e2, b1, b2, by scalar_tac, by scalar_tac⟩
  step with (names' hw _ _ _ hg hl).1 as ⟨r, hr⟩
  have z : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by simp [bytes]; rfl
  exact ⟨hr, ⟨hg, hl⟩, ⟨z, z, z, z⟩, z, rfl, by simp⟩

variable (hw : Words64) (h : IsDesk co G D) (x : Slice (alloc.vec.Vec U8))
omit hw h in
theorem flat_short {n : ℕ} (c : Counted (owned x.val) 25 n) : (owned x.val).flatten.length ≤ 25 * n :=
  (flatten_le fun v m => (c.2 v m).le).trans (by rw [c.1])
include hw h
theorem named_did : Coordinator.named co x ⦃ Did Same (Kept co G) (G.listed (owned x.val)) D ⦄ := by
  have big := @usize_big
  unfold Coordinator.named
  rw [h.t, bind_tc_ok]
  step with lengths_spec as ⟨r, hr⟩
  subst hr
  split
  · rename_i c
    have l := flat_short x c
    simp only [branch_ok, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with joined_spec x (by simp at l ⊢; omega) as ⟨v, hv⟩
    step with (names' hw _ _ _ h.group.1 h.group.2).1 as ⟨q, hq⟩
    have lq : q.val.length < 2 ^ 16 := by rw [← bytes_length, hq]; simp [Group.request, request, List.length_flatMap, two]
    step with pool_spec (laws hw) co.group.val.kid q.deref v.deref (by simp; omega) (by rw [← hv] at l; simp at l ⊢; omega) as ⟨a, ha⟩
    rw [Did, Group.listed, Q.must_bind, if_pos c, Q.modify_bind, Q.run_pure]
    refine ⟨hv, ⟨h.group, ⟨?_, h.names.2⟩, h.coins⟩, rfl, rfl, rfl⟩
    rw [ha, deref_val, deref_val, hv, hq, h.group.1.names.1]
  · rename_i c
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Group.listed, Q.must_bind, if_neg c]) ⟨h, rfl, rfl, rfl⟩

theorem tossed_did : Coordinator.tossed co x ⦃ Did Same (Kept co G) (Group.tossed (owned x.val)) D ⦄ := by
  have big := @usize_big
  unfold Coordinator.tossed
  rw [h.t, bind_tc_ok]
  step with lengths_spec as ⟨r, hr⟩
  subst hr
  split
  · rename_i c
    have l := flat_short x c
    simp only [branch_ok, bind_tc_ok]
    step with joined_spec x (by simp at l ⊢; omega) as ⟨v, hv⟩
    have sv : Short v.deref := by rw [← hv] at l; simp at l ⊢; omega
    step with (hashes' hw co.lst co.lst v.deref v.deref 0#usize (alloc.vec.Vec.new _).deref sv sv (by simp)).2.2.2.1 co.coins
      (by have := h.coins.2.2; rw [← h.coins.2.1] at this; simp at this ⊢; omega) as ⟨a, ha⟩
    rw [Did, Group.tossed, Q.must_bind, if_pos c, Q.modify_bind, Q.run_pure]
    refine ⟨hv, ⟨h.group, ⟨h.names.1, h.names.2.1, ?_, h.names.2.2.2⟩, h.coins⟩, rfl, rfl, rfl⟩
    rw [ha, deref_val, hv, h.names.2.1, h.coins.1, h.coins.2.1]
  · rename_i c
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Group.tossed, Q.must_bind, if_neg c]) ⟨h, rfl, rfl, rfl⟩

/-- A list with the deal of each place. -/
def AllDeals (E : ℕ → Deal) (n : ℕ) (v : alloc.vec.Vec glaze_helped.dealt.deal.Deal) : Prop := v.val.length = n ∧ ∀ q, ∀ d ∈ v.val[q]?, IsDeal d (E q)
omit hw h in
theorem AllDeals.snoc {E n v d} {v' : alloc.vec.Vec glaze_helped.dealt.deal.Deal} (a : AllDeals E n v) (b : IsDeal d (E n)) (e : v'.val = v.val ++ [d]) :
    AllDeals E (n + 1) v' := by
  refine ⟨by simp [e, a.1], fun q c hq => ?_⟩
  rw [e, List.getElem?_append] at hq
  split at hq
  · exact a.2 _ _ hq
  · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hq
    have : q = n := by have := a.1; simp at l; omega
    simpa [this] using b
omit hw h in
theorem ended_bind {σ β δ : Type} {p : P β} {y} (e : (p []).run = some y) (f : β → Q σ δ) (s : σ) :
    (ended p >>= f).run.run s = match (generalizing := false) y with
    | .ok a => (f a.1).run.run s
    | .error a => (.error a, s) := by
  unfold ended; rw [e]; cases y <;> rfl

theorem rooted_did : Coordinator.rooted co x ⦃ Did AllSame (Kept co G) (G.rooted (owned x.val)) D ⦄ := by
  have big := hw.max
  have nm := names' hw _ _ _ h.group.1 h.group.2
  have lc : co.coins.masked.len.val = D.coins.length := by rw [← h.coins.2.1]; simp
  unfold Coordinator.rooted
  have cnt := h.count
  step with cnt as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 (Did.err (by rw [Group.rooted, Q.get_bind, Q.must_bind, if_neg (by scalar_tac)]) ⟨h, rfl, rfl, rfl⟩)
  have c1 : D.coins.length = G.blocks * G.size := by scalar_tac
  simp only [h.t, bind_tc_ok, lift]
  unfold Coordinator.rooted_loop
  refine spec_bind (index_loop _ (AllDeals (G.poolDeal D.pid)) (AllDeals (G.poolDeal D.pid) 25) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun ds hd => ?_
  · intro i it it' o hi e ho
    simp only [Coordinator.rooted_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with (nm.2.2.2.2.2.2.2.1 co.pid i i hi).1 as ⟨d, hd⟩
    have := ho.1
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, ho.snoc (h.names.1 ▸ hd) ho'⟩
  · intro it it' o e ho
    simp only [Coordinator.rooted_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ho⟩
  step with nm.2.1 as ⟨k, hk⟩
  have := h.group.2.2.2.1
  refine spec_bind (hand_runs hw x ds.deref _ (deref_val ds ▸ hd.1) (deref_val ds ▸ hd.2) k (by rw [hk, Group.rootedLength, Group.pooled, Group.twins]; omega)
    (Std.Array.empty U8).to_slice (by simp)) ?_
  rintro r ⟨y, e, hr⟩
  rw [hk, show bytes (Std.Array.empty U8).to_slice.val = [] from rfl] at e
  rcases r with ⟨c, o⟩ | a <;> rcases y with b | z <;> first | exact hr.elim | skip
  · simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    step with list_spec co.pid c.deref (deref_val c ▸ hr.2.2) as ⟨a, ha⟩
    rw [Did, Group.rooted, Q.get_bind, Q.must_bind, if_pos c1, ended_bind e]
    refine ⟨hr.2.1, ⟨h.group, ⟨h.names.1, ?_, h.names.2.2⟩, h.coins⟩, rfl, rfl, rfl⟩
    rw [ha, h.names.1, deref_val, hr.1]; rfl
  · cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Group.rooted, Q.get_bind, Q.must_bind, if_pos c1, ended_bind e]) ⟨h, rfl, rfl, rfl⟩

omit hw h in
theorem sharings_short {m : ℕ} (hm : m < 2 ^ 20) : sharings m < 2 ^ 16 := by
  have a : Nat.clog 2 (m + 2) ≤ 21 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
  have b : levels m ≤ 21 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [tested, width]; omega)
  rw [sharings, entries, width]; omega

theorem linked_did : Coordinator.impl.linked co x ⦃ Did AllSame (Kept co G) (G.linked (owned x.val)) D ⦄ := by
  have big := hw.max
  have nm := names' hw _ _ _ h.group.1 h.group.2
  unfold Coordinator.impl.linked
  simp only [h.t, bind_tc_ok, lift]
  unfold Coordinator.impl.linked_loop
  refine spec_bind (index_loop _ (AllDeals (G.linkDeal D.pid)) (fun r => r.1 = co ∧ AllDeals (G.linkDeal D.pid) 25 r.2) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · intro i it it' o hi e ho
    simp only [Coordinator.impl.linked_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with (nm.2.2.2.2.2.2.2.1 co.pid i i hi).2.1 as ⟨d, hd⟩
    have := ho.1
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, ho.snoc (h.names.1 ▸ hd) ho'⟩
  · intro it it' o e ho
    simp only [Coordinator.impl.linked_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, ho⟩
  rintro ⟨c0, ds⟩ ⟨e0, hd⟩
  dsimp only at e0 hd
  subst c0
  simp only [uncurry_apply_pair]
  step with nm.2.2.1 as ⟨k, hk⟩
  have := h.group.2.2.2.1
  have := sharings_short (m := G.twins) (by rw [Group.twins]; omega)
  refine spec_bind (hand_runs hw x ds.deref _ (deref_val ds ▸ hd.1) (deref_val ds ▸ hd.2) k (by rw [hk, Group.linkedLength]; omega) (Std.Array.empty U8).to_slice (by simp)) ?_
  rintro r ⟨y, e, hr⟩
  rw [hk, show bytes (Std.Array.empty U8).to_slice.val = [] from rfl] at e
  rcases r with ⟨c, o⟩ | a <;> rcases y with b | z <;> first | exact hr.elim | skip
  · simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    have s0 : Short (Std.Array.empty U8).to_slice := by simp
    step with (hashes' hw co.tr co.tr _ _ 0#usize c.deref s0 s0 (deref_val c ▸ hr.2.2)).2.2.2.2.1 as ⟨a, z', ha, _⟩
    rw [Did, Group.linked, Q.get_bind, ended_bind e]
    refine ⟨hr.2.1, ⟨h.group, ⟨h.names.1, h.names.2.1, h.names.2.2.1, ?_⟩, h.coins⟩, rfl, rfl, rfl⟩
    rw [ha, h.names.2.2.1, deref_val, hr.1]; rfl
  · cases hr
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Did.err (by rw [Group.linked, Q.get_bind, ended_bind e]) ⟨h, rfl, rfl, rfl⟩

end Refine.PingoHelped.Dealt
