import Refine.OutsideTables.Proof.Coordinator.Fields
/-! # Owed entries, sweeps and retire -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Frazil.Desk (shownBytes batchName)
variable {c c' : Coordinator} {b b' : Board} {p : Profile}

/-- Where entry k starts. -/
def startAt (l : List Bytes) (k : ℕ) : ℕ := (l.take k).flatten.length
theorem startAt_succ {l : List Bytes} {k} (h : k < l.length) : startAt l (k + 1) = startAt l k + l[k].length := by
  rw [startAt, List.take_succ_eq_append_getElem h, List.flatten_append, List.length_append]; simp [startAt]
theorem startAt_le (l : List Bytes) (k) : startAt l k ≤ l.flatten.length := by
  conv_rhs => rw [← List.take_append_drop k l, List.flatten_append, List.length_append]
  exact Nat.le_add_right ..
theorem filter_succ {α : Type} (q : α → Bool) {l : List α} {j} (h : j < l.length) :
    (l.take (j + 1)).filter q = (l.take j).filter q ++ if q l[j] then [l[j]] else [] := by
  rw [List.take_succ_eq_append_getElem h, List.filter_append, List.filter_singleton]; cases q l[j] <;> rfl
theorem owed_pos {e} (h : Owed p e) : 12 ≤ e.length := let ⟨_, _, _, z⟩ := h; by omega
theorem startAt_lt {l : List Bytes} (h : ∀ e ∈ l, Owed p e) {k} (hk : k < l.length) : startAt l k + 12 ≤ l.flatten.length := by
  have := owed_pos (h _ (List.getElem_mem hk))
  have e := congrArg (fun l : List Bytes => l.flatten.length) (List.take_append_drop (k + 1) l)
  have := startAt_succ hk
  simp only [List.flatten_append, List.length_append, startAt] at *
  omega
theorem flatten_at {l : List Bytes} {k} (hk : k < l.length) (h : 0 < l[k].length) : l.flatten[startAt l k]? = l[k][0]? := by
  conv_lhs => rw [← List.take_append_drop k l, List.flatten_append, List.drop_eq_getElem_cons hk, List.flatten_cons]
  rw [List.getElem?_append_right (by simp [startAt]), show startAt _ k - _ = 0 by simp [startAt], List.getElem?_append_left h]
theorem newest_spec (W : Words64) (hp : Row p) (v : alloc.vec.Vec U8) (most : Usize) {l : List Bytes} (e : bytes v.val = l.flatten)
    (h : ∀ e ∈ l, Owed p e) (hl : l.length < 2 ^ 40) (hm : 0 < most.val) : coordinator.newest p v most ⦃ a r =>
      bytes a.val = (newest most.val l).flatten ∧ bytes r.val = (older most.val l).flatten ⦄ := by
  have := umax W
  have big := owed_le hp h
  have lv : v.val.length = l.flatten.length := by rw [← e]; simp
  have cut : ∀ n : Usize, n.val = startAt l (l.length - most.val) → alloc.vec.Vec.split_off core.core.clone.CloneGlobal v n ⦃ a r =>
      bytes a.val = (newest most.val l).flatten ∧ bytes r.val = (older most.val l).flatten ⦄ := fun n hn => by
    have s : l.flatten = (older most.val l).flatten ++ (newest most.val l).flatten := by rw [← List.flatten_append, older, newest, List.take_append_drop]
    have hn : n.val = (older most.val l).flatten.length := hn
    refine spec_mono (split_spec _ v n (by rw [lv, s, hn]; simp)) fun ⟨a, r⟩ ⟨h1, h2⟩ => ?_
    show bytes a.val = _ ∧ bytes r.val = _
    rw [h1, h2, bytes_drop, bytes_take, e, s, hn]
    simp
  unfold coordinator.newest coordinator.newest_loop
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec Usize => nats s.val = (List.range l.length).map (startAt l)) ?_ fun s hs => ?_
  · refine loop.spec_decr_nat (fun x => l.length - x.1.val.length) (fun x : alloc.vec.Vec Usize × Usize => x.1.val.length ≤ l.length ∧
      nats x.1.val = (List.range x.1.val.length).map (startAt l) ∧ x.2.val = startAt l x.1.val.length) _ _ _ ?_ (by simp [startAt, nats])
    rintro ⟨s, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold coordinator.newest_loop.body
    dsimp only
    split
    · have lt : s.val.length < l.length := by
        by_contra c
        have : i.val = v.val.length := by rw [h3, lv, startAt, List.take_of_length_le (by omega)]
        scalar_tac
      have := startAt_lt h lt
      obtain ⟨kind, -, k0, kl⟩ := h _ (List.getElem_mem lt)
      step as ⟨s', hs'⟩
      step as ⟨y, hy⟩
      have ey : y.val = kind := by
        have := flatten_at lt (by omega)
        rw [← e, ← h3, bytes, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at this
        rw [← k0, List.getD_eq_getElem?_getD, ← this, hy]; rfl
      step with told_bytes_spec W hp as ⟨t, ht⟩
      have := startAt_succ lt
      have := startAt_le l (s.val.length + 1)
      rw [ey] at ht
      step as ⟨a, ha⟩
      step as ⟨d, hd⟩
      simp only [hs', List.length_append, List.length_singleton, nats_append, h2, List.range_succ, List.map_append]
      exact ⟨by omega, by simp [nats, h3], by omega, by omega⟩
    · rw [spec_ok]
      have : s.val.length = l.length := by
        by_contra c
        have := startAt_lt h (show s.val.length < l.length by omega)
        scalar_tac
      exact this ▸ h2
  have ls : s.val.length = l.length := by simpa using congrArg List.length hs
  dsimp only
  split
  · step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    refine cut j ?_
    have := congrArg (·[i.val]?) hs
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show i.val < s.val.length by scalar_tac),
      List.getElem?_range (show i.val < l.length by scalar_tac), Option.map_some, Option.some.injEq] at this
    rw [hj, this, hi]; simp [ls]
  · exact cut _ (by rw [show l.length - most.val = 0 by scalar_tac]; rfl)

theorem Core.pool (h : Core c b) {i : Usize} {x} (hx : b.pools[i.val]? = some x) (F : Pool → Pool) (v : alloc.vec.Vec coordinator.Pool) {y}
    (e : v.val = c.pools.val.set i.val y) (k : IsPool y (F x)) : Core { c with pools := v } (b.inPool i.val F) :=
  ⟨h.fixed, h.plain, e ▸ forall₂_set h.pools hx k, h.batches, h.run⟩
theorem inPool_inPool (b : Board) (i) (F G : Pool → Pool) : (b.inPool i F).inPool i G = b.inPool i (G ∘ F) := by
  simp [Board.inPool, List.modify_modify_eq]
theorem inPool_get {i x} (hx : b.pools[i]? = some x) (F) : (b.inPool i F).pools[i]? = some (F x) := by simp [Board.inPool, hx]
/-- The board after a sweep of the first j batches. -/
def swept (b : Board) (i j : ℕ) : Board :=
  { b.inPool i fun x => { x with owed := x.owed ++ ((b.batches.take j).filter (·.left = 0)).map fun s => entry 8 ⟨s.rid, 0, 0⟩ 3 [] } with
    batches := (b.batches.take j).filter (·.left ≠ 0) ++ b.batches.drop j }
theorem sweep_spec (W : Words64) (h : Core c b) (i : Usize) {x} (hx : b.pools[i.val]? = some x) (hb : b.batches.length < 2 ^ 40)
    (ho : x.owed.flatten.length < 2 ^ 50) : Coordinator.sweep c i ⦃ (Goes c · (b.sweep i.val)) ⦄ := by
  have := umax W
  have nm := h.named
  unfold Coordinator.sweep Coordinator.sweep_loop
  refine spec_bind (Pₘ := fun ⟨r, t, ot, pk, s, v, v1, o, n, o1, o2, cn, w⟩ => Goes c ⟨r, t, ot, pk, s, v, v1, o, n, o1, o2, cn, w⟩ (b.sweep i.val)) ?_
    fun ⟨r, t, ot, pk, s, v, v1, o, n, o1, o2, cn, w⟩ k => (spec_ok _).2 k
  refine loop.spec_decr_nat (fun x => x.1.batches.val.length - x.2.val) (fun y : Coordinator × Usize => ∃ j ≤ b.batches.length,
    Goes c y.1 (swept b i.val j) ∧ y.2.val = ((b.batches.take j).filter (·.left ≠ 0)).length) _ _ _ ?_
    ⟨0, by simp, ⟨by simpa [swept, Board.inPool, modify_same hx] using h, Same.refl c⟩, by simp⟩
  rintro ⟨d, k⟩ ⟨j, hj, ⟨g, sm⟩, hk⟩
  dsimp only at g sm hk
  have lb := g.batches.length_eq
  have fl : ((b.batches.take j).filter (·.left = 0)).length ≤ j := (List.length_filter_le ..).trans (List.length_take_le ..)
  simp only [swept, List.length_append, List.length_drop] at lb
  unfold Coordinator.sweep_loop.body
  dsimp only
  split
  swap
  · obtain rfl : j = b.batches.length := by scalar_tac
    rw [spec_ok]
    exact ⟨by simpa [swept, Board.sweep] using g, sm⟩
  have lt : j < b.batches.length := by scalar_tac
  obtain ⟨lk, hs⟩ := forall₂_at g.batches (i := k.val) (y := b.batches[j]) (by simp [swept, hk, List.getElem?_append_right, lt])
  step as ⟨y, hy⟩
  split
  · have z : b.batches[j].left = 0 := by rw [← hs.2.2.2, ← hy]; exact congrArg UScalar.val ‹_›
    obtain ⟨li, px⟩ := forall₂_at g.pools (inPool_get hx _)
    step with remove_spec as ⟨u, v, hu, hv⟩
    step as ⟨s, hs'⟩
    step as ⟨q, back, hq, hb⟩
    have lq := congrArg List.length px.2.2.2
    have : (((b.batches.take j).filter (·.left = 0)).map fun s => entry 8 ⟨s.rid, 0, 0⟩ 3 []).flatten.length ≤ 12 * j := by
      rw [List.length_flatten]
      refine le_trans (List.sum_le_card_nsmul _ 12 ?_) (by simp only [List.length_map, smul_eq_mul]; omega)
      intro n hn
      simp only [List.map_map, List.mem_map, Function.comp] at hn
      obtain ⟨s, hs, rfl⟩ := hn
      simp [entry, Item.short, nm s (List.mem_of_mem_take (List.mem_filter.1 hs).1)]
    simp only [bytes_length, List.flatten_append, List.length_append] at lq
    have es : s.val = [] := by rw [hs']; rfl
    step with entry_spec W _ _ _ s q.owed (by rw [hq]; omega) (by simp [es]) as ⟨o, eo⟩
    refine ⟨⟨j + 1, lt, ⟨?_, sm⟩, by rw [filter_succ _ lt]; simp [z, hk]⟩, by simp [hv, List.length_eraseIdx, lk]; omega⟩
    have c1 := g.pool (inPool_get hx _) (fun x => { x with owed := x.owed ++ [entry 8 ⟨b.batches[j].rid, 0, 0⟩ 3 []] }) (back { q with owed := o })
      (y := { q with owed := o }) (by rw [hb]; simp) ⟨hq ▸ px.1, hq ▸ px.2.1, hq ▸ px.2.2.1, by
        rw [eo, hq, px.2.2.2, hu, es, List.flatten_append (L₂ := [_]), ← hs.1]; simp [item, view.SPEND]⟩
    refine ⟨c1.fixed, c1.plain, ?_, ?_, c1.run⟩
    · simp only [swept, filter_succ _ lt]
      simpa [swept, Board.inPool, List.modify_modify_eq, Function.comp_def, z] using c1.pools
    · have := List.forall₂_iff_get.1 g.batches
      simp only [swept, hv, filter_succ _ lt, z, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, List.append_nil]
      rw [List.eraseIdx_eq_take_drop_succ, hk]
      have a := List.forall₂_take ((b.batches.take j).filter (·.left ≠ 0)).length g.batches
      have e := List.forall₂_drop (((b.batches.take j).filter (·.left ≠ 0)).length + 1) g.batches
      simp only [swept, List.take_left', List.drop_append, List.drop_drop] at a e
      simpa [List.drop_of_length_le] using List.rel_append a e
  · have z : b.batches[j].left ≠ 0 := fun e => ‹¬ _› (UScalar.eq_of_val_eq (by rw [hy, hs.2.2.2, e]; rfl))
    step as ⟨k', hk'⟩
    refine ⟨⟨j + 1, lt, ⟨?_, sm⟩, by rw [filter_succ _ lt]; simp [z, hk, hk']⟩, by omega⟩
    convert g using 1
    simp only [swept, filter_succ _ lt]
    simp [z]

theorem older_older (n k) (l : List Bytes) : older n (older k l) = older (k + n) l := by
  simp only [older, List.take_take, List.length_take]; congr 1; omega
attribute [local irreducible] newest older in
theorem retire_spec (W : Words64) (h : At c b) (s : Small b) (S : U64) : Coordinator.retire c S ⦃ Gave (owned ·.val) c (b.retire S.val) ⦄ := by
  have := umax W
  have hp := h.core.row
  have fit := retire_fit h.fit h.core.named S.val
  unfold Coordinator.retire
  refine spec_bind (pool_spec h.core h.fit.pools.1 S) fun r hr => ?_
  unfold Board.retire at fit ⊢
  rcases e : b.poolOf S.val with _ | i <;> rw [e] at hr fit
  · subst hr
    simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      using ⟨rfl, moved_refl h⟩
  obtain ⟨j, rfl, rfl⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have hr := h.run
  rcases e' : b.run with _ | f <;> rw [e'] at hr fit
  swap
  · obtain ⟨r, er, -⟩ : ∃ r, c.run = some r ∧ True := by revert hr; cases c.run <;> simp
    simpa [er, core.option.Option.is_some] using ⟨rfl, moved_refl h⟩
  have er : c.run = none := by revert hr; cases c.run <;> simp
  rw [if_neg (by simp [er, core.option.Option.is_some])]
  obtain ⟨x, hx, -⟩ := poolOf_some e
  have hx : b.pools[j.val]? = some x := hx
  obtain ⟨lt, px⟩ := forall₂_at h.pools hx
  have lb := h.batches.length_eq
  set Z : Stored → Stored := fun s => if s.order.signers.val = S.val then { s with left := 0 } else s with hZ
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec coordinator.Batch => List.Forall₂ (IsStored c.record.profile) v.val (b.batches.map Z)) ?_ fun v hv => ?_
  · unfold Coordinator.retire_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec coordinator.Batch) => List.Forall₂ (IsStored c.record.profile) v.val
      (b.batches.mapIdx fun j x => if j < k then Z x else x)) _ _ _ _ (by simp) (by simpa [Frazil.Desk.Proof.mapIdx_id] using h.batches) ?_ ?_
    · intro k it it' v hk e hv
      have hk : k.val < b.batches.length := by simpa [lb] using hk
      obtain ⟨lt, hs⟩ := forall₂_at hv (i := k.val) (y := b.batches[k.val]) (by simp [hk])
      have nx : (b.batches.mapIdx fun j x => if j < k.val + 1 then Z x else x) = (b.batches.mapIdx fun j x => if j < k.val then Z x else x).modify k.val Z := by
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        simp only [List.getElem_mapIdx, List.getElem_modify]
        split_ifs <;> first | rfl | omega
      simp only [Coordinator.retire_loop0.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      split
      · have z : b.batches[k.val].order.signers.val = S.val := by rw [← hs.2.1, ← hy]; exact congrArg UScalar.val ‹_›
        step as ⟨u, back, hu, hb⟩
        refine ⟨_, rfl, ?_⟩
        rw [nx, hb, alloc.vec.Vec.set_val_eq]
        exact forall₂_set hv (y := b.batches[k.val]) (by simp [hk]) (by rw [hZ, hu]; simp only [z, if_true]; exact ⟨hs.1, hs.2.1, hs.2.2.1, rfl⟩)
      · have z : b.batches[k.val].order.signers.val ≠ S.val := fun e => ‹¬ _› (UScalar.eq_of_val_eq (by rw [hy, hs.2.1, e]))
        exact ⟨_, rfl, by rwa [nx, modify_same (y := b.batches[k.val]) (by simp [hk]) (by simp [hZ, z])]⟩
    · intro it it' v e hv
      simp only [Coordinator.retire_loop0.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      convert hv using 1
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_mapIdx]
      rw [if_pos (by simpa [lb] using h2)]
  step as ⟨q, back, hq, hb⟩
  set F : Pool → Pool := fun x => { x with attempts := [], kits := [], coins := [] } with hF
  have ow := (h.fit.pools.2 x (List.mem_of_getElem? hx)).2.1
  have lo := (s.2.2.2 x (List.mem_of_getElem? hx)).1
  have := owed_le hp ow
  have := s.2.2.1
  have c0 : Core { c with batches := v } { b with batches := b.batches.map Z, run := none } := ⟨h.fixed, h.plain, h.pools, hv, hr⟩
  have c1 := c0.pool (i := j) hx F (back { q with free := Array.make 3#usize [.new _, .new _, .new _] })
    (y := { q with free := Array.make 3#usize [.new _, .new _, .new _] }) (by rw [hb]; simp)
    ⟨hq ▸ px.1, hq ▸ px.2.1, by simp [items, Array.make, hF], hq ▸ px.2.2.2⟩
  refine spec_bind (sweep_spec W c1 j (inPool_get hx F) (by simpa [Board.inPool] using by omega) (by simp only [hF]; omega)) fun c2 ⟨g2, s2⟩ => ?_
  set b2 := Board.sweep (Board.inPool { b with batches := b.batches.map Z, run := none } j.val F) j.val with hb2
  obtain ⟨x2, hx2, o2, l2⟩ : ∃ x2, b2.pools[j.val]? = some x2 ∧ (∀ e ∈ x2.owed, Owed c.record.profile e) ∧ x2.owed.length < 2 ^ 34 := by
    refine ⟨_, inPool_get (inPool_get hx F) _, fun e he => ?_, ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact ow e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact owed_entry (c0.named t (List.mem_filter.1 ht).1) (by simp) rfl
    · have := List.length_filter_le (fun s : Stored => decide (s.left = 0)) (b.batches.map Z)
      simp only [hF, List.length_append, List.length_map, Board.inPool] at this ⊢
      omega
  simp only [hx2, Option.elim] at fit ⊢
  unfold Coordinator.retire_loop1
  refine spec_bind (Pₘ := fun ⟨r, t, ot, pk, s, v, v1, o, n, o1, o2, cn, w, out⟩ => owned out.val = Board.alone x2.owed ∧
    Goes c ⟨r, t, ot, pk, s, v, v1, o, n, o1, o2, cn, w⟩ (b2.inPool j.val fun x => { x with owed := [] })) ?_
    fun ⟨r, t, ot, pk, s, v, v1, o, n, o1, o2, cn, w, out⟩ k => (spec_ok _).2 ⟨k.1, k.2.moved fit⟩
  refine loop.spec_decr_nat (fun y => ceilDiv x2.owed.length 256 - y.2.val.length) (fun y : Coordinator × alloc.vec.Vec (alloc.vec.Vec U8) =>
    y.2.val.length ≤ ceilDiv x2.owed.length 256 ∧ Goes c y.1 (b2.inPool j.val fun x => { x with owed := older (256 * y.2.val.length) x.owed }) ∧
    owned y.2.val = (List.range y.2.val.length).map fun k => (newest 256 (older (256 * k) x2.owed)).flatten) _ _ _ ?_
    ⟨by simp, ⟨by simpa [Board.inPool, older, modify_same hx2] using g2, s2⟩, by simp [owned]⟩
  rintro ⟨d, out⟩ ⟨hk, ⟨g, sm⟩, ho⟩
  dsimp only at hk g sm ho
  obtain ⟨li, pd⟩ := forall₂_at g.pools (inPool_get hx2 _)
  have old : ∀ e ∈ older (256 * out.val.length) x2.owed, Owed c.record.profile e := fun e he => o2 e (mem_older he)
  have lo : (older (256 * out.val.length) x2.owed).length = x2.owed.length - 256 * out.val.length := by simp [older]
  unfold Coordinator.retire_loop1.body
  step as ⟨y, hy⟩
  step as ⟨em, hem⟩
  have emp : em = true ↔ x2.owed.length ≤ 256 * out.val.length := by
    have e := congrArg List.length pd.2.2.2
    dsimp only at e
    rw [hem, hy, List.isEmpty_iff, ← List.length_eq_zero_iff, ← bytes_length, e]
    refine ⟨fun z => by_contra fun c => ?_, fun z => by rw [List.length_eq_zero_iff.1 (lo.trans (by omega))]; rfl⟩
    have := startAt_lt old (k := 0) (by omega)
    omega
  split
  · have z := emp.1 ‹_›
    have : out.val.length = ceilDiv x2.owed.length 256 := by unfold ceilDiv at hk ⊢; omega
    rw [spec_ok]
    refine ⟨by rw [ho, this]; rfl, ?_, sm⟩
    have e : (b2.pools.modify j.val fun x => { x with owed := older (256 * out.val.length) x.owed }) = b2.pools.modify j.val fun x => { x with owed := [] } := by
      refine List.ext_getElem? fun n => ?_
      by_cases c : j.val = n
      · subst c; simp [hx2, List.length_eq_zero_iff.1 (lo.trans (by omega))]
      · simp [List.getElem?_modify, c]
    simpa only [Board.inPool, e] using g
  · have z := mt emp.2 ‹_›
    step as ⟨u, back, hu, hb⟩
    have eo : bytes u.owed.val = (older (256 * out.val.length) x2.owed).flatten := hu ▸ pd.2.2.2
    step with newest_spec W (sm.1 ▸ hp) u.owed signer.MOST_ENTRIES eo (sm.1 ▸ old) (by omega) (by simp [signer.MOST_ENTRIES])
      as ⟨a, r, ha, hr⟩
    have : out.val.length < ceilDiv x2.owed.length 256 := by unfold ceilDiv; omega
    have : out.val.length < Usize.max := by unfold ceilDiv at this; omega
    step as ⟨o', ho'⟩
    simp only [signer.MOST_ENTRIES, UScalar.ofNatCore_val_eq] at ha hr
    simp only [ho', List.length_append, List.length_singleton]
    refine ⟨by omega, ⟨?_, sm⟩, by simp only [owned] at ho; simp [owned, List.range_succ, ho, ha], by omega⟩
    have := g.pool (inPool_get hx2 _) (fun x => { x with owed := older 256 x.owed }) (back { u with owed := r }) (y := { u with owed := r })
      (by rw [hb]; simp) ⟨hu ▸ pd.1, hu ▸ pd.2.1, hu ▸ pd.2.2.1, hr⟩
    simpa only [inPool_inPool, Function.comp_def, older_older, Nat.mul_succ] using this

end Refine.OutsideTables.Desk.Proof
