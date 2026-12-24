import Refine.FrazilLarge.Proof.Party.Join
import Refine.FrazilLarge.Proof.Commit
import Refine.LargeEngine.Proof.Calls
/-! # Rounds and Commit -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq push_eq remove_eq succ_eq vec_ext bytes_eq findIdx_take)

open Refine.Frazil.Chained (If)
theorem step_order (B b fresh) : If (batch.Batch.step B b fresh) fun r => r.2.order = B.order :=
  .skip fun ⟨_, _⟩ => .done rfl
theorem made_order (B) : If (batch.Batch.made B) fun r => ∀ x, r = .Ok x → x.order = B.order := by
  unfold batch.Batch.made
  repeat' first
    | exact back_err (fun _ _ => nofun) _
    | exact .done fun _ e => by cases e; rfl
    | refine .skip fun _ => ?_
    | split
theorem Lent.snoc {s : Store} {x} (h : Lent s x) (y : Held) : Lent (s ++ [y]) x := by
  rw [lent_iff] at h ⊢
  obtain ⟨a, ha, c⟩ := h
  exact ⟨a, by rw [Option.mem_def, List.find?_append, ha]; rfl, c⟩
theorem stocked {P : Party} (hP : FitParty P) (hw : P.work = none) (room : P.stock.val.length < 64) {h : Held} (f : FitHeld P.signer.share.group.profile h)
    {v : stock.Stock} (hv : v.val = P.stock.val ++ [h]) : With P { P with stock := v } { memory P with store := (memory P).store ++ [h] } := by
  have e : memory { P with stock := v } = { memory P with store := (memory P).store ++ [h] } := by simp [memory, hv]
  refine ⟨rfl, e, hP.signer, e ▸ ⟨⟨by simpa [memory] using room, fun x hx => ?_⟩, hP.memory.lists, fun o ho x hx => Lent.snoc (hP.memory.lent o ho x hx) h⟩,
    by simp [hw]⟩
  rcases List.mem_append.1 hx with hx | hx
  exacts [hP.memory.store.2 x hx, List.mem_singleton.1 hx ▸ f]

theorem nonces_loop (W : Words64) {k p : Profile} {o : Order} (hk : Listed k) (hp : Part k p) (ho : Bounded o) (ha : Attempts o) {x} (hx : FitNonces p o x)
    (load : Digest) : Party.commit_loop0 ⟨0#usize, o.count⟩ o.kits o.count o.short p load x (.new _) (.new _) ⦃ a c =>
      List.Forall₂ (fun a y => ∃ z ∈ y, IsAttempt p x (setsOf p o) a z ∧ z.load = load) (List.range o.count.val) a.val ∧
      c.val.map (·.map (elK ·.val)) = (List.range o.count.val).map (fun a => some (coinOf p x a)) ∧ ∀ y, some y ∈ a.val → FitAttempt k y ⦄ := by
  have := Fact.mk W
  have big := usize_big
  have := ho.count_le.1
  obtain ⟨sets, es, hs⟩ := spec_imp_exists (Calls.Order.sets_spec o p ⟨k, hk, hp⟩)
  unfold Party.commit_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec (Option Attempt) × alloc.vec.Vec (Option (zeroize.Zeroizing seed_engine.k.K))) =>
    List.Forall₂ (fun a y => ∃ z ∈ y, IsAttempt p x (setsOf p o) a z ∧ z.load = load) (List.range n) r.1.val ∧
      r.2.val.map (·.map (elK ·.val)) = (List.range n).map (fun a => some (coinOf p x a)) ∧ ∀ y, some y ∈ r.1.val → FitAttempt k y) _ _ _ _ (by simp)
    ⟨.nil, rfl, nofun⟩ ?_ ?_
  · rintro i it it' ⟨a, c⟩ hi e ⟨h1, h2, h3⟩
    have la : a.val.length = i.val := by simpa using h1.length_eq.symm
    have lc : c.val.length = i.val := by simpa using congrArg List.length h2
    simp only [Party.commit_loop0.body, e, bind_tc_ok, uncurry_apply_pair, show items.Order.sets ⟨o.kits, o.count, o.short⟩ p = ok sets from es]
    refine spec_bind (((items_holds W).1 k p o hk hp ho sets i hs hi).1 x ha hx) ?_
    rintro ⟨y, κ⟩ ⟨g1, -, g3, g4⟩
    obtain ⟨a', ea, ha'⟩ := push_eq a (some { y with load := load }) (by omega)
    obtain ⟨c', ec, hc'⟩ := push_eq c (some κ) (by omega)
    simp only [uncurry_apply_pair, ea, ec, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_, by rw [hc', List.map_append, h2, List.range_succ, List.map_append]; simp [g3], fun z hz => ?_⟩
    · rw [ha', List.range_succ]
      exact List.rel_append h1 (.cons ⟨_, rfl, hs ▸ ⟨g1.u, g1.mu, g1.blinds, g1.rest⟩, rfl⟩ .nil)
    · rcases List.mem_append.1 (ha' ▸ hz) with hz | hz
      · exact h3 z hz
      · cases List.mem_singleton.1 hz
        exact ⟨g4.u, g4.mu, g4.blinds, g4.w⟩
  · rintro it it' ⟨a, c⟩ e h
    simp only [Party.commit_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
theorem kits_loop (W : Words64) {k p : Profile} {o : Order} (hk : Listed k) (hp : Part k p) (ho : Bounded o) {x} (hx : FitKits p o x) :
    Party.commit_loop1 ⟨0#usize, o.count⟩ o.kits o.count o.short p x (.new _) ⦃ a =>
      List.Forall₂ (fun i y => ∃ z ∈ y, IsKit p x (setsOf p o) i z) (List.range o.count.val) a.val ⦄ := by
  have := Fact.mk W
  have big := usize_big
  have := ho.count_le.1
  obtain ⟨sets, es, hs⟩ := spec_imp_exists (Calls.Order.sets_spec o p ⟨k, hk, hp⟩)
  unfold Party.commit_loop1
  refine index_loop _ (fun n (r : alloc.vec.Vec (Option Kit)) => List.Forall₂ (fun i y => ∃ z ∈ y, IsKit p x (setsOf p o) i z) (List.range n) r.val)
    _ _ _ _ (by simp) .nil ?_ ?_
  · rintro i it it' a hi e h1
    have la : a.val.length = i.val := by simpa using h1.length_eq.symm
    simp only [Party.commit_loop1.body, e, bind_tc_ok, uncurry_apply_pair, show items.Order.sets ⟨o.kits, o.count, o.short⟩ p = ok sets from es]
    refine spec_bind (((items_holds W).1 k p o hk hp ho sets i hs hi).2 x hx) fun y g => ?_
    obtain ⟨a', ea, ha'⟩ := push_eq a (some y) (by omega)
    simp only [ea, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [ha', List.range_succ]; exact List.rel_append h1 (.cons ⟨_, rfl, hs ▸ g⟩ .nil)⟩
  · rintro it it' a e h
    simp only [Party.commit_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

variable [X : frazil.Ext]
theorem commit_spec (hX : Real X) {P : Party} (hP : FitParty P) (hw : P.work = none) (made : Made) (fresh : Array U8 48#usize)
    (f : FitMade P.signer.share.group.profile made) (room : if Loads made.order then P.signer.loads.val.length < 8 else P.stock.val.length < 64)
    {z} (hz : committed P.signer made (bytes fresh.val) = some z) :
    Party.commit P made fresh ⦃ v P' => Sent v z ∧ ∃ m, Holding (memory P) made m ∧ With P P' m ⦄ := by
  have big := usize_big
  have row := hP.signer.share.1.group.row
  have cl := f.order.count_le
  have fi := f.items
  unfold Party.commit Holding
  unfold committed at hz
  rcases hi : made.items with x | x | ⟨ring, turns⟩ <;> simp only [hi] at fi hz ⊢
  · rw [if_neg fun c => by have := c.2.1; have := fi.1.2; omega] at room
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have ll : P.signer.layer.val.val.length = P.signer.share.group.profile.terms.n.val := by
      simpa [keyList, LargeEngine.layerKeys, hP.signer.keys.2.1.1] using congrArg List.length hP.signer.layer
    refine spec_bind ((commits_holds hX).2 _ _ made.order P.signer.layer.val.deref made.digest x fresh (.new U8) z hP.signer.share.1 f.seat f.order fi.1 fi.2
      (by simpa using ll) (by simp) (by rw [deref_val]; exact hz)) fun out ⟨h1, _⟩ => ?_
    refine spec_bind (nonces_loop hX.words row f.seat f.order fi.1 fi.2 made.seat.load) ?_
    rintro ⟨a, c⟩ ⟨g1, g2, g3⟩
    have la : a.val.length = made.order.count.val := by simpa using g1.length_eq.symm
    have lc : c.val.length = made.order.count.val := by simpa using congrArg List.length g2
    obtain ⟨v, ev, hv⟩ := push_eq P.stock ⟨made.digest, a, c, .new _⟩ (by omega)
    simp only [uncurry_apply_pair, ev, ct.open_slice, bind_tc_ok]
    exact (spec_ok _).2 ⟨h1, _, ⟨_, rfl, rfl, rfl, g1, g2⟩,
      stocked hP hw room ⟨⟨la ▸ cl.2 fi.1.1, lc.trans la.symm, by simp, .inr rfl⟩, g3, by simp⟩ hv⟩
  · rw [if_neg fun c => by simp [c.1] at fi] at room
    cases hz
    refine spec_bind (kits_loop hX.words row f.seat f.order fi.2) fun a g => ?_
    have la : a.val.length = made.order.count.val := by simpa using g.length_eq.symm
    obtain ⟨v, ev, hv⟩ := push_eq P.stock ⟨made.digest, .new _, .new _, a⟩ (by omega)
    simp only [ev, ct.open_slice, bind_tc_ok]
    refine (spec_ok _).2 ⟨rfl, _, ⟨_, rfl, rfl, rfl, rfl, g⟩, stocked hP hw room ⟨⟨by simp, rfl, la ▸ cl.1, .inl rfl⟩, by simp, fun y hy => ?_⟩ hv⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
    obtain ⟨u, hu, k⟩ := (List.forall₂_iff_get.1 g).2 i (by simpa [← la] using hi) hi
    cases (e.symm.trans hu :)
    rw [k.lane]; omega
  · rw [if_pos fi.1] at room
    cases hz
    simp only [Calls.Planes.clone_eq _ _ core.clone.CloneU32 fun _ => rfl, bind_tc_ok]
    refine spec_bind ((items_holds hX.words).2.2.2.2 made.digest _ ring turns ⟨_, row, f.seat⟩ fi.2.2) fun l ⟨g1, g2, g3, g4, g5⟩ => ?_
    obtain ⟨v, ev, hv⟩ := push_eq P.signer.loads l (by omega)
    have e : v = LargeEngine.snoc P.signer.loads l := vec_ext (hv.trans (vec_val (by simp; omega)).symm)
    have s := hP.signer
    simp only [ev, bind_tc_ok]
    refine (spec_ok _).2 ⟨rfl, _, ⟨l, rfl, g1, g2, g3, g4⟩, by rw [e]; rfl, by rw [e]; rfl,
      ⟨s.share, s.keys, s.layer, s.table, s.readers, by simp [hv]; omega, fun x hx => ?_⟩, ⟨hP.memory.store, hP.memory.lists, hP.memory.lent⟩, by simp [hw]⟩
    rcases List.mem_append.1 (hv ▸ hx) with hx | hx
    exacts [s.loads.2 x hx, List.mem_singleton.1 hx ▸ ⟨g2 ▸ f.seat, g3 ▸ fi.2.1, g5⟩]

theorem knows_spec (hX : Real X) {P : Party} (hP : FitParty P) (first : Slice U8) (h : first.val.length ≤ 10) :
    Party.knows P first ⦃ r => (r = true ↔ Knows (memory P) (bytes first.val)) ⦄ := by
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (((signers_holds.2.2 hX).2 P.signer).1 first (by omega))
  obtain ⟨u, eu, hu⟩ := batch_eq P.stock first (by omega)
  unfold Party.knows Party.knows_loop
  simp only [eo, eu, bind_tc_ok]
  refine index_loop _ (fun k (r : Bool) => r = true ↔ u.isSome ∨ o.isSome ∨ ∃ l ∈ P.lists.val.take k, Names (bytes first.val) (opened l)) _ _ _ _
    (by simp) (by simp [core.option.Option.is_some]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < P.lists.val.length := by simpa using hi
    simp only [Party.knows_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    refine spec_bind (names_spec _ first h (hP.memory.lists.2 _ (List.mem_map_of_mem (List.getElem_mem hi))).positions.2.1) fun y hy => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, Bool.or_eq_true, hr, hy]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc]
  · intro it it' r e hr
    simp only [Party.knows_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at hr
    rw [hr, Knows, memory, ← hu, ← ho]
    simp

omit X in
theorem short_eq (d : Digest) : ∃ s : Slice U8, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
    d ⟨8#usize⟩ = ok s ∧ bytes s.val = (bytes d.val).take 8 ∧ s.val.length ≤ 10 := by
  obtain ⟨s, es, hs⟩ := spec_imp_exists (show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
    d ⟨8#usize⟩ ⦃ s => s.val = d.val.take 8 ⦄ by step as ⟨s, hs⟩; simpa [List.slice] using hs)
  exact ⟨s, es, by rw [hs, bytes_take], by simp [hs]⟩

theorem step_eq (P : Party) (b : Slice U8) (fresh : Array U8 48#usize) {B} (hw : P.work = some B) : Party.step P fresh b = (do
    let (r, B') ← batch.Batch.step B b (arr 32#usize (fixed _ fresh.val))
    match r with
    | .Err e => ok (.Err e, { P with work := none })
    | .Ok (some out) => ok (.Ok out, { P with work := some B' })
    | .Ok none => do
      let y ← batch.Batch.made B'
      match y with
      | .Err e => ok (.Err e, { P with work := none })
      | .Ok made => do
        let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) made.digest ⟨8#usize⟩
        let c ← Party.knows { P with work := none } s
        if c then ok (.Err .Used, { P with work := none }) else do
          let (v, P') ← Party.commit { P with work := none } made fresh
          ok (.Ok v, P')) := by
  unfold Party.step
  obtain ⟨s, es, hs⟩ := spec_imp_exists (show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
    fresh ⟨32#usize⟩ ⦃ s => s.val = fresh.val.take 32 ⦄ by step as ⟨s, hs⟩; simpa [List.slice] using hs)
  have ls : s.val.length = 32 := by simp [hs]
  obtain ⟨t, et, ht⟩ := spec_imp_exists (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 (Array.repeat 32#usize 0#u8).to_slice s
    (by simpa using ls.symm))
  have e : (Array.repeat 32#usize 0#u8).from_slice t = arr 32#usize (fixed _ fresh.val) := by
    rw [← bytes_eq, Array.from_slice_val _ _ (by simpa [ht] using ls), ht, bytes_arr, ← ofFn_fixed 32 _ ls, hs]
    exact congrArg List.ofFn (funext fun i => by
      simp [fixed, fix, bytes_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < (bytes fresh.val).length by simp; omega)])
  simp only [hw, core.option.Option.take, uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, Array.to_slice_mut, es, et, e]
  refine bind_congr fun ⟨r, B'⟩ => ?_
  rcases r with (_ | out) | err <;> simp only [uncurry_apply_pair, tryBranch, tryBack, bind_tc_ok]
  · refine bind_congr fun y => ?_
    rcases y with made | err <;> simp
  · simp

theorem rounds : Rounds := fun hX P b fresh hP => by
  have idle : FitParty { P with work := none } := ⟨hP.signer, hP.memory, nofun⟩
  refine ⟨idle, rfl, fun hw => ?_, fun B hB x B' e => ?_⟩
  · simp only [Party.step, hw, core.option.Option.take, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, by rw [← hw]⟩
  have o1 : B'.order = B.order := (step_order ..).out e
  rcases x with (_ | out) | err <;> simp only [step_eq P b fresh hB, e, bind_tc_ok, uncurry_apply_pair]
  · intro y ey
    rcases y with made | err <;> simp only [ey, bind_tc_ok]
    swap; · exact (spec_ok _).2 ⟨rfl, rfl⟩
    obtain ⟨s, es, hs, ls⟩ := short_eq made.digest
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (knows_spec hX idle s ls)
    rw [hs, show memory { P with work := none } = memory P from rfl] at hc
    simp only [es, ec, bind_tc_ok]
    split
    · rw [if_pos (hc.2 ‹_›)]
      exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_neg (mt hc.1 ‹_›)]
    intro f z hz
    refine spec_bind (commit_spec hX idle rfl made fresh f (by rw [(made_order _).out ey _ rfl, o1]; exact hP.room B hB) hz) ?_
    rintro ⟨v, Q⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨⟨v, rfl, h1⟩, h2⟩
  · refine (spec_ok _).2 ⟨rfl, rfl, hP.signer, hP.memory, ?_⟩
    rintro _ ⟨⟩
    exact o1 ▸ hP.room B hB
  · exact (spec_ok _).2 ⟨rfl, rfl⟩

end Refine.FrazilLarge.Holder
