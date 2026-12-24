import Refine.OutsideTables.Proof.Coordinator.Owed
/-! # Requests, relays and hand-offs -/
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
open seed_engine.relay (Relay)

theorem digests_spec (m : Messages) : coordinator.digests m ⦃ r => match r with
    | .Ok v => (∀ x ∈ owned m.val, x.length = 64) ∧ v.val.map (bytes ·.val) = owned m.val
    | .Err e => e = .Malformed ∧ ∃ x ∈ owned m.val, x.length ≠ 64 ⦄ := by
  unfold coordinator.digests coordinator.digests_loop
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) (Array.repeat 64#usize 0#u8) m.len (array_clone _) as ⟨all, ha⟩
  refine span_loop stepsSize _ (fun k (s : alloc.vec.Vec Digest) => s.val.length = m.val.length ∧ (s.val.map (bytes ·.val)).take k = (owned m.val).take k)
    _ _ _ all ⟨by simp [ha], rfl⟩ ?_ ?_
  · rintro k it it' s - hk e ⟨h1, h2⟩
    have hk : k.val < m.val.length := by simpa using hk
    simp only [coordinator.digests_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    split
    · exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, _, List.mem_map_of_mem (List.getElem_mem hk), by rw [← hu, bytes_length]; scalar_tac⟩)
    have lu : u.val.length = 64 := by scalar_tac
    step as ⟨a, back, ha, hb⟩
    step as ⟨t, back', ht, hb'⟩
    step as ⟨v, hv⟩
    have lv : v.val.length = 64 := by rw [hv, ← hu, lu]
    have : t.length = v.deref.length := by rw [Slice.length, Slice.length, deref_val, lv, ht]; simp
    step as ⟨w, hw⟩
    subst hb
    refine .inl ⟨_, rfl, by simp [h1], ?_⟩
    rw [alloc.vec.Vec.set_val_eq, List.map_set, List.take_succ_eq_append_getElem (by simp; omega), List.take_succ_eq_append_getElem (by simp [owned]; omega),
      List.take_set_of_le le_rfl, h2, List.getElem_set_self]
    simp only [owned, List.getElem_map, ← hv, hb', hw]
    rw [Array.from_slice_val _ _ (by rw [deref_val]; exact lv), deref_val]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [coordinator.digests_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [h1]), List.take_of_length_le (by simp [owned])] at h2
    refine ⟨_, rfl, fun x hx => ?_, h2⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (h2 ▸ hx)
    simp
theorem shown_length (D) : (shownBytes D).length = 2688 := by rw [shownBytes, pack, le_length, List.length_ofFn]
theorem takes_spec (W : Words64) (hp : Row p) (x : hand.Handed) {H : Handed} (h : IsHanded p x H) (l0 : H.attempts.length ≤ 128) (l2 : H.coins.length ≤ 128)
    (l3 : ∀ y ∈ H.macs, y.length ≤ 32) : coordinator.takes x ⦃ r =>
      owned r.val = H.macs.map ((H.attempts.flatMap fun k => shownBytes k.w ++ k.shown) ++ H.coins.flatten ++ ·) ⦄ := by
  have := umax W; have := sizes hp
  have la := h.attempts.length_eq
  have lc : x.coins.val.length = H.coins.length := by rw [← h.coins.1]; simp [owned]
  unfold coordinator.takes coordinator.takes_loop0 coordinator.takes_loop1 coordinator.takes_loop2
  refine spec_bind (Pₘ := fun a : alloc.vec.Vec U8 => bytes a.val = (H.attempts.flatMap fun k => shownBytes k.w ++ k.shown) ∧ a.val.length ≤ 4000 * 128) ?_
    fun a ⟨ha, la'⟩ => ?_
  · refine index_loop _ (fun j (a : alloc.vec.Vec U8) => bytes a.val = ((H.attempts.take j).flatMap fun k => shownBytes k.w ++ k.shown) ∧
      a.val.length ≤ 4000 * j) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' a hj e ⟨h1, h2⟩
      have hj : j.val < H.attempts.length := by simpa [la] using hj
      obtain ⟨lt, k⟩ := forall₂_at h.attempts (List.getElem?_eq_getElem hj)
      simp only [coordinator.takes_loop0.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      step with commitment_spec W y.w.deref (by rw [deref_val, hy]; exact k.w) as ⟨v, hv⟩
      have : v.val.length = 2688 := by rw [← bytes_length, hv, shown_length]
      have : a.val.length + v.deref.val.length ≤ Usize.max := by simp; omega
      step as ⟨a1, e1⟩
      step as ⟨z, hz⟩
      have : z.shown.val.length = 64 * keepers p := by rw [← bytes_length, hz, k.shown.1, k.shown.2]
      have : a1.val.length + z.shown.deref.val.length ≤ Usize.max := by simp [e1]; omega
      step as ⟨a2, e2⟩
      refine ⟨_, rfl, ?_, by simp [e1, e2]; omega⟩
      rw [List.take_succ_eq_append_getElem hj, List.flatMap_append, ← h1, e2, e1]
      simp [hv, hz, k.shown.1]
    · rintro it it' a e ⟨h1, h2⟩
      simp only [coordinator.takes_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la])] at h1, by simp [la] at h2; omega⟩
  refine spec_bind (Pₘ := fun d : alloc.vec.Vec U8 => bytes d.val = bytes a.val ++ H.coins.flatten ∧ d.val.length ≤ 5000 * 128) ?_ fun d ⟨hd, ld⟩ => ?_
  · refine index_loop _ (fun j (d : alloc.vec.Vec U8) => bytes d.val = bytes a.val ++ (H.coins.take j).flatten ∧ d.val.length ≤ 4000 * 128 + 1000 * j)
      _ _ _ _ (by simp) (by simpa using la') ?_ ?_
    · rintro j it it' d hj e ⟨h1, h2⟩
      have hj : j.val < H.coins.length := by simpa [lc] using hj
      simp only [coordinator.takes_loop1.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      have ey : bytes y.val = H.coins[j.val] := by simp [← h.coins.1, owned, hy]
      have : y.val.length = 64 * keepers p := by rw [← bytes_length, ey, h.coins.2 _ (List.getElem_mem hj)]
      have : d.val.length + y.deref.val.length ≤ Usize.max := by simp; omega
      step as ⟨d1, e1⟩
      refine ⟨_, rfl, ?_, by simp [e1]; omega⟩
      rw [List.take_succ_eq_append_getElem hj, List.flatten_append, ← List.append_assoc, ← h1, e1]
      simp [ey]
    · rintro it it' d e ⟨h1, h2⟩
      simp only [coordinator.takes_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lc])] at h1, by simp [lc] at h2; omega⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) d x.macs.len (by simp [core.clone.CloneallocvecVec, vec_clone]) as ⟨o, ho⟩
  have lm : x.macs.val.length = H.macs.length := by rw [← h.macs]; simp [owned]
  have lo : o.val.length = H.macs.length := by simp [ho, lm]
  rw [← ha, ← hd]
  refine index_loop _ (fun j (s : alloc.vec.Vec (alloc.vec.Vec U8)) => owned s.val = H.macs.mapIdx fun i y => if i < j then bytes d.val ++ y else bytes d.val)
    _ _ _ _ (by simp) (by simp [ho, owned, lm]; exact List.ext_getElem (by simp) (by simp)) ?_ ?_
  · intro j it it' s hj e hs
    have hj : j.val < H.macs.length := by simpa [lo] using hj
    have ls : s.val.length = H.macs.length := by simpa [owned] using congrArg List.length hs
    simp only [coordinator.takes_loop2.body, e, bind_tc_ok]
    step as ⟨u, back, hu, hb⟩
    step as ⟨y, hy⟩
    have ey : bytes y.val = H.macs[j.val] := by simp [← h.macs, owned, hy]
    have eu : bytes u.val = bytes d.val := by
      have := congrArg (·[j.val]?) hs
      simpa [owned, hj, ls, hu] using this
    have : y.val.length ≤ 32 := by rw [← bytes_length, ey]; exact l3 _ (List.getElem_mem hj)
    have : u.val.length + y.deref.val.length ≤ Usize.max := by rw [bytes_inj.1 eu]; simp; omega
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    simp only [owned] at hs
    rw [hb, owned, alloc.vec.Vec.set_val_eq, List.map_set, hs, hw]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_set, List.getElem_mapIdx]
    split_ifs <;> first | rfl | omega | skip
    subst_vars; simp [eu, ey]
  · intro it it' s e hs
    simp only [coordinator.takes_loop2.body, e, bind_tc_ok]
    refine ⟨_, rfl, hs.trans (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
    simp only [List.getElem_mapIdx, List.getElem_map]
    rw [if_pos (by simpa [lo] using h2)]
theorem xorAll_le (l : List Bytes) : (xorAll l).length ≤ 32 := by
  have : ∀ (l : List Bytes) (a : Bytes), (l.foldl xorBytes a).length ≤ a.length := fun l => by
    induction l with
    | nil => simp
    | cons y l ih => exact fun a => (ih _).trans (by simp [xorBytes])
  exact (this l (zeros 32)).trans (by rw [zeros, List.length_replicate])
theorem handed_lengths {o m H} (e : handSums p o m = .ok H) : (H.attempts.length = count o 0 ∧ H.kits.length = count o 1 ∧ H.coins.length = count o 2) ∧
    ∀ y ∈ H.macs, y.length ≤ 32 := by
  unfold handSums at e
  dsimp only at e
  split at e
  · cases e
  have hx := (fun (x : Option Handed) (e : orElse Abort.Malformed x = .ok H) => show x = some H by cases x <;> simp_all [orElse]) _ e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
  obtain ⟨_, -, a, ha, k, hk, rfl⟩ := hx
  have la := congrArg List.length (Frazil.Desk.Proof.mapM_eq ha)
  have lk := congrArg List.length (Frazil.Desk.Proof.mapM_eq hk)
  refine ⟨by simpa using ⟨by simpa using la.symm, by simpa using lk.symm⟩, fun y hy => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
  exact xorAll_le _
theorem count_at (o : Order) (i : Usize) (h : i.val < 3) : Array.index_usize o.counts i ⦃ r => r.val = count o i.val ⦄ := by
  step as ⟨r, hr⟩
  rw [count, nats, hr, getElem!_pos _ _ (by simpa using h), List.getElem_map]

def added (g : Record) (b : Board) (i : ℕ) (rid : Bytes) (o : Order) (h : Handed) : List Bytes × Board :=
  (h.macs.map ((h.attempts.flatMap fun k => shownBytes k.w ++ k.shown) ++ h.coins.flatten ++ ·),
    { b.inPool i fun x => { x with attempts := x.attempts ++ itemsOf rid 0 (count o 0), kits := x.kits ++ itemsOf rid 1 (count o 1)
                                   coins := x.coins ++ itemsOf rid 2 (count o 2) } with
      batches := b.batches ++ [⟨rid, o, h, count o 0 + count o 1 + count o 2⟩], turn := (b.turn + count o 0) % g.profile.m.val })
theorem add_eq (g : Record) (b : Board) (rid o m) : b.add g rid o m = match b.poolOf o.signers.val, handSums g.profile o m with
    | none, _ => .error .Order
    | some _, .error e => .error e
    | some i, .ok H => if ∀ s ∈ b.batches, s.rid.take 8 ≠ rid.take 8 then .ok (added g b i rid o H) else .error .Used := by
  unfold Board.add
  rcases b.poolOf o.signers.val with _ | i <;> rcases handSums g.profile o m with _ | H <;> try rfl
  simp only [need]
  split <;> rfl

variable [X : Ext]
theorem add_spec' {aes} (hX : Standard X aes) (h : At c b) (s : Small b) (rid : Digest) (o : Order) (f : Fits c.record.profile o) (m : Messages) :
    Coordinator.add c rid o m ⦃ Gave (owned ·.val) c (match b.add c.record (bytes rid.val) o (owned m.val) with
      | .ok y => (.ok y.1, y.2)
      | .error e => (.error e, b)) ⦄ := by
  have W := hX.words
  have := umax W
  have hp := h.core.row
  have z := sizes hp
  have fit := fun y => add_fit (g := c.record) (rid := bytes rid.val) (m := owned m.val) (y := y) W hp h.fit f fun H e => (handed_lengths e).1
  unfold Coordinator.add
  rw [add_eq] at fit ⊢
  refine spec_bind (pool_spec h.core h.fit.pools.1 o.signers) fun r hr => ?_
  rcases e : b.poolOf o.signers.val with _ | i <;> rw [e] at hr fit
  · subst hr
    simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      using ⟨rfl, moved_refl h⟩
  obtain ⟨j, rfl, rfl⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind ((adds_holds X aes hX _ m hp).2 o f).1 fun r hr => ?_
  rcases r with k | k <;> rcases e' : handSums c.record.profile o (owned m.val) with H | H <;> rw [e'] at hr fit <;> simp only [Matches] at hr <;>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from] at fit ⊢
  swap
  · exact (spec_ok _).2 ⟨hr, moved_refl h⟩
  have lb := h.batches.length_eq
  refine spec_bind (Pₘ := fun r : Bool => r = true ↔ ∃ s ∈ b.batches, s.rid.take 8 = (bytes rid.val).take 8) ?_ fun held hh => ?_
  · unfold Coordinator.add_loop0
    refine index_loop _ (fun k (r : Bool) => r = true ↔ ∃ s ∈ b.batches.take k, s.rid.take 8 = (bytes rid.val).take 8) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' r hk e hr
      have hk : k.val < b.batches.length := by simpa [lb] using hk
      obtain ⟨lt, hs⟩ := forall₂_at h.batches (List.getElem?_eq_getElem hk)
      simp only [Coordinator.add_loop0.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      rw [slice_eq, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hk]
      simp only [Bool.or_eq_true, hr, decide_eq_true_eq, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← hs.1, hy, hu, hv,
        ← bytes_take, bytes_inj, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice]
    · intro it it' r e hr
      simp only [Coordinator.add_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lb])] at hr⟩
  split
  · rw [if_neg (by simpa using hh.1 ‹_›)]; exact (spec_ok _).2 ⟨rfl, moved_refl h⟩
  have new : ∀ s ∈ b.batches, s.rid.take 8 ≠ (bytes rid.val).take 8 := fun s hs e => ‹¬ _› (hh.2 ⟨s, hs, e⟩)
  rw [if_pos new] at fit ⊢
  obtain ⟨⟨l0, l1, l2⟩, l3⟩ := handed_lengths e'
  obtain ⟨f0, f1, f2, -⟩ := f
  step with takes_spec W hp k hr (by omega) (by omega) l3 as ⟨out, ho⟩
  obtain ⟨x, hx, -⟩ := poolOf_some e
  have hx : b.pools[j.val]? = some x := hx
  obtain ⟨-, m0, m1, m2⟩ := s.2.2.2 x (List.mem_of_getElem? hx)
  set G : ℕ → Pool → Pool := fun n x => { x with
    attempts := x.attempts ++ if 0 < n then itemsOf (bytes rid.val) 0 (count o 0) else []
    kits := x.kits ++ if 1 < n then itemsOf (bytes rid.val) 1 (count o 1) else []
    coins := x.coins ++ if 2 < n then itemsOf (bytes rid.val) 2 (count o 2) else [] } with hG
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec coordinator.Pool => List.Forall₂ IsPool v.val (b.pools.modify j.val (G 3))) ?_ fun v hv => ?_
  · unfold Coordinator.add_loop1
    refine index_loop _ (fun n (v : alloc.vec.Vec coordinator.Pool) => List.Forall₂ IsPool v.val (b.pools.modify j.val (G n))) _ _ _ _ (by simp)
      (by rw [modify_same hx (by simp [hG])]; exact h.pools) ?_ fun it it' v e hv => ?_
    · intro n it it' v hn e hv
      have hn : n.val < 3 := hn
      have gx : (b.pools.modify j.val (G n.val))[j.val]? = some (G n.val x) := by simp [hx]
      obtain ⟨lt, px⟩ := forall₂_at hv gx
      obtain ⟨fa, fk, fc, ef, ea, ek, ec⟩ := IsPool.free px
      simp only [Coordinator.add_loop1.body, e, bind_tc_ok]
      step as ⟨q, back, hq, hb⟩
      step as ⟨u, back', hu, hb'⟩
      step with count_at o n hn as ⟨i, hi⟩
      have la := congrArg List.length ea; have lk := congrArg List.length ek; have lc := congrArg List.length ec
      have three : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by omega
      step with fill_spec W u rid n i hn (by
        rcases three with t | t | t <;> simp [hu, hq, ef, t, hi, hG, items] at la lk lc ⊢ <;> omega) as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      have := forall₂_set hv (x := { q with free := back' w }) (f := fun _ => G (n.val + 1) x) gx ⟨hq ▸ px.1, hq ▸ px.2.1, ?_, hq ▸ px.2.2.2⟩
      · rw [hb, alloc.vec.Vec.set_val_eq]
        convert this using 1
        refine List.ext_getElem? fun t => ?_
        by_cases c : j.val = t
        · subst c; simp [hx]
        · simp [c]
      · rcases three with t | t | t <;> simp [hb', hq, ef, t, hw, hu, hi, ea, ek, ec, hG]
    · simp only [Coordinator.add_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, hv⟩
  step with count_at as ⟨i1, h1⟩
  step with count_at as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with count_at as ⟨i4, h4⟩
  step as ⟨left, hl⟩
  have := s.2.2.1
  step as ⟨v1, hv1⟩
  step with count_at as ⟨i5, h5⟩
  have := h.fit.plain.2.1; have := h.plain.2.2.1
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  have ⟨p1, p2, _, p4, p5⟩ := h.plain
  refine ⟨ho, ⟨h.fixed, ⟨p1, p2, by rw [h7, h6, h5, ← this]; rfl, p4, p5⟩, by simpa [hG, Board.inPool, added] using hv,
    hv1 ▸ forall₂_push h.batches ⟨rfl, rfl, hr, by dsimp only; omega⟩, h.run, fit _ rfl⟩, Same.refl c⟩

theorem request_spec {aes} (hX : Standard X aes) (h : At c b) (m : Messages) (o : Order) : let g := c.record; let p := g.profile; let m' := owned m.val
    if m'.length ≠ p.m.val + p.t.val ∨ ¬ Fits p o ∨ b.poolOf o.signers.val = none then Coordinator.request c o m = .ok (.Err .Order, c)
    else if ∃ x ∈ m', x.length ≠ 64 then Coordinator.request c o m = .ok (.Err .Malformed, c) else
      let request := Board.requestFor g o m'
      ∀ x, frazil.batch.plan p.inner c.terms (inner o) = .ok x → match x with
        | .Err e => Coordinator.request c o m = .ok (.Err e, c)
        | .Ok plan => ∀ (id : Digest) R, bytes id.val = batchName request → Relay.new plan id = .ok R →
          Coordinator.request c o m ⦃ Gave (bytes ·.val) c (.ok request, { b with work := some (o, batchName request, R) }) ⦄ := by
  have W := hX.words
  have mx := umax W
  have hp := h.core.row
  have z := sizes hp
  have lm : (owned m.val).length = m.val.length := by simp [owned]
  have eq {α : Type} {x : Result α} {a : α} (k : x ⦃ r => r = a ⦄) : x = ok a := let ⟨_, e, r⟩ := spec_imp_exists k; r ▸ e
  dsimp only
  split_ifs with c1 c2
  · refine eq ?_
    unfold Coordinator.request
    step as ⟨n, hn⟩
    split
    · exact (spec_ok _).2 rfl
    step with order_fits_spec W hp o as ⟨f, hf⟩
    split
    swap
    · exact (spec_ok _).2 rfl
    refine spec_bind (pool_spec h.core h.fit.pools.1 o.signers) fun r hr => ?_
    rw [(c1.resolve_left (by rw [not_not, lm, ← hn]; scalar_tac)).resolve_left (not_not.2 (hf.1 ‹_›))] at hr
    simp [hr, core.result.Result.is_err]
  all_goals
    simp only [not_or, not_not] at c1
    obtain ⟨len, f, pl⟩ := c1
    obtain ⟨i, e⟩ := Option.ne_none_iff_exists'.1 pl
    have start : ∀ Q, (coordinator.digests m >>= fun r1 => match r1 with
        | .Ok val => do
          let (v, val1) ← alloc.vec.Vec.split_off core.core.clone.CloneGlobal val c.record.profile.m
          let s1 ← core.slice.SliceArray.as_flattened v.deref
          let body ← order.Order.encode o s1
          let preparers ← frazil.profile.Profile.all c.record.profile.inner
          let r2 ← frazil.batch.plan c.record.profile.inner c.terms (inner o)
          match r2 with
          | .Ok plan => do
            let q : seed_engine.name.Request := ⟨c.record.kid, c.record.group.setup, preparers, 0#u32, body, val1⟩
            let rid ← seed_engine.name.Request.name q (Std.Array.to_slice (Std.Array.empty U8))
            let r3 ← Relay.new plan rid
            let v1 ← seed_engine.name.Request.encode q
            ok (core.result.Result.Ok v1, { c with work := some (o, rid, r3) })
          | .Err e => ok (.Err e, c)
        | .Err e => ok (.Err e, c)) ⦃ Q ⦄ → Coordinator.request c o m ⦃ Q ⦄ := fun Q hQ => by
      unfold Coordinator.request
      step as ⟨n, hn⟩
      rw [if_neg (by rw [lm, ← hn] at len; scalar_tac)]
      step with order_fits_spec W hp o as ⟨t, ht⟩
      rw [if_pos (ht.2 f)]
      refine spec_bind (pool_spec h.core h.fit.pools.1 o.signers) fun r hr => ?_
      rw [e] at hr
      obtain ⟨j, rfl, -⟩ := hr
      simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, inner_eq W hp]
      convert hQ using 3 with r1
      cases r1 <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      congr 1; funext ⟨_, _⟩; simp only [uncurry_apply_pair]
      congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext r2
      cases r2 <;> simp only [bind_tc_ok]
  · refine eq (start _ (spec_bind (digests_spec m) fun r hr => ?_))
    rcases r with v | e
    · exact absurd c2 (by simpa using hr.1)
    · rw [hr.1]; exact (spec_ok _).2 rfl
  intro x hx
  set request := Board.requestFor c.record o (owned m.val) with hrq
  have mid : ∀ Q, (∀ val1 body preparers, requestBytes ⟨c.record.kid, c.record.group.setup, preparers, 0#u32, body, val1⟩ = request →
      body.val.length + 64 * val1.val.length < 2 ^ 20 → (match x with
          | .Ok plan => do
            let q : seed_engine.name.Request := ⟨c.record.kid, c.record.group.setup, preparers, 0#u32, body, val1⟩
            let rid ← seed_engine.name.Request.name q (Std.Array.to_slice (Std.Array.empty U8))
            let r3 ← Relay.new plan rid
            let v1 ← seed_engine.name.Request.encode q
            ok (core.result.Result.Ok v1, { c with work := some (o, rid, r3) })
          | .Err e => ok (.Err e, c)) ⦃ Q ⦄) → Coordinator.request c o m ⦃ Q ⦄ := fun Q hQ => by
    refine start _ (spec_bind (digests_spec m) fun r hr => ?_)
    rcases r with all | e
    swap
    · exact absurd hr.2 c2
    have la : all.val.length = c.record.profile.m.val + c.record.profile.t.val := by rw [← len, ← hr.2]; simp
    dsimp only
    step with split_spec _ all c.record.profile.m (by rw [la]; exact Nat.le_add_right ..) as ⟨v, w, hv, hw⟩
    have fl : bytes (v.val.flatMap (·.val)) = ((owned m.val).drop c.record.profile.m.val).flatten := by
      rw [← hr.2, ← List.map_drop, ← hv]; simp [bytes, List.map_flatMap, List.flatMap_def, Function.comp_def]
    have ll : (v.val.flatMap (·.val)).length = 64 * c.record.profile.t.val := by simp [List.length_flatMap, hv, la, mul_comm]
    rw [core.slice.SliceArray.as_flattened, dif_pos (by rw [deref_val, ll]; omega), bind_tc_ok]
    refine spec_bind (order_encode_spec W hp o _ (by simp only [Slice.from_val, deref_val, ll]; omega)) fun body hb => ?_
    simp only [Slice.from_val, deref_val, fl] at hb
    step with Frazil.Proof.all_served hp.base.1.served as ⟨i, hi⟩
    have lb : body.val.length = 16 + 64 * c.record.profile.t.val := by
      rw [← bytes_length, hb, ← fl]; simp [orderBytes, ll]; omega
    rw [hx, bind_tc_ok]
    refine hQ w body i ?_ (by rw [lb, hw, List.length_take]; omega)
    simp only [requestBytes, hrq, Board.requestFor, hb, lb, hi, hw, List.map_take, hr.2, everyone_eq hp, List.append_assoc]
    rfl
  rcases x with plan | e
  · intro id R hid hR
    refine mid _ fun w body i eq l => ?_
    dsimp only
    step with nameRequest_spec ⟨c.record.kid, c.record.group.setup, i, 0#u32, body, w⟩ _ (by show _ + body.val.length + 64 * w.val.length ≤ _; omega) as ⟨id', hid'⟩
    obtain rfl : id' = id := Std.Array.ext _ _ (bytes_inj.1 (by rw [hid', hid, rid, nameInput, eq, batchName]; rfl))
    rw [hR, bind_tc_ok]
    step with encodeRequest_spec ⟨c.record.kid, c.record.group.setup, i, 0#u32, body, w⟩ (by show _ + body.val.length + 64 * w.val.length ≤ _; omega) as ⟨v, hv⟩
    exact ⟨hv.trans eq, hid ▸ works h (some (o, id', R)) (by rintro _ ⟨⟩; exact f)⟩
  · exact eq (mid _ fun _ _ _ _ _ => (spec_ok _).2 rfl)

theorem batches : Batches := fun aes hX c b h s m => by
  refine ⟨fun S => ⟨enrolled_spec hX h s S m, retire_spec hX.words h s S⟩, request_spec hX h m, ?_⟩
  have hw := h.plain.2.2.2.1
  have m0 := works h none fun _ h => nomatch h
  rcases e : c.work with _ | ⟨o, id, R⟩ <;> rw [e] at hw <;> simp only [hw, Option.map_none, Option.map_some]
  · have : ({ c with work := none } : Coordinator) = c := by rw [← e]
    simp [Coordinator.batch, Coordinator.handed, e, core.option.Option.take, this]
  have f : Fits c.record.profile o := h.fit.plain.2.2.2 _ hw
  refine ⟨fun x R' last h1 h2 => ?_, fun last h1 => ?_⟩
  · have := works h (some (o, id, R')) (by rintro _ ⟨⟩; exact f)
    cases x <;> simpa [Coordinator.batch, e, h1, h2, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using this
  · unfold Coordinator.handed
    simp only [e, core.option.Option.take, h1, bind_tc_ok, uncurry_apply_pair]
    cases last <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact (spec_ok _).2 ⟨rfl, m0⟩
    · exact spec_mono (add_spec' hX m0.1 s id o f m) fun _ k => gave_after (Same.refl c) k

end Refine.OutsideTables.Desk.Proof
