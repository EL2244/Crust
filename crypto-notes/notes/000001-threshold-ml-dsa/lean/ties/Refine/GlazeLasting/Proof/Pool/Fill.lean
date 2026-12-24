import Refine.GlazeLasting.Proof.Use.Request
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.GlazeLasting.Proof.Pool.Go
import Refine.GlazeJoined.Proof.Base.Key
/-! # The padded shares, the strings of List and the block of a number -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs

theorem lend {T : Type} [Inhabited T] (v : alloc.vec.Vec T) {i : Usize} (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (v.val[i.val]!, v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, b⟩, e, h1, h2⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  rw [e, getElem!_pos v.val _ h]; exact congrArg ok (Prod.ext h1 h2)
theorem word_at {s : List U64} {x : List F} (h : Holding s x) {i} (hi : i < x.length) : MoulinUnaided.Word s[i]! x[i]! := by
  have l := h.size_eq
  have := List.getElem_of_eq h (i := i) (by simp; omega)
  rw [getElem!_pos s i (by omega), getElem!_pos x i hi]
  simpa [nats, MoulinUnaided.Word] using this
theorem holding_push {s : List U64} {x : List F} (h : Holding s x) {a v} (e : MoulinUnaided.Word a v) : Holding (s ++ [a]) (x ++ [v]) := by
  unfold Holding at *
  rw [nats_append, h, List.map_append]; exact congrArg _ (congrArg (· :: []) e)
theorem four_eq {a : Std.Array glaze_proof.field.Fp 4#usize} {y : List F} (h : ∀ j < 4, fp a.val[j]! = y[j]!) : fourOf a = four y := by
  funext j
  have := h j j.2
  simp only [fourOf, four, ← this]
  rw [getElem!_pos (a.val.map fp) j.val (by simp), getElem!_pos a.val j.val (by simp), List.getElem_map]

variable [Ext] (w : Words64)
include w
theorem padded_runs [Layout.Laws] [Streams.Laws] [Session.Base] {l L s σ} (hl : LayoutIs l L) (hs : SessionIs s σ) (hn : L.used ≤ σ.slots.length)
    (blocks : Usize) (hb : blocks.val = L.blocks) (sid : Std.Array U8 64#usize) :
    Runs (pool.padded l blocks s sid) (σ.pairs.padP "glaze-lasting/coin-pad" [bytes sid.val] ((List.range L.coins).map (σ.slots[L.plain ·]!) ++
      (List.range (4 * L.blocks)).map fun i => σ.slots[L.mu (i / 4) (i % 4)]!)) fun r x => Holding r.val x ∧ x.length = L.coins + 4 * L.blocks := by
  have big := w.max
  have c1 := hl.fits.coins_le'; have c2 := hl.fits.blocks_le
  unfold pool.padded
  refine Runs.step (spec_mono (Layout.coins_spec hl) fun coins hc => Runs.step (spec_mono (Usize.mul_spec (by simp; omega)) fun i hi =>
    Runs.step (spec_mono (Usize.add_spec (by simp at hi; omega)) fun _ _ => ?_)))
  simp only [plumb]
  refine Runs.step (spec_mono (P₀ := fun (v : alloc.vec.Vec U64) => Holding v.val ((List.range L.coins).map (σ.slots[L.plain ·]!))) ?_ fun v hv => ?_)
  · unfold pool.padded_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec U64) => Holding v.val ((List.range k).map (σ.slots[L.plain ·]!))) _ _ _ _ (by simp) rfl
      (fun k it it' v hk e hv => ?_) fun it it' v e hv => ?_ <;> simp only [pool.padded_loop0.body, e, plumb]
    · have lv : v.val.length = k.val := by simpa using hv.size_eq
      have lt := Layout.plain_lt (hc ▸ hk)
      refine spec_bind (Session.Base.slots hs) fun t ht => spec_bind (Layout.plain_spec hl k (hc ▸ hk)) fun j hj => ?_
      rw [MoulinUnaided.Wire.slice_at t (by rw [ht.size_eq]; omega), bind_tc_ok]
      refine spec_bind (MoulinUnaided.secret_push _ v _ (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hu, List.range_succ, List.map_append, hj]
      exact holding_push hv (word_at ht (by omega))
    · exact (spec_ok _).2 ⟨_, rfl, hc ▸ hv⟩
  refine Runs.step (spec_mono (Usize.mul_spec (by simp; omega)) fun n hn' => ?_)
  have en : n.val = 4 * L.blocks := by simpa [hb] using hn'
  refine Runs.step (spec_mono (P₀ := fun (u : alloc.vec.Vec U64) => Holding u.val ((List.range L.coins).map (σ.slots[L.plain ·]!) ++
    (List.range (4 * L.blocks)).map fun i => σ.slots[L.mu (i / 4) (i % 4)]!)) ?_ fun u hu => ?_)
  · unfold pool.padded_loop1
    refine index_loop _ (fun k (u : alloc.vec.Vec U64) => Holding u.val ((List.range L.coins).map (σ.slots[L.plain ·]!) ++
      (List.range k).map fun i => σ.slots[L.mu (i / 4) (i % 4)]!)) _ _ _ _ (by simp) (by simpa using hv)
      (fun k it it' u hk e hu => ?_) fun it it' u e hu => ?_ <;> simp only [pool.padded_loop1.body, e, plumb]
    · have lu : u.val.length = L.coins + k.val := by simpa using hu.size_eq
      refine spec_bind (Session.Base.slots hs) fun t ht => ?_
      step as ⟨a, ha⟩
      step as ⟨b, hb'⟩
      have lt := Layout.mu_lt (L := L) (b := k.val / 4) (j := k.val % 4) (by omega) (by omega)
      refine spec_bind (Layout.mu_spec hl a b (by omega) (by omega)) fun j hj => ?_
      rw [ha, hb'] at hj
      rw [MoulinUnaided.Wire.slice_at t (by rw [ht.size_eq]; omega), bind_tc_ok]
      refine spec_bind (MoulinUnaided.secret_push _ u _ (by omega)) fun u' hu' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hu', List.range_succ, List.map_append, ← List.append_assoc, hj]
      exact holding_push hu (word_at ht (by omega))
    · exact (spec_ok _).2 ⟨_, rfl, en ▸ hu⟩
  have run := Streams.Laws.add_zero_p (Array.make 1#usize [sid.to_slice]).to_slice u.slice hs.pairs (spells "glaze-lasting/coin-pad" (by simp))
    ⟨by simp, by simp⟩ hu
  rw [show parts (Array.make 1#usize [sid.to_slice]).to_slice.val = [bytes sid.val] by simp [parts], ← Option.map_id' (x := Pairs.padP ..)] at run
  rw [← Option.map_id' (x := Pairs.padP ..)]
  rw [Option.map_id'] at run
  exact Runs.map run fun r x _ h => (spec_ok _).2 ⟨h.1, by simpa using h.2⟩
theorem fill_spec [Requests] (l : pool.Listed) {d f} (hd : Gives d f 0) (shares : Slice U64) {x} (hx : Holding shares.val x) (coins blocks : Usize)
    (few : coins.val ≤ 2 ^ 14 ∧ blocks.val ≤ 2 ^ 14) (hl : x.length = coins.val + 4 * blocks.val) (he : l.e.val = [])
    (hm : l.mu.val.length = blocks.val ∧ ∀ y ∈ l.mu.val, Words y.val) (hs : l.seeds.val.length = blocks.val) :
    pool.Listed.fill l d shares coins blocks ⦃ r => ∃ e mu seeds secrets, r.1 = { l with e, mu, seeds, secrets } ∧ Holds e.val (x.take coins.val) ∧
      (mu.val.map fourOf = (List.range blocks.val).map (fun b => four (x.drop (coins.val + 4 * b))) ∧ ∀ y ∈ mu.val, Words y.val) ∧
      strs seeds.val = (List.range blocks.val).map (fun b => read f (64 + 32 * b) 32) ∧ strs secrets.val = [read f 0 32, read f 32 32] ⦄ := by
  have big := w.max
  have ls := hx.size_eq
  unfold pool.Listed.fill
  step as ⟨a, back, ha, hback⟩
  simp only [Array.to_slice_mut, plumb]
  refine spec_bind (Glaze.fill_spec d _ hd) fun ⟨d1, s1⟩ ⟨l1, e1, g1⟩ => ?_
  simp only [plumb]
  step as ⟨a3, back1, ha3, hback1⟩
  refine spec_bind (Glaze.fill_spec d1 _ g1) fun ⟨d2, s3⟩ ⟨l2, e2, g2⟩ => ?_
  simp only [plumb]
  have a1 : a.to_slice.length = 32 := by simp
  have a2 : a3.to_slice.length = 32 := by simp
  simp only [a1, a2, zero_add] at l1 e1 l2 e2 g2
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (Std.Array U8 32#usize) × _ => strs r.1.val = (List.range blocks.val).map fun b => read f (64 + 32 * b) 32) ?_
    fun ⟨v, d3⟩ hv => ?_
  · unfold pool.Listed.fill_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec (Std.Array U8 32#usize) × _) => Gives s.2 f (64 + 32 * k) ∧ s.1.val.length = blocks.val ∧
      strs (s.1.val.take k) = (List.range k).map fun b => read f (64 + 32 * b) 32) _ _ _ _ (by simp) ⟨g2, hs, rfl⟩ ?_ ?_
    · rintro k it it' ⟨v, d⟩ hk e ⟨p1, p2, p3⟩
      dsimp only at p1 p2 p3
      simp only [pool.Listed.fill_loop0.body, e, plumb, lend v (i := k) (by omega), Array.to_slice_mut]
      refine spec_bind (Glaze.fill_spec d _ p1) fun ⟨d', t⟩ ⟨l3, e3, g4⟩ => (spec_ok _).2 ⟨_, rfl, ?_, by simp [p2], ?_⟩
      · simpa [mul_add, add_assoc] using g4
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega), List.range_succ, List.map_append, ← p3]
        simp only [strs, List.map_append, Option.toList_some, List.map_singleton]
        rw [Glaze.back_val _ _ (by simpa using l3), e3]; simp
    · rintro it it' ⟨v, d⟩ e ⟨p1, p2, p3⟩
      simp only [pool.Listed.fill_loop0.body, e, plumb]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le p2.le] at p3⟩
  simp only [plumb, alloc.vec.Vec.reserve, he, List.length_nil, zero_add, if_pos (show coins.val ≤ Usize.max by omega)]
  refine spec_bind (Pₘ := fun e : alloc.vec.Vec glaze_proof.field.Fp => Holds e.val (x.take coins.val)) ?_ fun e he' => ?_
  · unfold pool.Listed.fill_loop1
    refine index_loop _ (fun k (e : alloc.vec.Vec glaze_proof.field.Fp) => Holds e.val (x.take k)) _ _ _ _ (by simp) (by simp [he, Holds])
      (fun k it it' v hk e hv => ?_) fun it it' v e hv => ?_ <;> simp only [pool.Listed.fill_loop1.body, e, plumb]
    · have lv : v.val.length = k.val := by have := congrArg List.length hv.2; simp at this; omega
      rw [MoulinUnaided.Wire.slice_at shares (by omega), bind_tc_ok]
      refine spec_bind (Requests.moved (word_at hx (i := k.val) (by omega))) fun y hy => ?_
      refine spec_bind (alloc.vec.Vec.push_spec v y (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hu, List.take_succ_eq_append_getElem (by omega)]
      exact ⟨fun z m => (List.mem_append.1 m).elim (hv.1 z) fun m => List.mem_singleton.1 m ▸ hy.1,
        by rw [List.map_append, hv.2, List.map_singleton, hy.2, getElem!_pos x _ (by omega)]⟩
    · exact (spec_ok _).2 ⟨_, rfl, hv⟩
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun n hn => ?_
  have en : n.val = 4 * blocks.val := by simpa using hn
  refine spec_bind (Pₘ := fun m : alloc.vec.Vec (Std.Array glaze_proof.field.Fp 4#usize) => m.val.length = blocks.val ∧ (∀ y ∈ m.val, Words y.val) ∧
    ∀ i < n.val, fp (m.val[i / 4]!).val[i % 4]! = x[coins.val + i]!) ?_ fun m hm' => ?_
  · unfold pool.Listed.fill_loop2
    refine index_loop _ (fun k (m : alloc.vec.Vec (Std.Array glaze_proof.field.Fp 4#usize)) => m.val.length = blocks.val ∧ (∀ y ∈ m.val, Words y.val) ∧
      ∀ i < k, fp (m.val[i / 4]!).val[i % 4]! = x[coins.val + i]!) _ _ _ _ (by simp) ⟨hm.1, hm.2, nofun⟩
      (fun k it it' v hk e hp => ?_) fun it it' v e hv => ?_ <;> simp only [pool.Listed.fill_loop2.body, e, plumb]
    · obtain ⟨p1, p2, p3⟩ := hp
      refine spec_bind (Usize.add_spec (x := coins) (y := k) (by omega)) fun i hi => ?_
      have hi : i.val = coins.val + k.val := by simpa using hi
      rw [MoulinUnaided.Wire.slice_at shares (by omega), bind_tc_ok]
      refine spec_bind (Requests.moved (word_at hx (i := i.val) (by omega))) fun y hy => ?_
      step as ⟨q, hq⟩
      have lq : q.val < v.val.length := by omega
      step as ⟨a, back, ha, hback⟩
      rw [← getElem!_pos v.val q.val lq] at ha
      subst ha hback
      step as ⟨r, hr⟩
      refine spec_bind (Array.update_spec _ r y (by simp; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, by simp [p1], fun t ht => ?_, fun j hj => ?_⟩
      · rw [alloc.vec.Vec.set_val_eq] at ht
        rcases List.mem_or_eq_of_mem_set ht with m | rfl
        · exact p2 t m
        · intro c hc
          rw [hz, Array.set_val_eq] at hc
          rcases List.mem_or_eq_of_mem_set hc with m | rfl
          · exact p2 _ (by rw [getElem!_pos v.val _ (by omega)]; exact List.getElem_mem _) c m
          · exact hy.1
      · rw [alloc.vec.Vec.set_val_eq]
        by_cases c : j / 4 = q.val
        · rw [c, List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set_self (by omega), Option.getD_some, hz, Array.set_val_eq]
          by_cases c' : j % 4 = r.val
          · rw [c', List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set_self (by simp; omega), Option.getD_some, hy.2, hi,
              show j = k.val by omega]
          · rw [List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set_ne (Ne.symm c'), ← List.getElem!_eq_getElem?_getD, ← c]
            exact p3 j (by omega)
        · rw [List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD]
          exact p3 j (by omega)
    · exact (spec_ok _).2 ⟨_, rfl, hv⟩
  obtain ⟨m1, m2, m3⟩ := hm'
  refine (spec_ok _).2 ⟨_, _, _, _, rfl, he', List.ext_getElem (by simp [m1]) fun b h1 _ => ?_, m2, hv, ?_⟩
  · have hb : b < blocks.val := by simpa [m1] using h1
    simp only [List.getElem_map, List.getElem_range]
    refine four_eq fun j hj => ?_
    have := m3 (4 * b + j) (by omega)
    rw [show (4 * b + j) / 4 = b by omega, show (4 * b + j) % 4 = j by omega, getElem!_pos m.val b (by omega)] at this
    rw [this, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop, add_assoc]
  · obtain ⟨p, q, e⟩ := List.length_eq_two.1 (show l.secrets.val.length = 2 by simp)
    simp only [hback1, hback, Array.set_val_eq, e, strs]
    simp [Glaze.back_val (N := 32#usize) _ _ l1, Glaze.back_val (N := 32#usize) _ _ l2, e1, e2]
theorem party_spec {r ρ} (h : Reads r ρ) (hj : ρ.place < ρ.size) : r.party ⦃ x => x.val = ρ.party ∧ x.val < 128 ⦄ := by
  have e := h.request.set
  have l : r.request.set.val.length = ρ.size := by rw [Run.size, ← e, nats_length]
  have p := h.numbers.2.1
  unfold pool.Run.party
  rw [vec_at _ (by omega)]
  have v : (r.request.set.val[r.place.val]!).val = ρ.party := by
    rw [Run.party, ← e, ← p, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by simp; omega)]; simp [nats]
  refine (spec_ok _).2 ⟨v, v ▸ h.request.fits.2.2.2.1 _ ?_⟩
  rw [Run.party, getElem!_pos ρ.ask.set ρ.place hj]; exact List.getElem_mem _
theorem block_spec {r ρ} (h : Reads r ρ) (hj : ρ.place < ρ.size) (hs : ρ.seeds.length = ρ.ask.L.blocks) (K : glaze_joined.keys.Key) (ν)
    (hk : Small 31 (ip K.tested.kappa)) (b : Usize) (hb : b.val < ρ.ask.L.blocks) :
    r.block K b ⦃ x => Relation.blockOf x = ρ.block (keyWith K ν) b.val ⦄ := by
  have l : r.listed.seeds.val.length = ρ.ask.L.blocks := by rw [← hs, ← h.kept.1, strs, List.length_map]
  unfold pool.Run.block pool.Run.sid
  simp only [plumb]
  refine spec_bind (party_spec w h hj) fun p hp => spec_bind (GlazeJoined.context_spec _ _ _) fun c hc => ?_
  rw [vec_at _ (by omega), bind_tc_ok]
  refine spec_bind (GlazeJoined.kappa_spec K hk) fun k hk' => (spec_ok _).2 ?_
  have sid : bytes r.channel.sid.val = ρ.ch.sid := h.channel.sid
  rw [GlazeJoined.context_cast, hp.1, sid] at hc
  simp only [Relation.blockOf, Run.block, Run.sid, hc, hk', keyWith, ← h.kept.1]
  rw [Glaze.strs_index _ _ (by omega), getElem!_pos _ _ (by omega)]
end Refine.GlazeLasting.Pool
