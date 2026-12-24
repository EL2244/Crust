import Refine.Glaze.Proof.Public
import Refine.GlazeEngine.Proof.Meets
import Refine.GlazeEngine.Proof.Request
import Refine.Glaze.Proof.Start.Apart
/-! # The starts of src/pool.rs, and the claim on a pool -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open Refine.Glaze (cshake stream digest two keyOf coinsOf strs Runs)
open Refine.Mldsa (read)
variable [X : glaze_engine.Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : place.Placement} {a : Ask}
  {B : Box I pl.layout En σ} {run : Run ω} (w : Wide)

omit X in
theorem set_eq (u v : alloc.vec.Vec Usize) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize u v ⦃ b => b = true ↔ nats u.val = nats v.val ⦄ := by
  have inj : nats u.val = nats v.val ↔ u.val = v.val := (List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq).eq_iff
  rw [show alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize u v = core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize u.deref v.deref by
    simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]]
  exact spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ fun x y => by simp) fun b hb => by rw [hb, inj, Slice.eq_iff]; simp
omit X in
theorem request_clone (q : pool.Request) : pool.Request.Insts.CoreCloneClone.clone q = ok q := by
  have arr {N} (x : Std.Array U8 N) : core.array.CloneArray.clone core.clone.CloneU8 x = ok x := by
    obtain ⟨y, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 x fun _ _ => rfl)
    rw [e, ← h]
  unfold pool.Request.Insts.CoreCloneClone.clone
  rw [vec_clone _ _ fun _ => rfl]
  cases e : q.«name» <;> simp only [Std.lift, bind_tc_ok, arr, core.option.Option.Insts.CoreCloneClone.clone, ← e]
omit X in
theorem few_of (h : a.Placed) : a.set.length ≤ 128 := by
  have nd : a.set.Nodup := (List.isChain_iff_pairwise.1 h.2.2.1).imp ne_of_lt
  simpa using (List.subperm_of_subset nd (l₂ := List.range 128) fun i hi => List.mem_range.2 (h.2.2.2.1 i hi).1).length_le
omit X in
theorem seated (h : a.Placed) (sg : σ.signers = a.indices) (crs : σ.crs = some (a.seed cshake)) (seat : σ.place < a.set.length) (key p) :
    Seated (a.channel cshake σ.place key p) σ := by
  refine ⟨by simp only [Chan.seat, Ask.channel, ← sg, ← crs], by simpa [sg, Ask.indices] using seat, ?_, fun i hi => ?_⟩ <;> rw [sg] at *
  · exact List.isChain_map_of_isChain _ (fun _ _ h => Nat.succ_lt_succ h) h.2.2.1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have := (h.2.2.2.1 j hj).1; omega
omit X in
theorem place_spec (K : glaze.session.Key) (v : alloc.vec.Vec Usize) (nd : (nats v.val).Nodup) :
    pool.Pool.party_loop ⟨0#usize, v.len⟩ K v v.len ⦃ r => r.1 = K ∧ r.2.val = (nats v.val).idxOf K.id.val ⦄ := by
  have len : (nats v.val).length = v.val.length := by simp [nats]
  unfold pool.Pool.party_loop
  refine index_loop _ (fun i (x : Usize) => x.val = if (nats v.val).idxOf K.id.val < i then (nats v.val).idxOf K.id.val else v.val.length)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < v.val.length := by simpa using hi
    have at' : (nats v.val)[i.val]'(len ▸ hi) = (v.val[i.val]!).val := by simp [nats, hi]
    simp only [pool.Pool.party_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ hi]
    split
    · rename_i c
      have : (nats v.val).idxOf K.id.val = i.val := by rw [← c, ← at']; exact nd.idxOf_getElem _ _
      exact (spec_ok _).2 ⟨_, rfl, by rw [this, if_pos (by omega)]⟩
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, h.trans (if_congr ⟨by omega, fun lt => lt_of_le_of_ne (by omega) fun same => c ?_⟩ rfl rfl)⟩
      exact UScalar.eq_of_val_eq (by rw [← at']; simp only [← same]; exact List.getElem_idxOf _)
  · intro it it' x e h
    simp only [pool.Pool.party_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, rfl, h.trans ?_⟩
    have := List.idxOf_le_length (a := K.id.val) (l := nats v.val)
    split_ifs with c
    · rfl
    · simp at c; omega
section
variable {t : task.Task} (ht : partsOf t = a.task cshake ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices) (few : a.set.length ≤ 128)
include ht few
omit X in
theorem task_signers : t.signers.val.length ≤ 128 := by
  have := congrArg List.length ht.2.2
  simp [nats, Ask.indices] at this; omega
include w in
theorem write_task : task.Task.write t ⦃ y => bytes y.val = encode (a.task cshake) ∧ y.val.length < 2 ^ 61 ⦄ := by
  unfold Wide at w
  have len := task_signers ht few
  have six : (partsOf t).length = 6 := by rw [ht.1]; rfl
  have all : ∀ p ∈ partsOf t, p.length ≤ 1000 := fun p hp => by
    have none : t.resharing = none := by cases e : t.resharing <;> simp [partsOf, e] at six ⊢
    have n : ((t.name.map (bytes ·.val)).getD []).length ≤ 64 := by cases t.name <;> simp
    simp only [partsOf, none, Option.map_none, Option.getD_none, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (simp [wide_length, nats, -List.length_flatMap] <;> omega)
  unfold task.Task.write
  refine spec_bind (parts_spec (by omega)) fun v hv => ?_
  rw [← deref_val] at hv
  refine spec_bind (encode_owned_spec _ (hv ▸ fun p hp => by have := all p hp; omega) ?_) fun u hu => ?_
  · have := List.sum_le_card_nsmul ((partsOf t).map (·.length + 10)) 1010 (by simpa using fun p hp => by have := all p hp; omega)
    rw [hv]; simp only [List.length_map, smul_eq_mul] at this; omega
  simp only [secret_deref, bind_tc_ok]
  refine spec_mono (to_vec_spec _) fun r hr => ⟨by rw [hr, deref_val, hu, hv, ht.1], ?_⟩
  rw [← bytes_length, hr, deref_val, hu, hv]
  have := length_flatMap_le (l := partsOf t) (g := fun p => leftEncode (8 * p.length) ++ p) (c := 2000) fun p hp => by
    have := all p hp
    have : Nat.clog 256 (8 * p.length + 1) ≤ 2 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
    simp [leftEncode]; omega
  exact this.trans_lt (by omega)
omit X in
theorem channel_spec {j : Usize} {k : alloc.vec.Vec U8} {key} {seed} (hs : bytes seed.val = a.seed cshake) (p : Bool)
    (hk : p → j.val < a.set.length ∧ k.val.length = 32 * a.set.length ∧ ∀ i < a.set.length, i ≠ j.val → key i = ((bytes k.val).drop (32 * i)).take 32) :
    channel.Channel.party t 0#usize j k (some seed) ⦃ n => ChannelIs { n with is_party := p } (a.channel cshake j.val key p) ∧ n.is_party ⦄ := by
  unfold channel.Channel.party parties.Parties.of
  simp only [Rust.vec_clone, bind_tc_ok]
  refine (spec_ok _).2 ⟨⟨by simp [partiesOf, Ask.channel, ht.2.1, ht.2.2], ⟨by simpa [Ask.channel, Ask.indices] using few, by simp [Ask.channel],
    fun _ => rfl⟩, rfl, by simp [Ask.channel, bytes]; rfl, by simp [Ask.channel, bytes]; rfl, rfl, rfl, congrArg some ht.1,
    fun _ e => Option.some.inj e ▸ rfl, congrArg some hs, nofun, fun c => ?_⟩, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hk c
  simp only [Ask.channel, Parties.others, Parties.places, Ask.indices, List.length_map, Nat.add_zero, List.mem_range, List.length_range]
  exact ⟨h1, h2, fun i hi => have := List.nodup_range.mem_erase_iff.1 hi; h3 i (List.mem_range.1 this.2) this.1⟩
end
include w
theorem new_spec {far} (follows : Follows pl far B run) {c ch} (seat : Seated ch σ) (alone : ¬ ch.parties.reshare) {coins C} (hc : CoinsIs coins C)
    (st : ch.party → C.st ≠ none) {o own} (ho : OwnIs a ch o own) : pool.Pool.new I c coins pl far o ⦃ s => s.channel = c ∧
      ∀ c', PoolIs a B run { s with channel := c' } ch ⟨a, own, C, .start, (none, []), .nonces⟩ (nonces .signers) ⦄ := by
  unfold pool.Pool.new
  simp only [place.Placement.impl.layout, bind_tc_ok]
  exact spec_bind (prep_new w B (ch := ch) follows.1) fun p hp => spec_bind follows.2.2 fun g hg =>
    (spec_ok _).2 ⟨rfl, fun _ => ⟨seat, alone, hp.1.1, rfl, ho, hc, rfl, hg, hp.1, rfl, hp.2, st, rfl⟩⟩
omit w
theorem pools : Pools := by
  intro w E ε ω I En σ q pl B run a ready placed' follows sg crs
  have big := usize_big
  obtain ⟨good, -, laid⟩ : a.Placed ∧ _ ∧ Prog.PlacementIs a.model pl := placed w placed'
  have task' : q.task ⦃ t => partsOf t = a.task cshake ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices ⦄ := task_spec w good
  have seed' : q.seed ⦃ s => bytes s.val = a.seed cshake ⦄ := seed_spec w q
  have es : nats q.set.val = a.set := rfl
  have ea : askOf q = a := rfl
  have eg : bytes q.group.val = a.group := rfl
  have er : q.row.val = a.row := rfl
  clear_value a
  have few := few_of good
  have meets := pool_meets (run := run) w good.2.2.1 laid.attempts sg follows.2.1 follows.1
  have len : q.set.val.length = a.set.length := by simp [← es, nats]
  refine ⟨PoolIs a B run, fun c => ⟨fun yes p st y h => ?_, coordinator_of (coordinator_same w (meets c))⟩, fun c K y seed seat => ?_, fun seat => ?_⟩
  · have same : (fun s ch st fs => PoolIs a B run s ch st fs ∧ (ch.party → ready c → B.Ready c)) = PoolIs a B run := by
      funext s ch st fs; simp only [eq_true yes, implies_true, and_true]
    have m := meets c
    rw [same] at m
    convert round_runs w m p st y h using 1
    exact if_congr ⟨fun ⟨g, e⟩ => ⟨_, e, rfl⟩, fun ⟨⟨_, g⟩, e, h⟩ => ⟨g, by cases h; exact e⟩⟩ rfl rfl
  · have no {P : Prop} {β} {f : Unit → Except Abort β} {R} (h : ¬ P) : ok (core.result.Result.Err error.Abort.Task) ⦃ r =>
        Wire.Ends (α := session.Party (pool.Pool E) × alloc.vec.Vec U8) R r (check .Task P >>= f) ⦄ := by
      rw [check, if_neg h]; exact (spec_ok _).2 rfl
    unfold pool.Pool.party Pooling.party
    simp only [placed', asks, bind_tc_ok]
    refine spec_bind task' fun t ht => ?_
    unfold task.Task.is
    obtain ⟨v, ev, hv, lv⟩ := spec_imp_exists (write_task w ht few)
    simp only [ev, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (same_spec _ _) fun b hb => ?_
    rw [deref_val, ← bytes_inj, hv, @eq_comm _ (encode _)] at hb
    cases b <;> simp only [Wire.check_eq, asks, bind_tc_ok, if_true, if_false]
    · exact no fun h => absurd (hb.2 h.2.1) nofun
    refine spec_bind (place_spec K q.set (es ▸ (List.isChain_iff_pairwise.1 good.2.2.1).imp ne_of_lt)) fun ⟨K', j⟩ ⟨eK, hj⟩ => ?_
    obtain rfl : K = K' := eK.symm
    replace hj : j.val = a.set.idxOf K.id.val := es ▸ hj
    have two := good.1
    simp only [Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    have hi : i.val = a.set.length - 1 := by rw [hi, ← len]; simp
    have at' (k) (hk : k < a.set.length) : a.set[k] = (q.set.val[k]!).val := by simp [← es, nats, show k < q.set.val.length by omega]
    have lp : (keyOf K).pairs.length = K.pairs.val.length := by simp [keyOf, strs]
    rw [Prog.vec_at' _ (by omega), bind_tc_ok]
    refine spec_bind (Pₘ := fun x : _ × Bool => x.1 = K ∧ (x.2 = true ↔ K.id.val ∈ a.set ∧ ∀ k ∈ a.set, k < K.pairs.val.length)) ?_
      fun ⟨K', b⟩ ⟨eK, hb'⟩ => ?_
    · have mem : j.val < a.set.length ↔ K.id.val ∈ a.set := by rw [hj]; exact List.idxOf_lt_length_iff
      have last := at' i (by omega)
      split
      · refine (spec_ok _).2 ⟨rfl, ?_⟩
        rw [decide_eq_true_iff, and_iff_right (mem.1 (by scalar_tac))]
        refine ⟨fun h k hk => ?_, fun h => by have := h _ (List.getElem_mem (show i.val < _ by omega)); scalar_tac⟩
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hk
        have : a.set[n] ≤ a.set[i.val]'(by omega) := by
          rcases (show n ≤ i.val by omega).eq_or_lt with rfl | c
          exacts [le_rfl, (List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 good.2.2.1) _ _ hn (by omega) c).le]
        scalar_tac
      · exact (spec_ok _).2 ⟨rfl, nofun, fun h => absurd (mem.2 h.1) (by scalar_tac)⟩
    obtain rfl : K = K' := eK.symm
    cases b <;> simp only [Std.uncurry_apply_pair, asks, bind_tc_ok, if_true, if_false, array_eq]
    · exact no fun h => absurd (hb'.2 ⟨h.2.2.1, lp ▸ h.2.2.2.1⟩) nofun
    obtain ⟨mem, room⟩ := hb'.1 rfl
    by_cases grp : K.group = q.group <;> simp only [grp, decide_true, decide_false, asks, bind_tc_ok, if_true, if_false]
    swap
    · exact no fun h => grp ((Array.eq_iff _ _).2 (bytes_inj.1 (h.2.2.2.2.1.trans eg.symm)))
    refine spec_bind (set_eq _ _) fun b2 h2 => spec_bind (Pₘ := fun x : _ × Bool => x.1 = K.tested ∧
      (x.2 = true ↔ (keyOf K).set = a.set ∧ (keyOf K).row = a.row)) ?_ fun ⟨_, b3⟩ ⟨e3, h3⟩ => ?_
    · cases b2
      · exact (spec_ok _).2 ⟨rfl, nofun, fun h => h2.2 (h.1.trans es.symm)⟩
      · exact (spec_ok _).2 ⟨rfl, by rw [decide_eq_true_iff, UScalar.eq_equiv, er]; exact (and_iff_right ((h2.1 rfl).trans es)).symm⟩
    cases e3
    cases b3 <;> simp only [Std.uncurry_apply_pair, asks, bind_tc_ok, if_true, if_false]
    · exact no fun h => absurd (h3.2 ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩) nofun
    refine spec_bind (Glaze.Start.pairs_apart_spec _ _ _) fun b4 h4 => ?_
    replace h4 : b4 = true ↔ (keyOf K).apart = true := by simpa [keyOf] using h4
    cases b4 <;> simp only [asks, bind_tc_ok, if_true, if_false]
    · exact no fun h => absurd (h4.2 h.2.2.2.2.2.2.2.1) nofun
    refine spec_bind (Glaze.hedgeParts_hold.1 _ _) fun b6 h6 => ?_
    replace h6 : b6 = true ↔ Glaze.OwnApart (keyOf K).pairs (keyOf K).id := by simpa [keyOf] using h6
    cases b6 <;> simp only [asks, bind_tc_ok, if_true, if_false]
    · exact no fun h => absurd (h6.2 h.2.2.2.2.2.2.2.2.1) nofun
    obtain ⟨sd, esd, hsd⟩ := spec_imp_exists seed'
    simp only [esd, bind_tc_ok, place.Placement.impl.layout]
    refine spec_bind (holds_spec' w c _ _ _ ⟨0, 0, [], σ.signers, [], []⟩ (by simpa [sg] using ht.2.2)) fun b5 h5 => ?_
    replace h5 : b5 = true ↔ ready c := by rw [h5, Option.map_some, hsd, ← crs]; rfl
    cases b5 <;> simp only [asks, bind_tc_ok, if_true, if_false]
    · exact no fun h => absurd (h5.2 h.2.2.2.2.2.2.2.2.2) nofun
    rw [check, if_pos ⟨good, hb.1 rfl, mem, lp ▸ room, by rw [← eg, ← grp]; rfl, (h3.1 rfl).1, (h3.1 rfl).2, h4.1 rfl, h6.1 rfl, h5.1 rfl⟩, ok_bind]
    have l64 : (Array.repeat 64#usize 0#u8).to_slice.length = 64 := by simp
    simp only [Std.lift, secret_new, secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair,
      core.array.Array.index_mut, core.array.Array.index, core.ops.index.IndexMutSlice, core.ops.index.IndexSlice, core.slice.index.Slice.index_mut,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index]
    have short : y.length < 2 ^ 61 := by
      have := congrArg List.length ((hb.1 rfl).trans hv.symm)
      simp only [bytes, List.length_map] at this; exact this.trans_lt ‹_›
    rw [show (⟨K.id, K.share, K.scale, K.tested, K.pairs, K.set, q.group, K.list⟩ : glaze.session.Key) = K by rw [← grp]]
    refine spec_bind (Glaze.hedgeParts_hold.2.1 K _ y seed.to_slice short (by simp)) fun d₀ hd₀ => spec_bind (Glaze.fill_spec d₀ _ hd₀) fun ⟨_, s0⟩ ⟨l0, e0, _⟩ => ?_
    rw [l64] at l0 e0
    rw [show glaze.session.step.ENGINE.val = 0 by unfold glaze.session.step.ENGINE; rfl, to_slice_val,
      List.getD_eq_getElem _ _ (h6.1 rfl).1, ← getElem!_pos (keyOf K).pairs _ (h6.1 rfl).1] at e0
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Glaze.draw_new_spec (named _ (by simp)) _ (by simp; omega)) fun d hd => ?_
    simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, Glaze.two_bytes, deref_val, hv, ← hb.1 rfl] at hd
    rw [Glaze.back_val _ _ l0, e0] at hd
    refine spec_bind (Glaze.fill_spec d _ hd) fun ⟨d1, s1⟩ ⟨l1, e1, g1⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Glaze.fill_spec d1 _ g1) fun ⟨_, s2⟩ ⟨l2, e2, _⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    rw [l64] at l1 e1 l2 e2
    refine spec_bind (coins_new _ _) fun co hco => ?_
    rw [Array.val_to_slice, Glaze.back_val _ _ l1, Glaze.back_val _ _ l2, e1, e2] at hco
    have up := good.2.2.1; have me : j.val < a.set.length := hj ▸ List.idxOf_lt_length_of_mem mem
    have fine : Parties.Fine ⟨false, a.indices, 0⟩ := ⟨by simpa [Ask.indices] using few, by simp, fun _ => rfl⟩
    refine spec_bind (nonces_spec w fine _) fun fs hfs => spec_bind (nonce_spec hco nofun ((task_signers ht few).trans (by norm_num)))
      fun u ⟨hu, lu⟩ => ?_
    simp only [channel.Round.new, bind_tc_ok, request_clone]
    refine spec_bind (by_place_spec w _ _ j (by simpa [len] using few) fun x hx => by
      simpa using room _ (es ▸ List.mem_map_of_mem (by simpa using hx))) fun ps hps => ?_
    simp only [deref_val, es] at hps
    refine spec_bind (engine_keys_spec w _ j few (by simpa [bytes_length] using hps.1)) fun ks ⟨lks, hks⟩ => spec_bind (channel_spec ht few
      (key := fun k => read (stream cshake "glaze/engine-pair" [(keyOf K).pairs[a.set[k]!]!]) 0 32) hsd true fun _ => ⟨me, lks, fun k hk ne => ?_⟩)
      fun n ⟨hn, pn⟩ => ?_
    · rw [hks k hk ne, deref_val, hps.2 k hk, if_neg ne]; rfl
    replace hn : ChannelIs n _ := { hn with party := pn }
    have sat := seated good sg crs (seat mem ▸ hj ▸ me) (fun k => read (stream cshake "glaze/engine-pair" [(keyOf K).pairs[a.set[k]!]!]) 0 32) true
    rw [seat mem, ← hj] at sat
    refine spec_bind (new_spec w (a := a) follows sat (by simp [Ask.channel]) hco (fun _ => nofun) (own := some ((keyOf K).id, (keyOf K).pairs))
      fun _ => ⟨_, rfl, strs K.pairs.val, ?_, ea, hps⟩) fun s ⟨e, hs⟩ => ?_
    · rw [show (a.channel cshake j.val _ true).place = j.val from rfl, getElem!_pos a.set _ me]
      simp only [hj, List.getElem_idxOf]; rfl
    rw [ht.1] at hu
    simp only [show (keyOf K).id = K.id.val from rfl, ← hj] at hu hs ⊢
    rw [hu, ok_bind]
    refine begin_of w (meets c) (e ▸ hn) rfl ⟨hfs, by simp [owned, alloc.slice.Slice.into_vec], .cons (fun _ c => ?_) .nil⟩ hs
    simp only [plain] at c
    simp [plain, Field.sent, c, Field.entryOf, lu, -List.getElem!_eq_getElem?_getD]
  · unfold pool.Pool.coordinator Pooling.coordinator
    simp only [placed', asks, bind_tc_ok, check, if_pos good, ok_bind]
    refine spec_bind task' fun t ht => spec_bind (write_task w ht few) fun y hy => spec_bind seed' fun sd hsd => ?_
    unfold channel.Channel.coordinator
    simp only [secret_new, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (channel_spec ht few (key := fun _ => []) hsd false nofun) fun n ⟨hn, _⟩ => spec_bind coins_none fun co hco => ?_
    have sat := seated good sg crs (by have := good.1; omega) (fun _ => []) false
    rw [seat] at sat
    refine spec_bind (new_spec w (a := a) follows sat (by simp [Ask.channel]) hco nofun (own := none) nofun) fun s ⟨e, hs⟩ =>
      spec_bind (nonces_spec w hn.fine _) fun fs hfs => spec_bind (first_round w (x := []) hfs rfl (by simp) nofun) fun R hR => ?_
    exact spec_bind (opens_of w (meets default) (e ▸ hn) (by simp [Ask.channel]) hR (hs s.channel)) fun c h => (spec_ok _).2 ⟨h, hy.1⟩
end Refine.GlazeEngine
