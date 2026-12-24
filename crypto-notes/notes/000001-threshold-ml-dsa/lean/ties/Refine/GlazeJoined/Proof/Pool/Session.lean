import Refine.GlazeJoined.Proof.Pool.Meets
import Refine.GlazeJoined.Proof.Pool.Request
/-! # The starts of src/pool.rs, and the claim on a pool -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open _root_.Moulin (Fp P)
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Abort Left le cut
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs
variable [X : glaze_joined.Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : place.Placement} {a : Ask}
  {B : Box I pl.layout En σ} {run : Run ω} (w : Wide)

omit X in
theorem sane {q : pool.Request} (h : (askOf q).Placed) (b : Built q) : Sane (askOf q) ∧ SettingIs (askOf q) q.setting := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, ⟨g1, -, -, g4, -⟩, -⟩ := h
  have nd : (askOf q).set.Nodup := (List.isChain_iff_pairwise.1 h7).imp ne_of_lt
  have few : (askOf q).set.length ≤ 128 := by
    simpa using (List.subperm_of_subset nd (l₂ := List.range 128) fun i hi => List.mem_range.2 (h8 i hi).1).length_le
  refine ⟨⟨⟨h1, few⟩, h7, fun i hi => (h8 i hi).1, h3, ⟨Nat.pos_of_ne_zero fun z => ?_, h4⟩, ⟨h5, h6⟩, b.2.1, ?_, ?_, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, b.1, rfl, b.2.2.2.2.1⟩⟩
  · simp [Ask.model, Ask.quartets, z] at g1
  · simp only [Glaze.Game.Joined.OnEngine.Request.span, Glaze.Game.Joined.OnEngine.Kind.all, List.map_cons, List.sum_cons,
      Glaze.Game.Joined.OnEngine.Request.groups, Glaze.Game.Joined.OnEngine.Kind.units, Glaze.Game.Joined.OnEngine.Kind.width,
      Glaze.Game.Joined.OnEngine.Request.A] at g4
    change _ + _ ≤ 176 at g4
    have : (1 * (4 * (askOf q).quartets) + 16383) / 16384 * 1 ≤ 176 := le_trans (Nat.le_add_right _ _) g4
    omega
  · rcases b.1.known with e | e <;> rw [show (askOf q).L = _ from e] <;> decide
  · rcases b.1.known with e | e <;> rw [show (askOf q).L = _ from e] <;> decide
omit X in
theorem seated (h : a.Placed) (sg : σ.signers = a.indices) (crs : σ.crs = some (a.seed cshake)) (seat : σ.place < a.set.length) (key p) :
    Seated (a.channel cshake σ.place key p) σ := by
  refine ⟨by simp only [Chan.seat, Ask.channel, ← sg, ← crs], by simpa [sg, Ask.indices] using seat, ?_, fun i hi => ?_⟩ <;> rw [sg] at *
  · exact List.isChain_map_of_isChain _ (fun _ _ h => Nat.succ_lt_succ h) h.2.2.2.2.2.2.1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have := (h.2.2.2.2.2.2.2.1 j hj).1; omega
section
variable {t : task.Task} (ht : partsOf t = a.task cshake ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices) (few : a.set.length ≤ 128)
include ht few
omit X in
theorem task_signers : t.signers.val.length ≤ 128 := by
  have := congrArg List.length ht.2.2
  simp [nats, Ask.indices] at this; omega
include w in
theorem write_task : task.Task.write t ⦃ y => bytes y.val = encode (a.task cshake) ∧ y.val.length < 2 ^ 20 ⦄ := by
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
theorem new_spec {q : pool.Request} (s' : SettingIs a q.setting) (follows : Stages pl q.far B a.quartets run) {c ch} (seat : Seated ch σ) (alone : ¬ ch.parties.reshare)
    {coins C} (hc : CoinsIs coins C) (st : ch.party → C.st ≠ none) {o own} (ho : OwnIs a ch (Early a) o own) : pool.Pool.new I c coins (.Kinds pl) q o ⦃ s =>
      s.channel = c ∧ ∀ c', PoolIs a B run { s with channel := c' } ch ⟨a, own, C, .start, .nonces⟩ (nonces .signers) ⦄ := by
  unfold pool.Pool.new
  simp only [pool.Plan.layout, place.Placement.impl.layout, bind_tc_ok, setting_clone, LawfulMonad.bind_assoc]
  exact spec_bind (prep_new w B (ch := ch) follows.1) fun p hp => spec_bind follows.2.2 fun g hg =>
    (spec_ok _).2 ⟨rfl, fun _ => ⟨seat, alone, hp.1.1, rfl, s', ho, hc, rfl, ⟨g, rfl, hg⟩, hp.1, rfl, hp.2, st, rfl⟩⟩
omit w
theorem pools' : Pools := by
  intro w E ε ω I En σ q pl B run a ready built placed' follows sg crs
  have big := usize_big
  have good : a.Placed := (placed w placed').1
  obtain ⟨ok', set'⟩ : Sane a ∧ SettingIs a q.setting := sane good built
  have task' : q.task (.Kinds pl) ⦃ t => partsOf t = a.task cshake ∧ t.kind = .Batch ∧ nats t.signers.val = a.indices ⦄ := task_spec w good pl
  have seed' : q.seed ⦃ s => bytes s.val = a.seed cshake ⦄ := seed_spec w q
  have ef : formOf q.form = a.form := rfl
  clear_value a
  have few := ok'.few.2
  have meets (c) := (pool_follows (run := run) w ok' follows.2.1 follows.1 c False nofun).meets
  simp only [and_assoc, and_self] at meets
  refine ⟨PoolIs a B run, fun c => ⟨fun yes p st y h => ?_, coordinator_of ((meets c).coordinator w answers)⟩, fun c K ν y n u small seat => ?_, fun seat => ?_⟩
  · have m := pool_follows (run := run) w ok' follows.2.1 follows.1 c True fun _ => yes
    simp only [implies_true, and_true] at m
    convert m.round w p st y h using 2
    exact ⟨fun ⟨r, p, hp, l, ch, e, z⟩ => ⟨p, hp, l, ch, e, r, z⟩, fun ⟨p, hp, l, ch, e, r, z⟩ => ⟨r, p, hp, l, ch, e, z⟩⟩
  · have no {P : Prop} {e β} {f : Unit → Except Abort β} {R} (h : ¬ P) : ok (core.result.Result.Err e) ⦃ r =>
        Wire.Ends (α := session.Party (pool.Pool E) × alloc.vec.Vec U8) R r (demand e P >>= f) ⦄ := by
      rw [demand, Wire.check, if_neg h]; exact (spec_ok _).2 rfl
    unfold pool.Pool.party pool.Pool.begin Pooling.party
    simp only [key_deref, placed', asks, bind_tc_ok]
    refine spec_bind (bare_spec _) fun b0 h0 => ?_
    cases b0 <;> simp only [check_is, asks, bind_tc_ok, if_true, if_false, LawfulMonad.bind_assoc]
    · exact no fun h => absurd (h0.2 (.inl h.1)) nofun
    refine spec_bind task' fun t ht => ?_
    unfold task.Task.is
    obtain ⟨v, ev, hv, lv⟩ := spec_imp_exists (write_task w ht few)
    simp only [ev, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (same_spec _ _) fun b hb => ?_
    rw [deref_val, ← bytes_inj, hv, @eq_comm _ (encode _)] at hb
    cases b <;> simp only [check_is, asks, bind_tc_ok, if_true, if_false, LawfulMonad.bind_assoc]
    · exact no fun h => absurd (hb.2 h.2.2.1) nofun
    refine spec_bind (place_of_spec ok' set' ef K ν) fun o ho => ?_
    by_cases sv : Serves a (keyWith K ν) <;> simp only [demand, Wire.check, sv, if_true, if_false] at ho <;> cases o <;> simp only [Wire.Ends] at ho <;>
      simp only [asks, bind_tc_ok, LawfulMonad.bind_assoc]
    swap
    · subst ho; exact no fun h => sv ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
    rename_i j
    obtain ⟨mem, room, s3, s4, s5, s6, s7⟩ := sv
    have kind : (keyWith K ν).form.1 = 1 := (h0.1 rfl).resolve_right fun z => built.2.2.2.2.2 ((congrArg Prod.fst (ef.trans s6.symm)).trans z)
    obtain ⟨sd, esd, hsd⟩ := spec_imp_exists seed'
    simp only [esd, bind_tc_ok, pool.Plan.layout, place.Placement.impl.layout]
    refine spec_bind (holds_spec' w c _ _ _ ⟨0, 0, [], σ.signers, [], []⟩ (by simpa [sg] using ht.2.2)) fun b5 h5 => ?_
    replace h5 : b5 = true ↔ ready c := by rw [h5, Option.map_some, hsd, ← crs]; rfl
    cases b5 <;> simp only [asks, bind_tc_ok, if_true, if_false, Std.lift, LawfulMonad.bind_assoc]
    · exact no fun h => absurd (h5.2 h.2.2.2.2.2.2.2.2.2.2) nofun
    rw [demand, Wire.check, if_pos ⟨kind, good, hb.1 rfl, mem, room, s3, s4, s5, s6, s7, h5.1 rfl⟩, ok_bind]
    refine spec_bind (blank_spec _) fun b6 h6 => ?_
    rw [to_slice_val] at h6
    cases b6 <;> simp only [asks, bind_tc_ok, if_true, if_false, LawfulMonad.bind_assoc, not_true, not_false_eq_true, decide_true, decide_false]
    swap
    · exact no fun h => absurd (h6.2 h) nofun
    rw [Wire.check, if_pos (h6.1 rfl), ok_bind]
    have short : y.val.length < 2 ^ 20 := by
      have := congrArg List.length ((hb.1 rfl).trans hv.symm)
      simp only [bytes, List.length_map] at this; exact this.trans_lt lv
    have lp : (keyWith K ν).pairs.length = K.pairs.val.length := by simp [keyWith, strs]
    refine spec_bind (to_vec_spec _) fun k0 e0 => spec_bind (extend_spec k0 _ (by simp [e0]; omega)) fun k1 e1 =>
      spec_bind (hedge_spec K ν ((room _ mem).trans_eq lp) _ _ _ (by simp [e1, e0]; omega)) fun hg ehg => ?_
    rw [deref_val, e1, e0, bytes_append, to_slice_val, to_slice_val, u64_to_le, show pool.START.val = 0 by unfold pool.START; rfl] at ehg
    simp only [secret_new, secret_deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.uncurry_apply_pair,
      core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, Array.to_slice_mut]
    refine spec_bind (Pₘ := fun s : Slice U8 => s.val = hg.val) ((spec_ok _).2 (to_slice_val _)) fun s5' e5 => ?_
    refine spec_bind (Glaze.draw_new_spec (named _ (by simp)) _ (by simp [e5])) fun d hd => ?_
    simp only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, e5, ehg] at hd
    simp only [LawfulMonad.bind_assoc, bind_tc_ok, Std.uncurry_apply_pair, pure]
    refine spec_bind (Glaze.fill_spec d _ hd) fun ⟨_, s8⟩ ⟨l8, e8, _⟩ => ?_
    have l192 : (Array.repeat 192#usize 0#u8).to_slice.length = 192 := by rw [Slice.length, to_slice_val, Array.repeat_val, List.length_replicate]; rfl
    rw [l192] at l8 e8
    simp only [Std.uncurry_apply_pair]
    have all := Glaze.back_val (Array.repeat 192#usize 0#u8) s8 l8
    generalize (Array.repeat 192#usize 0#u8).from_slice s8 = z at all ⊢
    rw [← all] at e8
    have part (i n : ℕ) (h : i + n ≤ 192) {f} (e : bytes z.val = read f 0 192) : bytes ((z.val.drop i).take n) = read f i n := by
      rw [bytes, List.map_take, List.map_drop, ← bytes, e]
      exact List.ext_getElem (by simp only [List.length_take, List.length_drop, Glaze.Argument.read_length]; omega) fun k _ _ => by simp only [List.getElem_take, List.getElem_drop, read_get, zero_add]
    step as ⟨s10, e10, l10⟩; step as ⟨s11, e11⟩; step as ⟨s13, e13, l13⟩; step as ⟨s14, e14⟩; step as ⟨s15, e15, l15⟩
    refine spec_bind (coins_new _ _) fun co hco => ?_
    rw [e15, Glaze.back_val _ _ (by rw [e11]; simpa using l10), e11, e10, List.slice, List.slice, to_slice_val, part 0 (64 - 0) (by norm_num) e8, part 64 (128 - 64) (by norm_num) e8] at hco
    have me : j.val < a.set.length := ho ▸ List.idxOf_lt_length_of_mem mem
    have fine : Parties.Fine ⟨false, a.indices, 0⟩ := ⟨by simpa [Ask.indices] using few, by simp, fun _ => rfl⟩
    refine spec_bind (nonces_spec w fine _) fun fs hfs => spec_bind (nonce_spec hco nofun ((task_signers ht few).trans (by norm_num))) fun u ⟨hu, lu⟩ => ?_
    simp only [channel.Round.new, bind_tc_ok]
    have ks : nats K.set.val = a.set := s4
    refine spec_bind (by_place_spec K (by rw [← ks] at few; simpa [nats] using few) (ks ▸ lp ▸ room) (ks ▸ ok'.nodup)) fun ps hps => ?_
    rw [ks] at hps
    refine spec_bind (engine_keys_spec _ j few (by simpa using hps.1)) fun ks' ⟨lks, hks⟩ => spec_bind (channel_spec ht few
      (key := fun k => read (stream cshake "glaze-joined/engine-pair" [(keyWith K ν).pairs[a.set[k]!]!]) 0 32) hsd true fun _ => ⟨me, lks, fun k hk ne => ?_⟩)
      fun n ⟨hn, pn⟩ => ?_
    · rw [hks k hk ne, deref_val, hps.2 k hk (ho ▸ ne)]; rfl
    replace hn : ChannelIs n _ := { hn with party := pn }
    have sat := seated good sg crs (seat mem ▸ ho ▸ me) (fun k => read (stream cshake "glaze-joined/engine-pair" [(keyWith K ν).pairs[a.set[k]!]!]) 0 32) true
    rw [seat mem, ← ho] at sat
    refine spec_bind (lister_spec w ok' set' K ν small mem ho _) fun x hx => ?_
    rw [Glaze.back_val _ _ (by rw [e14]; simpa using l13), e14, e13, to_slice_val, ← List.take_of_length_le (l := List.drop _ _) (i := 64) (by simp), part 128 64 (by norm_num) e8] at hx
    refine spec_bind (new_spec w set' follows sat (by simp [Ask.channel]) hco (fun _ => nofun) (o := some ⟨ps, x⟩) ((if_pos rfl).mpr ⟨_, _, rfl, rfl, by exact ho, hx, hps⟩)) fun s ⟨e, hs⟩ => ?_
    rw [ht.1] at hu
    simp only [show (keyWith K ν).id = K.id.val from rfl, ← ho, asks, bind_tc_ok, Std.uncurry_apply_pair] at hu hs ⊢
    simp only [eight]
    erw [hu, ok_bind]
    refine begin_of w (meets c) (e ▸ hn) rfl ⟨hfs, by simp [owned, alloc.slice.Slice.into_vec], .cons (fun _ c => ?_) .nil⟩ hs
    simp only [plain] at c
    simp [plain, Field.sent, c, Field.entryOf, lu, -List.getElem!_eq_getElem?_getD]
  · unfold pool.Pool.coordinator Pooling.coordinator
    simp only [placed', asks, bind_tc_ok, demand, Wire.check, if_pos good, ok_bind]
    refine spec_bind task' fun t ht => spec_bind (write_task w ht few) fun y hy => spec_bind seed' fun sd hsd => ?_
    unfold channel.Channel.coordinator
    simp only [secret_new, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (channel_spec ht few (key := fun _ => []) hsd false nofun) fun n ⟨hn, _⟩ => spec_bind coins_none fun co hco => ?_
    have sat := seated good sg crs (by have := good.1; omega) (fun _ => []) false
    rw [seat] at sat
    refine spec_bind (new_spec w set' follows sat (by simp [Ask.channel]) hco nofun (own := none) ((if_neg nofun).mpr ⟨rfl, rfl⟩)) fun s ⟨e, hs⟩ =>
      spec_bind (nonces_spec w hn.fine _) fun fs hfs => spec_bind (first_round w (x := []) hfs rfl (by simp) nofun) fun R hR => ?_
    exact spec_bind (opens_of w (meets default) (e ▸ hn) (by simp [Ask.channel]) hR (hs s.channel)) fun c h => (spec_ok _).2 ⟨h, hy.1⟩

end Refine.GlazeJoined.Pooled.Sn
