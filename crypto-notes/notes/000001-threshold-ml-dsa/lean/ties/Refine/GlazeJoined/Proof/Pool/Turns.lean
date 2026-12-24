import Refine.GlazeJoined.Proof.Pool.Rounds
/-! # List, Toss, Link and the final check in src/pool.rs -/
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
variable [X : glaze_joined.Ext] {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : place.Placement}
  {a : Ask} {B : Box I pl.layout En σ} {run : Run ω} {s : pool.Pool E} {ch : Chan} {st : Pooling ε ω} {L : channel.Landed} {l : Landed}
  {fs : List Field} {r : crs.Crs} {R : pool.Own → Member → Prop}
theorem listed_one {ps : Parties} {k : Usize} (hk : k.val ≤ 2 ^ 28) : pool.listed k ⦃ f => One ps f (listed k.val) ⦄ := by
  unfold pool.listed
  simp only [Std.lift, bind_tc_ok]
  exact spec_bind (vector_bytes k) fun v hv => new_one .Listed nofun nofun (by simp [formsOf, hv]) (by simp) (by simpa using (sane_small hk).1)
omit X in
theorem laid_of {e : List glaze_proof.field.Fp} {mu : List Fours} {G : ℕ} (le : e.length = 4 * G ∧ mu.length = G) (hw : Words (e ++ mu.flatMap (·.val))) :
    Laid G e mu fun n => if n % 8 < 4 then fp e[4 * (n / 8) + n % 8]! else fp (mu[n / 8]!).val[n % 8 - 4]! := by
  refine ⟨le.1, le.2, fun k hk => ⟨words_at (fun y hy => hw y (List.mem_append_left _ hy)) (by omega), ?_⟩, fun g hg j hj => ⟨words_at (fun y hy => hw y
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, by rw [getElem!_pos mu g (by omega)]; exact List.getElem_mem _, hy⟩))) (by simpa), ?_⟩⟩
  · beta_reduce; rw [if_pos (by omega)]; congr 2; omega
  · beta_reduce; rw [if_neg (by omega), show (8 * g + 4 + j) / 8 = g by omega, show (8 * g + 4 + j) % 8 - 4 = j by omega]
variable (w : Wide) (ok' : Sane a)
include w ok'
/-- One round with a listed field of n bytes. -/
theorem one_round (h : At a σ pl R s ch st) {k : Usize} (hk : k.val ≤ 2 ^ 28) {d : alloc.vec.Vec (alloc.vec.Vec U8)} {x} (hd : owned d.val = x)
    (hx : if ch.party then ∃ y, x = [y] ∧ y.length = k.val else x = []) {β} {f : channel.Round → Result β} {Q}
    (go : ∀ T, RoundIs T ch (withFirst [listed k.val] x) → f T ⦃ Q ⦄) :
    (do let u ← pool.listed k; let T ← channel.Round.with_first (alloc.slice.Slice.into_vec (Array.make 1#usize [u]).to_slice) d; f T) ⦃ Q ⦄ := by
  refine spec_bind (listed_one (ps := ch.parties) hk) fun u hu => spec_bind (first_round w (by rw [listed_val]; exact hu) hd ?_ fun p => ?_) go
  · split_ifs at hx
    · obtain ⟨_, rfl, -⟩ := hx; rfl
    · simp [hx]
  · rw [if_pos p] at hx
    obtain ⟨y, rfl, ly⟩ := hx
    exact sized_of h.seated.old.1 (by simp [Wire.Lengths, listed, plain, len, Form.len, Form.bytes, ly]; omega) (by simp [listed, plain])
theorem list_gone (h : At a σ pl (Early a) s ch st) (hp : PrepIs B ch 4 s.prep st.prep) (ours : Ours st.prep) {t x} (g : s.gates = .Kinds t)
    (hx : Leaves B a.quartets ch.party t s.prep.program x) :
    Runs (pool.Pool.list I s) (st.proceed cshake calls ch (.done (.ok x))).run fun y z => Gone a B run ch y z := by
  have := ok'.entry; have own := h.own; have := ok'.quartets
  have lk : Links B a s.gates s.prep.program x := ⟨t, g, hx.2.2.2⟩
  unfold pool.Pool.list Pooling.proceed
  unfold OwnIs at own
  simp only [go_ok, go_opt, h.ask]
  split_ifs at own with p
  swap
  · simp only [own.1, own.2, Std.lift, bind_tc_ok]
    refine Runs.some (spec_bind (entry_spec w ok' h.setting) fun en hen => one_round w ok' h (by omega) rfl (by rw [if_neg p]; rfl) fun T hT => (spec_ok _).2 ?_)
    exact ⟨_, rfl, rfl, h.chan, hen ▸ hT, h.seated, h.alone, h.layout, rfl, h.setting, (if_neg p).mpr ⟨rfl, rfl⟩, h.coins, h.task, rfl, hp, ours, lk, rfl⟩
  obtain ⟨o, m, e1, e2, seat, fr, by'⟩ := own
  simp only [e1, e2, g, pool.Steps.keep, secret_deref, secret_new, bind_tc_ok, Option.mapM_some, Std.lift]
  refine Runs.step (spec_mono (hx.2.2.1 p) fun y ⟨y1, y2, y3⟩ => ?_)
  have le : y.e.val.length = 4 * a.quartets ∧ y.mu.val.length = a.quartets :=
    ⟨by rw [← hx.1, ← y1, List.length_map], by rw [← hx.2.1, ← y2, List.length_map]⟩
  have pc : s.channel.place.val = m.place a := h.chan.place.trans seat
  have me : a.set[m.place a]! = m.key.id := by
    rw [getElem!_pos a.set _ (List.idxOf_lt_length_of_mem fr.base.mem)]; exact List.getElem_idxOf _
  have pad := pad_runs w (G := a.quartets) (by omega) y (laid_of le y3) (keys := alloc.vec.Vec.deref o.pairs) (own := s.channel.place)
    (set := alloc.vec.Vec.deref s.setting.set) (pairs := m.key.pairs) (by simpa [h.setting.set] using ok'.nodup) (by simpa [h.setting.len] using ok'.few.2)
    (by simpa [h.setting.len, pc, Member.place] using List.idxOf_lt_length_of_mem fr.base.mem) (by simpa [h.setting.set, pc] using by') s.channel.sid
  simp only [deref_val, h.setting.set, pc, me, h.chan.sid] at pad
  simp only [listing_eq, Member.padded, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
  refine Runs.bind pad fun y' v _ hv => ?_
  have words : Words y'.e.val ∧ Quads y'.mu.val := ⟨fun z hz => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    rw [← getElem!_pos y'.e.val k hk]; exact (hv.2.2.1 k (hv.1 ▸ hk)).1, fun z hz => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    rw [← getElem!_pos y'.mu.val k hk]; exact words_four fun j hj => (hv.2.2.2 k (hv.2.1 ▸ hk) j hj).1⟩
  have ee : y'.e.val.map fp = x.e.mapIdx fun k u => u + v.sum (8 * (k / 4) + k % 4) := List.ext_getElem (by simp [hv.1, hx.1]) fun k k1 k2 => by
    have hk : k < 4 * a.quartets := by simpa [hv.1] using k1
    rw [List.getElem_map, ← getElem!_pos y'.e.val k (by rw [hv.1]; exact hk), (hv.2.2.1 k hk).2, List.getElem_mapIdx, Pi.add_apply, if_pos (by omega)]
    simp only [← y1, List.getElem_map]
    rw [← getElem!_pos y.e.val k (by omega)]; congr 3; omega
  have em : y'.mu.val.map fourOf = x.mu.mapIdx fun g u (j : Fin 4) => u j + v.sum (8 * g + 4 + j) := List.ext_getElem (by simp [hv.2.1, hx.2.1]) fun k k1 k2 => by
    have hk : k < a.quartets := by simpa [hv.2.1] using k1
    funext j
    rw [List.getElem_map, four_at, ← getElem!_pos y'.mu.val k (by rw [hv.2.1]; exact hk), (hv.2.2.2 k hk j j.isLt).2, List.getElem_mapIdx, Pi.add_apply,
      if_neg (by omega), show (8 * k + 4 + j.val) / 8 = k by omega, show (8 * k + 4 + j.val) % 8 - 4 = j by omega]
    rw [List.getElem_of_eq y2.symm, List.getElem_map, four_at, getElem!_pos y.mu.val k (by omega)]
  have go := list_runs w ok' fr s.channel.sid y' ⟨hv.1, hv.2.1⟩ words
  rw [ee, em, h.chan.sid] at go
  refine Runs.bind go ?_
  rintro ⟨_, x'⟩ m' - ⟨u, rfl, u1, u2, u3, u4⟩
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.some (spec_bind (alloc.vec.Vec.push_spec _ u (by simp; scalar_tac)) fun d hd => spec_bind (entry_spec w ok' h.setting) fun en hen =>
    one_round w ok' h (by omega) (x := [m'.entry]) (by simp [hd, owned, ← u1, text]) (by rw [if_pos p]; exact ⟨_, rfl, u2.trans hen.symm⟩) fun T hT => (spec_ok _).2 ?_)
  exact ⟨_, rfl, rfl, h.chan, hen ▸ hT, h.seated, h.alone, h.layout, rfl, h.setting, (if_pos p).mpr ⟨_, _, rfl, rfl, by rw [seat, Member.place, Member.place, u4], u3⟩,
    h.coins, h.task, rfl, hp, ours, g ▸ lk, rfl⟩
theorem program_gone (h : At a σ pl (Early a) s ch st) {T t} (ours : Ours st.prep) (hp : PrepIs B ch 4 s.prep st.prep) (g : s.gates = .Kinds t)
    (walk : Walks gates.Gates.impl.stage (Leaves B a.quartets ch.party) T t s.prep.program) :
    Runs (pool.Pool.program I s) (st.proceed cshake calls ch T).run fun y z => Gone a B run ch y z := by
  unfold pool.Pool.program
  simp only [g, pool.Steps.stage, LawfulMonad.bind_assoc]
  rcases T with (e | x) | ⟨x, next⟩ <;> refine Runs.step (spec_mono walk fun ⟨o, t', p⟩ ho => ?_)
  · obtain rfl : o = _ := ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact Runs.ok rfl
  · obtain ⟨e, h1⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_false, h.setting.tossed]
    exact list_gone w ok' (s := { s with prep := { s.prep with program := p }, gates := .Kinds t', phase := .Program }) { h with } hp ours rfl h1
  · obtain ⟨e, h1, h2, h3⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    exact Runs.some (spec_bind (prep_opening w h.chan h.seated (p := { s.prep with program := p }) h2 h1).2 fun T hT => (spec_ok _).2
      ⟨_, rfl, rfl, h.chan, hT, h.seated, h.alone, h.layout, h.ask, h.setting, h.own, h.coins, h.task, rfl, hp, ours, _, t', rfl, rfl, h1, t', rfl, h3⟩)
theorem toss_gone (h : At a σ pl (fun x => AtToss a x.lister) s ch st) (hp : PrepIs B ch 4 s.prep st.prep) (ours : Ours st.prep) {x}
    (lk : Links B a s.gates s.prep.program x) (ph : st.phase = .list x) (hl : Heard ch [listed a.entry] L l) :
    Runs (pool.Pool.toss I s L) (st.step cshake calls En run ch l).run fun y z => Gone a B run ch y z := by
  have := ok'.secret; have own := h.own; have es := h.setting.secret
  unfold pool.Pool.toss Pooling.step
  unfold OwnIs at own
  simp only [ph, sure_run, h.ask]
  split_ifs at own with p
  swap
  · simp only [own.1, own.2, Std.lift, bind_tc_ok]
    refine Runs.some (one_round w ok' h (by omega) rfl (by rw [if_neg p]; rfl) fun T hT => (spec_ok _).2 ?_)
    exact ⟨_, rfl, rfl, h.chan, es ▸ hT, h.seated, h.alone, h.layout, rfl, h.setting, (if_neg p).mpr ⟨rfl, rfl⟩, h.coins, h.task, rfl, hp, ours, lk, rfl⟩
  obtain ⟨o, m, e1, e2, seat, fr⟩ := own
  simp only [e1, e2, Option.mapM_some, Std.lift, bind_tc_ok]
  refine Runs.some (spec_bind (common_spec w hl.1 (i := 0#usize) (by simp [hl.2.2])) fun y hy => spec_bind (toss_spec w ok' fr y s.channel.digest) fun ⟨o', x'⟩ ho => ?_)
  rw [hy, h.chan.dg, show (0#usize).val = 0 from rfl] at ho
  rcases ho.split with ⟨z, e0, e1⟩ | ⟨u, m', e0, e1, u1, u2, u3, u4⟩ <;> obtain rfl : o' = _ := e0 <;>
    simp only [e1, asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  refine spec_bind (alloc.vec.Vec.push_spec _ u (by simp; scalar_tac)) fun d hd =>
    one_round w ok' h (by omega) (x := [m'.secret]) (by simp [hd, owned, ← u1, text]) (by rw [if_pos p]; exact ⟨_, rfl, u2.trans es.symm⟩) fun T hT => (spec_ok _).2 ?_
  exact ⟨_, rfl, rfl, h.chan, es ▸ hT, h.seated, h.alone, h.layout, rfl, h.setting, (if_pos p).mpr ⟨_, _, rfl, rfl, by rw [seat, Member.place, Member.place, u4], u3⟩,
    h.coins, h.task, rfl, hp, ours, lk, rfl⟩
omit ok' in
theorem values_loop (v : alloc.vec.Vec glaze_proof.field.Fp) {y} (hv : Holds v.val y) (few : v.val.length < 2 ^ 31) (u : alloc.vec.Vec moulin_core.field.Fp) (hu : u.val = []) :
    pool.Pool.link_loop ⟨0#usize, v.len⟩ v u ⦃ z => Holding z.val y ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  unfold pool.Pool.link_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec moulin_core.field.Fp) => Holding z.val (y.take k)) _ _ _ _ (by simp) (by simp [hu, Holding, nats]) ?_ ?_
  · intro i it it' z hi e h
    have hi : i.val < v.val.length := by simpa using hi
    have ly : y.length = v.val.length := by rw [← hv.2, List.length_map]
    have lz := h.size_eq
    simp only [pool.Pool.link_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Wire.vec_at v hi, Std.lift]
    refine spec_bind (Glaze.to_u64_spec _ (words_at hv.1 hi)) fun c hc => spec_bind (fp_from_i64 _) fun f hf =>
      spec_bind (alloc.vec.Vec.push_spec z f (by simp at lz; omega)) fun z' hz' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have lt : c.val < 2 ^ 63 := hc ▸ (ZMod.val_lt _).trans (by norm_num [Moulin.P])
    have cast : (UScalar.hcast .I64 c).val = c.val := by rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    rw [cast, hc, Int.cast_natCast, ZMod.natCast_zmod_val] at hf
    rw [hz', List.take_succ_eq_append_getElem (by omega)]
    refine h.append ?_
    simp only [← hv.2, List.getElem_map]
    simpa [Holding, nats, Word, hi] using hf
  · intro it it' z e h
    simp only [pool.Pool.link_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← hv.2])] at h⟩
omit ok' in
theorem sums_loop (v : alloc.vec.Vec moulin_core.field.Fp) {y : List Fp} (hv : Holding v.val y) (few : v.val.length < 2 ^ 31) (u : alloc.vec.Vec glaze_proof.field.Fp)
    (hu : u.val = []) : pool.Pool.settle_loop ⟨0#usize, v.len⟩ v u ⦃ z => Holds z.val y ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  have ly := hv.size_eq
  unfold pool.Pool.settle_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec glaze_proof.field.Fp) => Holds z.val (y.take k)) _ _ _ _ (by simp) (by simp [hu, Glaze.Holds]) ?_ ?_
  · intro i it it' z hi e h
    have hi : i.val < v.val.length := by simpa using hi
    have lz := congrArg List.length h.2
    simp only [pool.Pool.settle_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Wire.vec_at v hi, fp_value]
    refine spec_bind (Glaze.new_spec _) fun f hf => spec_bind (alloc.vec.Vec.push_spec z f (by simp at lz; omega)) fun z' hz' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have wd : (v.val[i.val]!).val = (y.getD i.val 0).val := hv.word hi
    rw [hz', List.take_succ_eq_append_getElem (by omega)]
    exact ⟨fun x hx => (List.mem_append.1 hx).elim (h.1 x) fun q => List.mem_singleton.1 q ▸ hf.1,
      by rw [List.map_append, h.2, List.map_singleton, hf.2, wd, ZMod.natCast_zmod_val, List.getD_eq_getElem _ _ (by omega)]⟩
  · intro it it' z e h
    simp only [pool.Pool.settle_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ly])] at h⟩
/-- The round of Link. -/
theorem two_round (h : At a σ pl R s ch st) {d : alloc.vec.Vec (alloc.vec.Vec U8)} {x} (hd : owned d.val = x)
    (hx : if ch.party then ∃ (y : List Fp) (z : Bytes), x = [packMod y, z] ∧ y.length = 4 * a.quartets ∧ z.length = a.tied else x = []) {β} {f : channel.Round → Result β} {Q}
    (go : ∀ T, RoundIs T ch (withFirst [.values (4 * a.quartets), listed a.tied] x) → f T ⦃ Q ⦄) :
    (do let i ← s.setting.quartets; let j ← 4#usize * i; let u ← wire.Field.values j; let k ← s.setting.tied; let v ← pool.listed k
        let T ← channel.Round.with_first (alloc.slice.Slice.into_vec (Array.make 2#usize [u, v]).to_slice) d; f T) ⦃ Q ⦄ := by
  have := ok'.quartets; have := ok'.proof; have := usize_big
  have et : a.tied = 22 + a.L.keyProof := rfl
  refine spec_bind (quartets_spec w ok' h.setting) fun i hi => spec_bind (Usize.mul_spec (by simp; omega)) fun j hj => ?_
  have hj : j.val = 4 * a.quartets := by simp [hj, hi]
  refine spec_bind (values_one (ps := ch.parties) (by omega)) fun u hu => spec_bind (tied_spec w ok' h.setting) fun k hk =>
    spec_bind (listed_one (ps := ch.parties) (by omega)) fun v hv => spec_bind (first_round w (by rw [listed_val, ← hj, ← hk]; exact FieldsAre.join hu hv (by simp))
      hd ?_ fun p => ?_) go
  · split_ifs at hx
    · obtain ⟨_, _, rfl, -⟩ := hx; rfl
    · simp [hx]
  · rw [if_pos p] at hx
    obtain ⟨y, z, rfl, ly, lz⟩ := hx
    exact sized_of h.seated.old.1 (by simp [Wire.Lengths, listed, plain, len, Form.len, Form.bytes, Field.values, Form.mod, packMod, ly, lz]; omega)
      (by simp [listed, plain, Field.values])
theorem link_gone (h : At a σ pl (fun x => AtLink a x.lister) s ch st) (hp : PrepIs B ch 4 s.prep st.prep) (ours : Ours st.prep) {x}
    (lk : Links B a s.gates s.prep.program x) (ph : st.phase = .toss x) (hl : Heard ch [listed a.secret] L l) :
    Runs (pool.Pool.link I s L) (st.step cshake calls En run ch l).run fun y z => Gone a B run ch y z := by
  have := ok'.quartets; have own := h.own; have big : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨t, g, lk⟩ := lk
  unfold pool.Pool.link Pooling.step
  unfold OwnIs at own
  simp only [ph, h.ask, g, pool.Steps.links]
  split_ifs at own with p
  swap
  · simp only [own.1, own.2, Std.lift, bind_tc_ok]
    have zero : Words ((Array.repeat 4#usize (Array.repeat 4#usize glaze_proof.field.Fp.ZERO)).val.flatMap (·.val)) ∧
        columnsOf (Array.repeat 4#usize (Array.repeat 4#usize glaze_proof.field.Fp.ZERO)) = .replicate 16 0 :=
      ⟨fun y hy => by simp at hy; exact hy ▸ Glaze.zero_canon, by simp [columnsOf, Glaze.zero_fp]⟩
    refine Runs.some (spec_bind (lk _ zero.1) fun q hq => two_round w ok' h rfl (by rw [if_neg p]; rfl) fun T hT => (spec_ok _).2 ?_)
    exact ⟨_, rfl, rfl, h.chan, hT, h.seated, h.alone, h.layout, rfl, h.setting, (if_neg p).mpr ⟨rfl, rfl⟩, h.coins, h.task, rfl, hp, ours, zero.2 ▸ hq, rfl⟩
  obtain ⟨o, m, e1, e2, seat, fr⟩ := own
  simp only [e1, e2, Option.mapM_some, Std.lift, bind_tc_ok, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
  refine Runs.step (spec_mono (common_spec w hl.1 (i := 0#usize) (by simp [hl.2.2])) fun y hy => ?_)
  have go := link_runs w ok' fr y
  rw [hy, show (0#usize).val = 0 from rfl] at go
  rw [ExceptT.run_bind]
  refine Runs.bind go fun ⟨o', x'⟩ z _ ho => ?_
  rcases ho.split with ⟨z, e0, rfl⟩ | ⟨⟨seed, sv, en⟩, ⟨m', lm, en'⟩, e0, rfl, ⟨lam, el, rfl⟩, u1, u2, u3, u4, u5, u6⟩ <;> obtain rfl : o' = _ := e0 <;>
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact Runs.ok rfl
  dsimp only at el u1 u2 u3 u4 u5 u6
  have lv : (m'.pool.own.flatMap List.ofFn).length = 4 * a.quartets := by rw [← u1.2, List.length_map, u2]
  have again := lambda_runs (w64 w) seed
  rw [el] at again
  unfold Glaze.Runs at again
  refine Runs.some (spec_bind (values_loop w sv u1 (by omega) _ rfl) fun vs hvs => spec_bind (write_values_p (by rw [deref_val]; exact hvs) (by omega)) fun b hb =>
    spec_bind again fun cols ⟨c1, c2⟩ => spec_bind (lk cols c2) fun q hq => two_round w ok' h (x := [packMod (m'.pool.own.flatMap List.ofFn), en'])
      (by rw [listed_val, ← hb, ← u3]; rfl) (by rw [if_pos p]; exact ⟨_, _, rfl, lv, u4⟩) fun T hT => (spec_ok _).2 ?_)
  have cs : columnsOf cols = lam.flatMap List.ofFn := by
    rw [← c1, columnsOf, List.flatMap_map]
    exact List.flatMap_congr fun t ht => (holds_four fun z hz => c2 z (List.mem_flatMap.2 ⟨t, ht, hz⟩)).2
  exact ⟨_, rfl, rfl, h.chan, hT, h.seated, h.alone, h.layout, rfl, h.setting, (if_pos p).mpr ⟨_, _, rfl, rfl, by rw [seat, Member.place, Member.place, u6], u5⟩,
    h.coins, h.task, rfl, hp, ours, cs ▸ hq, rfl⟩
variable (three : pl.layout.tosses.val = 3) (ready : ch.party → B.Ready r)
include three ready
omit ok' in
/-- A round of the final check, from a state with this preprocessing p. -/
theorem final_gone (h : At a σ pl (fun x => AtReady a x.lister) s ch st) {v p} {i : Usize} (hl : Heard ch fs L l) (ours : Ours st.prep)
    (at' : i.val = 0 ∧ PrepIs B ch 4 p st.prep ∧ B.Weighed p.program v ∨ ∃ j, i.val = j + 1 ∧ j < 4 ∧ FinalIs B ch j v p st.prep fs) :
    prep.Prep.final_check I p i r s.channel s.coins L ⦃ y => Gone a B run ch
      (y.1, { s with coins := y.2.2, prep := y.2.1, phase := .Check i }) (st.final calls En ch l i.val v) ⦄ := by
  unfold Pooling.final
  refine spec_mono (prep_final w B h.chan h.seated h.coins hl ready three.ge ours at') fun ⟨o, p', c'⟩ ho => ?_
  rcases ho.split with ⟨z, e, e'⟩ | ⟨R, ⟨p'', c'', R'⟩, e, e', k⟩ <;> obtain rfl : o = _ := e <;> rw [e']
  · rfl
  · exact ⟨_, rfl, rfl, h.chan, k.1, h.seated, h.alone, k.2.2.1.2.1.1, h.ask, h.setting, h.own, k.2.1, h.task, ⟨i, rfl, rfl⟩, k.2.2.1⟩
theorem settle_gone (h : At a σ pl (fun x => AtSettle a x.lister) s ch st) (hp : PrepIs B ch 4 s.prep st.prep) (ours : Ours st.prep) {f}
    (lk : Weighs' B a s.prep.program f) (ph : st.phase = .link f) (hl : Heard ch [.values (4 * a.quartets), listed a.tied] L l) :
    Runs (pool.Pool.settle I s r L) (st.step cshake calls En run ch l).run fun y z => Gone a B run ch y z := by
  have := ok'.quartets; have own := h.own
  unfold pool.Pool.settle Pooling.step
  unfold OwnIs at own
  simp only [ph, h.ask]
  refine Runs.step (spec_mono (values_of w hl (i := 0#usize) rfl (fun _ => .inl h.seated.old.1) (by omega)) fun v ⟨hv, hn⟩ => ?_)
  rw [show (0#usize).val = 0 from rfl] at hv hn
  refine Runs.step (spec_mono (lk _ _ (by simpa using hv) hn) fun q hq => ?_)
  split_ifs at own with p
  swap
  · simp only [own.1, own.2]
    refine Runs.some (spec_bind (final_gone (run := run) w three ready (s := { s with own := none }) (st := ⟨a, none, st.coins, st.prep, .link f⟩)
      { h with ask := rfl, own := (if_neg p).mpr ⟨rfl, rfl⟩ } (p := { s.prep with program := q }) hl ours (.inl ⟨rfl, hp, hq⟩)) fun ⟨_, _, _⟩ hz => (spec_ok _).2 hz)
  obtain ⟨o, m, e1, e2, seat, fr⟩ := own
  simp only [e1, e2, Option.mapM_some, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
  refine Runs.step (spec_mono (sums_loop w v hv (by rw [hv.size_eq]; omega) _ rfl) fun ls hls =>
    Runs.step (spec_mono (common_spec w hl.1 (i := 1#usize) (by simp [hl.2.2])) fun y hy => ?_))
  have go := settle_runs w ok' fr (alloc.vec.Vec.deref ls) (by rw [deref_val]; exact hls.1) y
  rw [hy, show (1#usize).val = 1 from rfl, deref_val, hls.2] at go
  rw [ExceptT.run_bind]
  refine Runs.bind go fun ⟨o', x'⟩ z _ ho => ?_
  rcases ho.split with ⟨z, e0, rfl⟩ | ⟨_, m', e0, rfl, u1, u2⟩ <;> obtain rfl : o' = _ := e0 <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · exact Runs.ok rfl
  exact Runs.some (spec_bind (final_gone (run := run) w three ready (s := { s with own := some { o with lister := x' } }) (st := ⟨a, some m', st.coins, st.prep, .link f⟩)
    { h with ask := rfl, own := (if_pos p).mpr ⟨_, _, rfl, rfl, by rw [seat, Member.place, Member.place, u2], u1⟩ } (p := { s.prep with program := q }) hl ours
    (.inl ⟨rfl, hp, hq⟩)) fun ⟨_, _, _⟩ hz => (spec_ok _).2 hz)

end Refine.GlazeJoined.Pooled.Sn
