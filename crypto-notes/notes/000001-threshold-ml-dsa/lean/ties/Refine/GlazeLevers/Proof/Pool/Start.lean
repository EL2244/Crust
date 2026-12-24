import Refine.GlazeLevers.Proof.Pool.Requests
import Refine.GlazeLevers.Proof.Pool.Values
import Refine.GlazeSamples.Proof.Pool
/-! # The start of a pool and the small calls -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open GlazeSamples.Pool (plain_eq plain_iff numbers_eq)
open GlazeJoined (Tested hedge setting)
open MoulinUnaided.Wire (Coins encode partsOf)

section
variable [Ext] (w : Words64) [Requests] [Chain.Laws] [Streams.Laws] [Load.Laws]
include w
theorem names_spec (g : glaze_joined.keys.Group) (K : glaze_joined.keys.Key) {L l q a} (hl : IsLoaded L l) (h : RequestIs q a) :
    pool.names g K L q ⦃ b => b = true ↔ a.key = bytes K.group.val ∧ a.sn = bytes g.«name».val ∧ a.set = nats K.set.val ∧ l.store.name = a.store ∧
      a.form = glaze_lasting_samples.params.Form.SAMPLES ∧ GlazeJoined.formOf K.form = (1, 192) ⦄ := by
  unfold pool.names
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, plumb, array_eq,
    plain_eq, plain_iff, decide_eq_true_eq, ← h.key, ← h.sn, ← h.set, ← h.store, ← h.form, bytes_inj, ← Aeneas.Std.Array.eq_iff]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ q.key = K.group ∧ q.«name» = g.«name» ∧ nats q.set.val = nats K.set.val)
    (ite_spec (fun c => ite_spec (fun d => spec_mono (set_eq _ _) fun b hb => by simp [hb, c, d]) fun d => (spec_ok _).2 (by simp [d]))
      fun c => (spec_ok _).2 (by simp [c])) fun ours ho => ?_
  refine spec_bind (Load.Laws.name hl) fun n hn => ?_
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ l.store.name = bytes q.store.val ∧ q.form = glaze_lasting_samples.params.Form.SAMPLES)
    (ite_spec (fun c => spec_bind (Load.Laws.form hl) fun f hf => ?_) fun c => (spec_ok _).2 ?_) fun st hs => ?_
  · rw [hf, GlazeSamples.Pool.form_eq]; exact (spec_ok _).2 (by simp [← hn, c])
  · simp [← hn, ← Aeneas.Std.Array.eq_iff, c]
  refine ite_spec (fun c => ite_spec (fun d => (spec_ok _).2 ?_) fun d => (spec_ok _).2 ?_) fun c => (spec_ok _).2 ?_
  · have := ho.1 c; have := hs.1 d
    simp_all
  · rw [hs] at d; simp only [Bool.false_eq_true, false_iff]; tauto
  · rw [ho] at c; simp only [Bool.false_eq_true, false_iff]; tauto
theorem drawn_spec (K : glaze_joined.keys.Key) (ν) (hk : K.id.val < K.pairs.length) (task : Slice U8) (ht : task.length < 2 ^ 20) (count fresh) :
    pool.drawn K task count fresh ⦃ z => let f := stream cshake "glaze-samples/pool-coins" [hedge cshake (keyWith K ν) 16 (bytes task.val ++ eight count.val) (bytes fresh.val)]
      ∀ j < 4, bytes (z.val.val[j]!).val = read f (64 * j) 64 ⦄ := by
  have big := w.max
  unfold pool.drawn
  simp only [plumb, to_vec_eq]
  have ht : task.val.length < 2 ^ 20 := ht
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun u hu => ?_
  refine spec_bind (GlazeJoined.hedge_spec K ν hk _ u.deref fresh.to_slice ⟨by simp [Slice.length, hu]; omega, by simp⟩) fun s hs => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, plumb]
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index, plumb]
  generalize et' : s.to_slice = t
  have et : t.val = s.val := by simp [← et']
  refine spec_bind (Glaze.draw_new_spec (l := "glaze-samples/pool-coins") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _
    (by simp [et])) fun d hd => ?_
  have e : parts (Array.make 1#usize [t]).to_slice.val = [hedge cshake (keyWith K ν) 16 (bytes task.val ++ eight count.val) (bytes fresh.val)] := by
    simp [parts, et, hs, hu, pool.START, u64_to_le, Glaze.eight]
  rw [e] at hd
  generalize stream cshake "glaze-samples/pool-coins" _ = f at hd ⊢
  unfold pool.drawn_loop
  refine index_loop _ (fun k (s : _ × zeroize.Zeroizing (Std.Array (Std.Array U8 64#usize) 4#usize)) => Gives s.1 f (64 * k) ∧
    ∀ j < k, bytes (s.2.val.val[j]!).val = read f (64 * j) 64) _ _ _ _ (by simp) ⟨hd, nofun⟩ ?_ ?_
  · rintro k it it' ⟨d, z⟩ hk e ⟨p1, p2⟩
    have hk : k.val < 4 := hk
    dsimp only at p1 p2
    simp only [pool.drawn_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, plumb]
    step as ⟨a, back, ha, hback⟩
    simp only [Array.to_slice_mut, plumb]
    refine spec_bind (Glaze.fill_spec d _ p1) fun ⟨d', y⟩ ⟨l1, e1, g1⟩ => (spec_ok _).2 ⟨_, rfl, by simpa [mul_add] using g1, fun j hj => ?_⟩
    simp only [hback, Array.set_val_eq]
    by_cases c : j = k.val
    · rw [c, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by simpa using hk), Option.getD_some, Glaze.back_val _ _ (by simpa using l1), e1]; simp
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD]
      exact p2 j (by omega)
  · rintro it it' ⟨d, z⟩ e ⟨-, p2⟩
    simp only [pool.drawn_loop.body, e, plumb]
    exact (spec_ok _).2 ⟨_, rfl, p2⟩
theorem party_chan {t a} (fits : a.Fits) (ht : TaskIs t a) {j : Usize} (hj : j.val < a.set.length) {k : alloc.vec.Vec U8} {keys : List Bytes}
    (hk : text k = keys.flatten) (l : keys.length = a.set.length ∧ ∀ x ∈ keys, x.length = 32) :
    moulin_mpc.channel.Channel.party t 0#usize j k none ⦃ c => c.crs_seed = none ∧ ChanIs c (a.channel cshake j.val (keys[·]!) true) ⦄ := by
  unfold moulin_mpc.channel.Channel.party moulin_mpc.parties.Parties.of
  simp only [Rust.vec_clone, bind_tc_ok]
  refine (spec_ok _).2 ⟨rfl, by simp [seeded, MoulinUnaided.Wire.partiesOf, Ask.channel, ht.2.1, ht.2.2.1], fits.fine, rfl, by simp [seeded, Ask.channel, bytes]; rfl,
    by simp [seeded, Ask.channel, bytes]; rfl, rfl, rfl, congrArg some ht.1, fun _ e => Option.some.inj e ▸ rfl,
    by simp [seeded, Ask.channel, bytes]; rfl, nofun, fun _ => ?_⟩
  simp only [Ask.channel, Parties.others, Parties.places, Ask.indices_length, Nat.add_zero, List.mem_range, List.length_range]
  refine ⟨hj, ?_, fun i hi => ?_⟩
  · show k.val.length = _
    rw [← bytes_length, show bytes k.val = _ from hk, List.length_flatten, List.sum_eq_card_nsmul _ 32 (by simpa using l.2)]
    simp [l.1, mul_comm]
  · show _ = ((bytes k.val).drop _).take _
    rw [show bytes k.val = _ from hk, piece_flatten l.2 (l.1 ▸ List.mem_range.1 (List.mem_of_mem_erase hi))]

variable {g : glaze_joined.keys.Group} {A Φ} (hg : Built g A Φ) (K : glaze_joined.keys.Key) (ν) (tested : (keyWith K ν).Serves (setting g A Φ) → Tested g.row K)
  {L l q a} (hl : IsLoaded L l) (h : RequestIs q a) (task : Slice U8)
include hg tested hl h
/-- The tests before the fresh bytes. -/
theorem tested_spec {β γ} {f : _ → Result (core.result.Result γ glaze_lasting.error.Abort)} {k : Member → Except glaze_lasting.error.Abort β} {R : γ → β → Prop}
    (no : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (yes : ∀ m μ t n, IsMember m μ → Member.of (setting g A Φ) (keyWith K ν) = .ok μ → TaskIs t a → n.id = l.load → task.length < 2 ^ 20 → a.set = nats K.set.val →
      f (.Continue (m, t, n)) ⦃ r => Alike R r (k μ) ⦄) :
    (do let r ← pool.tested g K L q task
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        f cf) ⦃ r => Alike R r (do
      let μ ← Member.of (setting g A Φ) (keyWith K ν)
      need (bytes task.val = encode (a.task cshake)) .Task
      need (a.key = (keyWith K ν).group ∧ a.sn = (setting g A Φ).sn ∧ a.set = (keyWith K ν).set ∧ l.store.name = a.store ∧ a.form = glaze_lasting_samples.params.Form.SAMPLES ∧
        (keyWith K ν).form = (1, 192)) .Task
      need (a.row = rowOf (setting g A Φ)) .Task
      need (l.keys = μ.digest) .Task
      l.admits l.load a.set
      k μ) ⦄ := by
  unfold pool.tested
  by_cases plain : g.row.form = glaze_joined.form.Form.PLAIN; swap
  · obtain ⟨b, eb, -⟩ := spec_imp_exists (hg.serves K)
    rw [GlazeSamples.Pool.other_refused (fun e => plain ((plain_iff _).1 e)) _ _ (·.2.2.2.2.2), GlazeSamples.Pool.members.2 g K b eb plain]
    simp [branch_err, residual_err, no, Alike]
  simp only [LawfulMonad.bind_assoc]
  refine ex_bind (GlazeSamples.Pool.members.1 _ _ _ K ν hg plain) (fun r μ e hr => ?_) fun r e hr => by rw [alike_err hr]; simp [branch_err, residual_err, no, Alike]
  obtain ⟨m, rfl, hm⟩ := alike_ok hr
  simp only [branch_ok, plumb, LawfulMonad.bind_assoc]
  refine spec_bind (Requests.task h) fun t ⟨ht, wr⟩ => spec_bind (Load.Laws.loadName hl) fun n hn => spec_bind wr fun y ⟨hy, ly⟩ => ?_
  refine spec_bind (MoulinUnaided.Wire.same_spec _ _) fun b hb => ?_
  refine ex_bind (check_need .Task (hb.trans (by rw [← hy, bytes_inj, deref_val, eq_comm]))) (fun r _ _ hr => ?_)
    fun r e hr => by rw [alike_err hr]; simp [branch_err, residual_err, no, Alike]
  obtain ⟨_, rfl, c1⟩ := alike_ok hr
  simp only [branch_ok, plumb, LawfulMonad.bind_assoc]
  refine spec_bind (names_spec w g K hl h) fun b hb => ?_
  refine ex_bind (check_need .Task hb) (fun r _ _ hr => ?_) fun r e hr => by rw [alike_err hr]; simp [branch_err, residual_err, no, Alike]
  obtain ⟨_, rfl, c2⟩ := alike_ok hr
  simp only [branch_ok, plumb, LawfulMonad.bind_assoc]
  refine spec_bind (Requests.numbers hg) fun nb hnb => ?_
  rw [numbers_eq, bind_tc_ok]
  refine ex_bind (check_need .Task (by rw [decide_eq_true_eq, h.row, hnb])) (fun r _ _ hr => ?_) fun r e hr => by rw [alike_err hr]; simp [branch_err, residual_err, no, Alike]
  obtain ⟨_, rfl, -⟩ := alike_ok hr
  simp only [branch_ok, plumb, LawfulMonad.bind_assoc]
  refine spec_bind (Load.Laws.serves hl hm) fun b hb => ?_
  refine ex_bind (check_need .Task hb) (fun r _ _ hr => ?_) fun r e hr => by rw [alike_err hr]; simp [branch_err, residual_err, no, Alike]
  obtain ⟨_, rfl, -⟩ := alike_ok hr
  simp only [branch_ok, plumb, LawfulMonad.bind_assoc]
  have ad := Load.Laws.admits n q.set.deref hl
  rw [hn, deref_val, h.set] at ad
  refine ex_bind (spec_mono ad fun _ e => outcome_unit e) (fun r _ _ hr => ?_) fun r e hr => by rw [alike_err hr]; simp [branch_err, residual_err, no, Alike]
  obtain ⟨_, rfl, -⟩ := alike_ok hr
  simp only [branch_ok, plumb]
  refine yes m μ t n hm e ht hn ?_ c2.2.2.1
  show task.val.length < _
  rw [← bytes_length, c1, ← hy, bytes_length]; exact ly
theorem start_spec (mem : (keyWith K ν).Serves (setting g A Φ) → K.id ∈ K.set.val) (count fresh) : pool.Run.start g K L q task count fresh ⦃ r => Alike (fun x y => RunIs x.1 y.1 ∧ text x.2 = y.2) r
    (start (setting g A Φ) (keyWith K ν) l a (bytes task.val) count.val (bytes fresh.val)) ⦄ := by
  have big := w.max
  unfold pool.Run.start start
  refine tested_spec w hg K ν tested hl h task (fun e => residual_err e) fun m μ t n hm e ht hn lt set => ?_
  obtain ⟨serves, rfl, sized⟩ := member_ok e
  have inside : K.id.val < K.pairs.length := by simpa [keyWith, strs] using sized.2.2.2.2
  have among : Member.Among ⟨(keyWith K ν).group, (keyWith K ν).id, (setting g A Φ).T, (keyWith K ν).pairs⟩ (nats q.set.deref.val) := by
    rw [deref_val, h.set]
    refine ⟨h.fits.2.2.1, fun j hj => ?_, set ▸ List.mem_map_of_mem (mem serves)⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (set ▸ hj)
    exact serves.2.2.2.2.2.1 ▸ (tested serves).set.2 i hi
  simp only [plumb]
  refine spec_bind (GlazeJoined.blank_spec _) fun b hb => ?_
  refine ex_bind (check_need .Bytes (p := ∃ x ∈ bytes fresh.val, x ≠ 0) (by simpa using hb)) (fun r _ _ hr => ?_)
    fun r e hr => by rw [alike_err hr]; simp [branch_err, residual_err, Alike]
  obtain ⟨_, rfl, -⟩ := alike_ok hr
  simp only [branch_ok, plumb, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (drawn_spec w K ν inside task lt count fresh) fun z hz => ?_
  generalize stream cshake "glaze-samples/pool-coins" _ = f at hz ⊢
  have at' (j : Usize) (hj : j.val < 4) : Array.index_usize z.val j ⦃ x => bytes x.val = read f (64 * j.val) 64 ⦄ :=
    spec_mono (Array.index_usize_spec z.val j (by simpa using hj)) fun x ex => by rw [← hz j.val hj, ex, getElem!_pos]
  refine spec_bind (at' 0#usize (by simp)) fun x0 e0 => spec_bind (at' 1#usize (by simp)) fun x1 e1 => ?_
  refine spec_bind (MoulinUnaided.Wire.coins_new _ x1) fun c hc => spec_bind (Streams.Laws.new _ hm among) fun p hp => ?_
  rw [to_slice_val, e0, e1] at hc
  rw [deref_val, h.set] at hp among
  refine spec_bind (Requests.fields 0#usize h (by simp)) fun v hv => ?_
  have ls : t.signers.val.length ≤ 2 ^ 16 := by
    have := congrArg List.length ht.2.2.1; have := h.fits.size
    simp at *; omega
  refine spec_bind (MoulinUnaided.Wire.nonce_spec hc nofun ls) fun y ⟨hy, ly⟩ => ?_
  rw [ht.1] at hy
  simp only [moulin_mpc.channel.Round.new, plumb]
  refine spec_bind (Streams.Laws.channel_keys q.set.deref hm (by rw [deref_val, h.set]; exact among)) fun ks hks => ?_
  rw [deref_val, h.set] at hks
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (fours_clone _)) fun mu hmu => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (array_clone _)) fun sd hsd => ?_
  have place : p.place.val = a.set.idxOf K.id.val := (congrArg Pairs.place hp.1).symm
  have lp : p.place.val < a.set.length := place ▸ List.idxOf_lt_length_of_mem among.2.2
  have b := h.layout.fields.2.1; have bl := h.fits.blocks
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec (Option program.Program) × alloc.vec.Vec (Option (program.Record × Std.Array U8 64#usize)) =>
    x.1.val = .replicate a.L.blocks none ∧ x.2.val = .replicate a.L.blocks none) ?_ fun ⟨ps, rd⟩ ⟨hps, hrd⟩ => ?_
  · unfold pool.Run.start_loop
    refine index_loop _ (fun k (x : alloc.vec.Vec (Option program.Program) × alloc.vec.Vec (Option (program.Record × Std.Array U8 64#usize))) =>
      x.1.val = .replicate k none ∧ x.2.val = .replicate k none) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro k it it' ⟨u, v⟩ hk e ⟨p1, p2⟩
      simp only [pool.Run.start_loop.body, e, plumb]
      exact spec_bind (alloc.vec.Vec.push_spec u _ (by simp at p1; simp [p1]; omega)) fun u' hu => spec_bind (alloc.vec.Vec.push_spec v _ (by simp at p2; simp [p2]; omega))
        fun v' hv => (spec_ok _).2 ⟨_, rfl, by rw [hu, show u.val = _ from p1, List.replicate_succ'], by rw [hv, show v.val = _ from p2, List.replicate_succ']⟩
    · rintro it it' ⟨u, v⟩ e p
      simp only [pool.Run.start_loop.body, e, plumb]
      exact (spec_ok _).2 ⟨_, rfl, b ▸ p⟩
  have nones {α β} (R : α → β → Prop) (n) : List.Forall₂ (Option.Rel R) (.replicate n none) (.replicate n none) := by
    induction n with
    | zero => exact .nil
    | succ n ih => exact .cons .none ih
  simp only [plumb]
  rw [(Requests.counts h).2.2.2, bind_tc_ok]
  refine spec_bind (party_chan w h.fits ht lp hks ⟨by simp [Member.keysOn], keys_length _ _ _⟩) fun ch ⟨crs, hch⟩ => ?_
  simp only [moulin_mpc.toss.Tosses.new, plumb]
  refine spec_bind (at' 2#usize (by simp)) fun x2 e2 => spec_bind (at' 3#usize (by simp)) fun x3 e3 => spec_bind (Chain.Laws.new h.layout _) fun cn hcn => ?_
  rw [h.ahead] at hcn
  refine spec_bind (spec_fixed (send_fixed _ _) (chan_send big hch rfl (r := ⟨a.fields 0, [bytes y.val]⟩)
    ⟨hv, by rw [MoulinUnaided.Wire.listed_val]; rfl, Ask.fields_zero ▸ .cons (fun _ c => ?_) .nil⟩)) fun ⟨o, c1⟩ ⟨⟨s1, s2, s3⟩, fixed⟩ => ?_
  · show _ = len ((plain .listed [.bytes 64] .signers .all).sent _ _)
    rw [Field.sent, if_pos c]
    simp [plain, Field.entryOf, ly]
  rw [Ask.senders_fields, if_pos (by simpa [Ask.channel, Parties.places] using lp)] at s3
  obtain ⟨msg, rfl, hmsg⟩ := Option.map_eq_some_iff.1 s3
  simp only [pool.due, core.option.Option.ok_or, branch_ok, plumb]
  refine (spec_ok _).2 ?_
  simp only [show 64 * (0#usize).val = 0 from rfl, show 64 * (1#usize).val = 64 from rfl] at hc hy
  simp only [hy, engine, Except.mapError, MoulinUnaided.Wire.ok_bind, Pairs.of, keyWith, ← place] at s1 s2 hmsg hp ⊢
  refine ⟨⟨⟨h, ⟨hn, rfl, rfl⟩, s1, fun _ e => Option.some.inj e ▸ s2, hc, ⟨rfl, rfl, rfl, nofun, nofun⟩, by simp [strs, e2, e3], .some hp, .none, hcn, hps ▸ nones .., ⟨by simp [bytes, zeros]; rfl, rfl⟩,
    ⟨nofun, rfl⟩, ⟨?_, fun x hx => ?_⟩, ⟨?_, rfl⟩, rfl, by simp [bytes, zeros]; rfl, rfl, hrd ▸ nones .., rfl,
    ⟨(congrArg (·.2.crs_seed) fixed).trans crs, nofun⟩, nofun⟩, ?_⟩, hmsg⟩
  · rw [hmu.1, List.map_replicate, b]
    congr 1; funext j
    fin_cases j <;> simp [fourOf, four, Glaze.fp, glaze_proof.field.Fp.ZERO]
  · rw [hmu.1] at hx
    rw [List.eq_of_mem_replicate hx]
    intro v m
    rw [List.eq_of_mem_replicate (by simpa using m : v ∈ List.replicate 4 glaze_proof.field.Fp.ZERO)]
    simp [Canon, glaze_proof.field.Fp.ZERO, Moulin.P]
  · rw [hsd.1, strs, List.map_replicate, b]; simp [bytes, zeros]; exact .inr rfl
  · have busy : ¬ ((Chain.start a.L a.ahead).Empty ∧ ¬ (Chain.start a.L a.ahead).Waits) := fun z => Chain.start_busy bl.1 _ z.1
    have steps (i s : ℕ) (hs : s ≠ 0) : (Chain.start a.L a.ahead).steps[i]? ≠ some s := fun z => hs (List.eq_of_mem_replicate (List.mem_of_getElem? z))
    exact ⟨lp, ⟨rfl, rfl, rfl, fun c => absurd rfl c⟩, fun _ e => Option.some.inj e ▸ ⟨rfl, busy⟩, ⟨by simp, by simp, by simp, by simp⟩,
      fun _ => ⟨nofun, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩, nofun, nofun, by simp, ⟨Chain.start_fits bl.1 _, (by simp [Chain.start] : _ = 0 - a.multiply + 0).trans (congrArg _ (if_neg busy).symm), fun _ => rfl⟩,
      fun _ _ => nofun, fun x m => absurd (Chain.mem_running.1 m).1 (steps _ _ (by omega)), fun i => ⟨fun z => absurd (by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl) z, fun z => absurd z (steps _ _ (by simp [Chain.start]))⟩, nofun, rfl⟩
omit hg tested hl h
theorem kept_spec {r ρ} (h : RunIs r ρ) (j b : Usize) (late : 2 ≤ ρ.round) (hj : j.val < ρ.size) (hb : b.val < ρ.ask.L.blocks) :
    r.kept j b ⦃ y => bytes y.val = ρ.kept j.val b.val ⦄ := by
  have hx : r.listed.list.val.length = ρ.size * ρ.ask.entry := by rw [← (h.2.heard late).2, ← h.1.heard, text, bytes_length]
  have big := w.max
  have q := h.1.request; have en := q.fits.entry; have few : ρ.size ≤ 32 := q.fits.size.2
  have room : ρ.ask.entry * (j.val + 1) ≤ ρ.ask.entry * ρ.size := Nat.mul_le_mul_left _ hj
  have top : ρ.ask.entry * ρ.size ≤ 2 ^ 20 * 32 := Nat.mul_le_mul en.2 few
  have e : ρ.ask.entry = 48 * ρ.ask.L.blocks + 64 := rfl
  rw [Nat.mul_succ] at room; rw [mul_comm] at hx
  unfold pool.Run.kept
  rw [short_eq]
  refine spec_bind (Requests.counts q).2.2.1 fun n hn => spec_bind (Usize.mul_spec (by rw [hn]; omega)) fun i hi => ?_
  rw [hn] at hi
  step as ⟨k, hk⟩
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  refine spec_mono (MoulinUnaided.Wire.vec_range r.listed.list (by omega) (by omega)) fun y hy => ?_
  rwa [show t.val - s.val = 48 by omega, hs, hi, hk, ← text, h.1.heard] at hy
omit w
theorem of_block_spec {r ρ} (h : RunIs r ρ) (b : Usize) (hb : b.val < ρ.ask.L.blocks) :
    r.of_block b ⦃ x => Alike (fun u v => RecordIs u.1 ρ.ask.L v.1 ∧ bytes u.2.val = v.2) x (ρ.ofBlock b.val) ⦄ := by
  have rel := rel_at h.1.ready b.val
  unfold pool.Run.of_block Run.ofBlock
  rw [vec_at _ (by rw [h.1.ready.length_eq, h.2.blocks.2.2.2]; exact hb), bind_tc_ok]
  generalize r.ready.val[b.val]! = x, ρ.ready[b.val]! = y at rel
  cases rel with
  | none => exact (spec_ok _).2 rfl
  | some p => exact (spec_ok _).2 p
theorem node_spec (c : Slice U8) (x) (hc : c.length < 2 ^ 32) : pool.node c x ⦃ y => bytes y.val = nodeOf (bytes c.val) (Strings.front x) ⦄ := by
  unfold pool.node
  simp only [short_eq, plumb]
  step as ⟨s, hs, ls⟩
  refine spec_bind (Glaze.draw_new_spec (l := "glaze-samples/node") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _
    (by have : c.val.length < 2 ^ 32 := hc; simp at ls ⊢; omega)) fun d hd => ?_
  rw [show parts (Array.make 2#usize [c, s]).to_slice.val = [bytes c.val, Strings.front x] by simp [parts, hs, Strings.front, List.slice, bytes_take]] at hd
  simp only [Array.to_slice_mut, plumb]
  refine spec_bind (Glaze.fill_spec d _ hd) fun ⟨_, y⟩ ⟨l1, e1, _⟩ => (spec_ok _).2 ?_
  rw [Glaze.back_val _ _ (by simpa using l1), e1]; simp [nodeOf]
theorem start_other (g) (K : glaze_joined.keys.Key) (b L q task count fresh) (n : g.row.form ≠ glaze_joined.form.Form.PLAIN) (e : K.serves g = .ok b) :
    pool.Run.start g K L q task count fresh = .ok (.Err .Task) := by
  have no : glaze_lasting_samples.member.of g K = ok (.Err .Task) := GlazeSamples.Pool.members.2 g K b e n
  simp only [pool.Run.start, pool.tested, no, branch_err, residual_err, plumb]
end
theorem starts : StartsClaim := fun w _ _ _ _ =>
  ⟨fun K ν task count fresh hg mem t hl h => start_spec w hg K ν t hl h task mem count fresh, start_other,
    fun h => ⟨(spec_ok _).2 h.1.channel.sid, (Chain.Laws.tests h.1.chain).2.2.2.2⟩, fun b h => of_block_spec h b, fun K ν b h hk hb => block_spec w h.1 h.2.place h.2.blocks.1 K ν hk b hb,
    fun j b h => kept_spec w h j b, fun j b h hl => places_spec h.1 hl j b, node_spec⟩
end Refine.GlazeLevers.Pool
