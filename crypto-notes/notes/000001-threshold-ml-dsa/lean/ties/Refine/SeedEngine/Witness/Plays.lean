import Refine.SeedEngine.Witness.Started
import Refine.SeedEngine.Later
/-! # A party plays a round of a run and sends the Verdict of a check -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Witness
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most need wire addNode addShown bare addStep addLine told head vec_val word_val)
set_option linter.unusedSimpArgs false
def k1 : Program := (given .K 1#usize 0#usize 0#u32 c0).2
def k2 : Program := («open» (lone (some (word 0))) 15#u32 0#usize k1).2
def k3 : Program := (runCheck 0#usize k2).2
def h1 : {x : Program // k1 = x} := ⟨_, by conv_lhs => simp [k1, e0, given, addNode, need, snoc, slotOf, vec_val]⟩
def h2 : {x : Program // k2 = x} := ⟨_, by
  conv_lhs =>
    rw [k2, h1.2]
    simp [h1, «open», opened, sends, sent, Build.told_eq, addShown, addStep, Build.enrolled, addLine, need, snoc, head, readyOf, formWires, lone, node,
    vec_val, word_val, most, bare, terms, Shaped, Here, wire, Lies, Build.Panel, c15, Build.Within]⟩
def h2' : {x : Program // settle h2.1 = x} := ⟨_, by conv_lhs => simp [settle, later, h2, need, vec_val]⟩
def h3 : {x : Program // k3 = x} := ⟨_, by
  have l : uncovered h2'.1 = [0] := by simp [uncovered, everyLine, h2', vec_val, line, List.range_succ]
  have r : rings.filter (linesOf h2'.1.plan [0] · ≠ []) = [(.Bit, .K, 256)] := by
    simp [h2', rings, linesOf, linesIn, line, vec_val, List.filter_cons]
  conv_lhs =>
    rw [k3, h2.2]
    simp only [runCheck, h2'.2, l, r, mapM_cons', mapM_nil', folds]
    simp [h2', rings, linesOf, linesIn, line, vec_val, counts, Single, eights, verdictRound, openRound, fewest, stands, most,
      lineWires, formWires, lone, nats, node, shown, word_val, levels, lastMask, apart, addNode, need, snoc, terms, Splits, Judges, unitOf,
      room, StateT.pure, pure, Build.room]⟩
def h4 : {x : Option Plan // (grow k3).1 = x} := ⟨_, by
  have : (tested (place (settle k3))).refused = false := by
    rw [h3.2]
    simp [tested, place, settle, later, h3, need, vec_val, Admitted, word_val, lastRound, most, Build.Code.one_word]
  conv_lhs =>
    simp only [grow, this]
    rw [h3.2]
    simp [tested, place, settle, later, h3, need, vec_val, word_val, lastRound, most, turned, rangeOf, filed, step, List.range_succ, List.range', List.filter_cons]⟩
theorem may3 : May k3 .grow := by
  have b0 := Built.run terms 15#u32 false false 0 valid (by norm_num)
  have b1 : Built k1 10 := b0.call (.first (.given .K 1#usize 0#usize 0#u32)) (.inl (.inr (.inr (.inl rfl)))) (by simp [Call.cost, Build.Call.cost])
    (by norm_num)
  have a : Has k1 0 := by rw [h1.2]; simp [Has, Build.Has, h1, vec_val]
  have b2 : Built k2 100 := b1.call (.first (.open (lone (some (word 0))) 15#u32 0#usize))
    ⟨rfl, by simp [formWires, lone], by simpa [formWires, lone, word_val] using a⟩
    (by rw [h1.2]; simp [Call.cost, Build.Call.cost, head, formWires, lone, node, h1, vec_val, word_val, Build.room, starWires, room]) (by norm_num)
  have b4 : Built k3 300000 := b2.call (.check 0#usize) trivial (by simp [Call.cost]) (by norm_num)
  exact ⟨_, b4, trivial, by simp [Call.cost]⟩

def Q : Plan := h4.1.get (by simp [h4])
theorem isQ : (grow k3).1 = some Q := by rw [h4.2]; exact (Option.some_get _).symm
theorem l15 : listed 15 = [0, 1, 2, 3] := by decide
theorem q1 : rounds Q = 2 ∧ places Q 1 = [0] ∧ places Q 2 = [] ∧ givens Q = [0] ∧ preparers Q = 15 ∧ Q.checks.val.length = 1 ∧ Q.terms.slots.val = 1 := by
  simp [Q, h4, rounds, places, givens, preparers, vec_val, nats, word_val, node, List.range_succ, List.filter_cons, terms]
theorem q2 : (step Q 0).kind = .Open ∧ (step Q 0).ring = .K ∧ (step Q 0).count.val = 1 ∧ (step Q 0).senders.val = 15 ∧ (step Q 0).mask = none ∧
    (step Q 0).packed = none ∧ (step Q 0).form = some (lone (some (word 0))) ∧ (step Q 0).dot = none ∧ (step Q 0).parts.val = [] ∧ (step Q 0).public = some (word 0) ∧
    (step Q 0).out = none ∧ (step Q 0).also.val = [] ∧ (step Q 0).voids = none := by
  simp [Q, h4, step, vec_val, lone]
theorem q3 : verdictIn Q 1 = none ∧ verdictIn Q 2 = some 0 ∧ (node Q 0).known.val = 0 ∧ (node Q 0).ready.val = 0 := by
  simp [Q, h4, verdictIn, checkOf, vec_val, word_val, node]
theorem q4 : (checkOf Q 0).folds.val.length = 1 ∧ foldsAt Q 0 0 = ⟨.K, vec [], vec [word 0], word 1, vec [], vec [], false, none, word 1, word 1, vec [], vec [], false⟩ ∧
    (checkOf Q 0).folds.val.map (·.ring) = [.K] ∧ (checkOf Q 0).«name».val = 0 ∧ (checkOf Q 0).regions = (word 0, word 1) := by
  simp [Q, h4, foldsAt, checkOf, vec_val]
theorem q0 : guards Q = 0 ∧ ∀ r, sealers Q r = 0 ∧ listers Q r = 0 := by
  have : Q.seals = none := by simp [Q, h4]
  exact ⟨Proof.guards_none this, fun r => ⟨Proof.sealers_none this r, Proof.listers_none this r⟩⟩
theorem tb : Nat.testBit 15 0 = true ∧ Nat.testBit 15 1 = true ∧ Nat.testBit 15 2 = true ∧ Nat.testBit 15 3 = true := by decide
theorem nob (r ring) (h : r = 1 ∨ r = 2) : bundle Q r ring = 0 := by
  rcases h with rfl | rfl <;> simp [bundle, lanesIn, packedIn, q1, q2] <;> intro _ <;> unfold deg degreeOf degree <;> split_ifs <;> omega
theorem cq (k r g) : CoversDraw k r g 0 := fun b _ => ⟨[], 0, by norm_num, by simp [coverDraw, manyBelowQ]⟩
theorem cs (k r g) : CoversDrawS k r g 0 := fun b _ => ⟨[], 0, by norm_num, by simp [coverDrawS, manyBelowP]⟩
theorem send1 (aes k) (x : Online) (hp : x.plan = Q) (on : x.On k) (st : x.stage = .Ready) (d : x.done = 0) (w : x.waiting = [[], [], []])
    (me : x.me = 0) (th : (x.mem.points 0).There) (co : x.coins = none) (pe : x.pending = []) (sr : x.mem.stars = []) :
    ∃ out y, x.send aes k = .ok (.ok out, y) ∧ y.stage = .Sent ∧ y.plan = Q ∧ y.done = 0 ∧ y.me = 0 ∧ y.setup = x.setup ∧ y.waiting = x.waiting ∧
      y.mem.points = x.mem.points ∧ y.pending = [] ∧ y.names = x.names ∧ y.mem.stars = [] ∧ y.print = x.print := by
  obtain ⟨⟨P, me', su, rid, g, sg, dn, mem, lk, cl, cn, kp, ls, wt, pr, sm⟩, nm, pd⟩ := x
  dsimp only at *
  subst hp st d me co pe w
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = Q.terms ∧ printOf k = pr := on
  simp [Online.send, Online.message, Party.seal, q0, Party.On, on', q1, Online.ready, Party.form, q4, tb, List.range_succ, Party.Complete, Party.Prepares, th,
    Knows, q3, Online.prepare, Online.weigh, Online.round, Party.round, Party.mine, Sends, q2, reads, formWires, starWires, dotWires, lone, vec_val, word_val, nats, Batch.need, sr,
    Party.Owed, l15, Party.padded, nextVec, draws, nob, cq, cs, Online.tail, Online.ends, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map,
    List.foldlM, Option.filter, List.set, keptStar, packedStars, ringBundles]

theorem take1 (k) (y : Online) (hp : y.plan = Q) (on : y.On k) (st : y.stage = .Sent) (d : y.done = 0) (me : y.me = 0) (pe : y.pending = [])
    (b : Common.Bytes) (hb : b.length = 32) :
    ∃ z, y.take k b = .ok (.ok (), z) ∧ z.stage = .Ready ∧ z.plan = Q ∧ z.done = 1 ∧ z.me = 0 ∧ z.setup = y.setup ∧ z.waiting = y.waiting ∧
      z.mem.points = y.mem.points ∧ z.pending = [] ∧ z.names = y.names ∧ z.mem.stars = y.mem.stars ∧ (z.mem.publics 0).There ∧ z.coins.isSome ∧
      z.print = y.print := by
  obtain ⟨⟨P, me', su, rid, g, sg, dn, mem, lk, cl, cn, kp, ls, wt, pr, sm⟩, nm, pd⟩ := y
  dsimp only at *
  subst hp st d me pe
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = Q.terms ∧ printOf k = pr := on
  have e (x : Party) (hx : x.plan = Q) (h0 : x.done = 0) : ∃ l, x.openedAt b 0 = some (.k l, .none) := by
    have : (x.entry b 0).length = 32 := by
      simp [Party.entry, hx, h0, q1, q2, IsLoose, portions, rebuild, hb, size, ringBytes]
    simp [Party.openedAt, Party.opened, hx, h0, q1, q2, IsLoose, decode, this]
  obtain ⟨l, hl⟩ := e ⟨Q, 0, su, rid, g, .Sent, 0, mem, lk, cl, cn, kp, ls, wt, pr, sm⟩ rfl rfl
  simp [Online.take, Online.takenTagged, Party.untagged, sumBytes, q0, List.take_of_length_le hb.le, Online.taken, Party.On, on', q1, q2, q3,
    repliedTo, replied, size, ringBytes, tailBytes, ringsIn, eachBytes, hb, hl, Online.judged, Online.fold, Online.ends, Party.afterReply, Party.shows, put, word_val, Vec.There, List.range_succ,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, List.foldlM]

theorem q5 : line Q 0 = ⟨.K, 1#usize, lone (some (word 0)), none, some (word 0), some 0#usize, ruled 1, none, vec [], 0#usize⟩ ∧
    (node Q 1).op = .Drawn (word 0) 0#usize ∧ (region Q 0).stream = .RunBlind ∧ (region Q 0).«name».1.val = 0 ∧ (node Q 1).ring = .K := by
  simp [Q, h4, line, node, region, vec_val, lone]
set_option maxHeartbeats 3000000 in
theorem send2 (aes k) (x : Online) (hp : x.plan = Q) (on : x.On k) (st : x.stage = .Ready) (d : x.done = 1) (w : x.waiting = [[], [], []])
    (me : x.me = 0) (th : (x.mem.points 0).There) (pu : (x.mem.publics 0).There) (co : x.coins.isSome) (pe : x.pending = []) (sr : x.mem.stars = [])
    (nm : x.names.length = 1) :
    ∃ out y, x.send aes k = .ok (.ok out, y) ∧ y.stage = .Sent ∧ y.done = 1 ∧ y.plan = Q ∧ out.length = 96 ∧ y.kept.length = 32 := by
  obtain ⟨⟨P, me', su, rid, g, sg, dn, mem, lk, cl, cn, kp, ls, wt, pr, sm⟩, nm', pd⟩ := x
  dsimp only at *
  obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 co
  obtain ⟨n0, rfl⟩ := List.length_eq_one_iff.1 nm
  subst hp st d me pe w
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = Q.terms ∧ printOf k = pr := on
  have th' : ¬ mem.points 0 = .none := th
  have pu' : ¬ mem.publics 0 = .none := pu
  have kb (a : K) : (kBytes a).length = 32 := by simp [kBytes]
  simp [Online.send, Online.message, Party.seal, q0, Party.On, on', q1, Online.ready, Party.form, q4, q5, tb, List.range_succ, Party.Complete, Party.Prepares,
    th', pu', Knows, q3, Online.prepare, Online.weigh, Online.round, Party.round, Party.mine, Sends, q2, reads, formWires, starWires, dotWires, lone, vec_val, word_val, nats, Batch.need, sr,
    Party.Owed, l15, Party.padded, nextVec, draws, nob, cq, cs, Online.tail, Online.ends, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map,
    List.foldlM, Option.filter, List.set, keptStar, packedStars, ringBundles, Check.RowsThere, Check.order, Check.Fresh, Check.batch, Check.Side.batch, Check.checkK,
    cap, Online.handIn, Pending.folds, Online.judge, Check.OpenThere, BlindsThere, drawnOn, Among, total, Vec.There, covered, nextVecs, List.mapM_cons,
    bundles, ringBundleBytes, planeBytes, pack, blindSum, encode, Vec.move, Vec.add, Vec.sub, Vec.neg, Vec.ks, wholeK, kb]

/-- A party sends round 1, takes a reply and sends round 2 with the Verdict of a check. In the proof the check lies in K and the reply
is zero. The other parties and the test of the Verdict are not played. -/
theorem plays (aes : Cipher) : ∃ x, Online.Reached aes x ∧ x.stage = .Sent ∧ x.done = 1 ∧ verdictIn x.plan 2 = some 0 ∧ x.kept.length = 32 := by
  obtain ⟨R, F⟩ := grown_holds.1 k3 may3 Q isQ
  obtain ⟨k, f, e, m⟩ := SeedEngine.Witness.fits terms valid 0#usize (by simp [terms])
  have m0 : k.me.val = 0 := by rw [m]; rfl
  have tq : Q.terms = terms := by simp [Q, h4, terms]
  let z : Array U8 64#usize := Array.repeat 64#usize 0#u8
  let names : Slice (Array U8 64#usize) := (Array.repeat 1#usize z).to_slice
  have n : (names.val.map (bytes ·.val)).length = 1 := by simp [names]
  have s : ∃ x, Online.start aes k (bytes z.val) (names.val.map (bytes ·.val)) Q = .ok x ∧ x.stage = .Ready ∧ x.plan = Q ∧ x.done = 0 ∧
      x.waiting = [[], [], []] ∧ x.me = 0 ∧ x.coins = none ∧ x.pending = [] ∧ x.mem.stars = [] ∧ x.setup = bytes k.«name».val ∧ x.names.length = 1 ∧
      x.print = printOf k := by
    generalize names.val.map (bytes ·.val) = l at n
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 n
    rw [Online.start, if_pos ⟨by simp, R.plain.2, tq.trans e.symm, by rw [q1.2.2.2.2.1, m0]; decide, by simp [GuardedAs, Q, h4, f.plain]⟩]
    simp only [Online.masks, Online.room]
    rw [if_neg]
    · refine ⟨_, rfl, rfl, rfl, rfl, ?_, m0, rfl, rfl, ?_, rfl, rfl, rfl⟩
      · simp [Q, h4, vec_val, rounds, node, List.range', List.range_succ, Local, List.filter_cons]
      · simp [drawnOn]
    · rintro ⟨r, -, h1, h2⟩
      have : r = 0 := by simpa [Q, h4, vec_val] using h1
      subst this
      simp [q5] at h2
  obtain ⟨x0, h0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := s
  replace f := f.either
  have r0 : Online.Reached aes x0 := .start k z names Q x0 f R F h0
  let one : alloc.vec.Vec seed_engine.k.K := vec [seed_engine.k.K.ZERO]
  have r1 : Online.Reached aes (x0.give 0 (.k (elsK one.val))) := by
    refine .gift _ _ r0 (.give 0 .K 1 (.K one) _ ⟨?_, ?_, .inl a1, by omega⟩ ⟨rfl, by simp [one, vec_val], rfl⟩ nofun nofun)
    · rw [a2]; simp [IsWire, Q, h4, node, vec_val]
    · rw [a2]; simp [Q, h4, node, vec_val]
  have on (y : Online) (p : y.plan = Q) (a : y.me = 0) (b : y.setup = bytes k.«name».val) (c : y.print = printOf k) : y.On k :=
    ⟨m0.trans a.symm, b.symm, by rw [p, tq, e], c.symm⟩
  obtain ⟨out, y, s1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := send1 aes k (x0.give 0 (.k (elsK one.val))) a2 (on _ a2 a5 a9 a11) a1 a3 a4 a5
    (by simp [Online.give, Party.give, Vec.There]) a6 a7 a8
  have r2 : Online.Reached aes y := .send _ k _ r1 f s1
  let reply : Slice U8 := (Array.repeat 32#usize 0#u8).to_slice
  obtain ⟨w, s2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := take1 k y b2 (on _ b2 b4 (b5.trans a9) (b11.trans a11)) b1 b3 b4 b8
    (bytes reply.val) (by simp [reply, bytes])
  have r3 : Online.Reached aes w := .take _ k reply _ r2 f s2
  obtain ⟨out', v, s3, d1, d2, d3, -, d5⟩ := send2 aes k w c2 (on _ c2 c4 (c5.trans (b5.trans a9)) (c13.trans (b11.trans a11))) c1 c3 (c6.trans (b6.trans a4)) c4
    (by rw [c7, b7]; simp [Online.give, Party.give, Vec.There]) c11 c12 c8 (c10.trans b10) (by rw [c9, b9]; exact a10)
  exact ⟨v, .send _ k _ r3 f s3, d1, d2, by rw [d3]; exact q3.2.1, d5⟩
end Refine.SeedEngine.Batch.Full.Witness
