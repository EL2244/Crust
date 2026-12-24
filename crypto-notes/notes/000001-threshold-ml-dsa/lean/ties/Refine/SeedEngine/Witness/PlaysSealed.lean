import Refine.SeedEngine.Witness.Plays
/-! # A party with sealed keys plays a sealed round of a run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Witness.Guarded
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most need wire addNode addShown bare addStep addLine told head vec_val word_val)
set_option linter.unusedSimpArgs false
/-- The guards of the run, with its one place under a seal. -/
def hedged : sealed.Seals := ⟨15#u32, false, vec [word 0], true⟩
def run0 : Program := Build.seal true (Build.guard 15#u32 false c0)
def run1 : Program := (given .K 1#usize 0#usize 0#u32 run0).2
def run2 : Program := («open» (lone (some (word 0))) 15#u32 0#usize run1).2
def run3 : Program := (runCheck 0#usize run2).2
theorem is1 : run1 = { h1.1 with plan.seals := some { hedged with forced := vec [] } } := by
  simp [run1, run0, h1, e0, hedged, Build.guard, Build.seal, given, addNode, Build.need, snoc, slotOf, vec_val, terms, Build.Within, c15]
theorem is2 : run2 = { h2.1 with plan.seals := some hedged } := by
  rw [run2, is1]
  simp [h1, h2, hedged, «open», opened, sends, sent, Build.told_eq, addShown, addStep, Build.enrolled, addLine, Build.need, snoc, head, readyOf, formWires,
    lone, node, vec_val, word_val, most, bare, terms, Shaped, Here, wire, Lies, Build.Panel, c15, Build.Within]
theorem is3 : run3 = { h3.1 with plan.seals := some hedged } := by
  have s : settle run2 = { h2'.1 with plan.seals := some hedged } := by rw [is2]; simp [settle, later, h2, h2', Build.need, vec_val]
  have l : uncovered (settle run2) = [0] := by simp [s, uncovered, everyLine, h2', vec_val, line, List.range_succ]
  have r : rings.filter (linesOf (settle run2).plan [0] · ≠ []) = [(.Bit, .K, 256)] := by
    simp [s, h2', rings, linesOf, linesIn, line, vec_val, List.filter_cons]
  simp only [run3, runCheck, l, r, mapM_cons', mapM_nil', folds]
  simp [s, h3, h2', rings, linesOf, linesIn, line, vec_val, counts, Single, eights, verdictRound, openRound, fewest, stands, most,
    lineWires, formWires, lone, nats, node, shown, word_val, levels, lastMask, apart, addNode, Build.need, snoc, terms, Splits, Judges, unitOf,
    room, StateT.pure, pure, Build.room]
/-- The plan of Plays under these guards. -/
def G : Plan := { Q with seals := some hedged }
theorem isG : (grow run3).1 = some G := by
  have : (tested (place (settle run3))).refused = false := by
    rw [is3]
    simp [tested, place, settle, later, h3, Build.need, vec_val, Admitted, word_val, lastRound, most, Build.Code.one_word]
  simp only [grow, this]
  rw [is3]
  simp [G, Q, h4, tested, place, settle, later, h3, Build.need, vec_val, word_val, lastRound, most, turned, rangeOf, filed, step, List.range_succ, List.range',
    List.filter_cons]
theorem mayG : May run3 .grow := by
  have b0 := Built.run terms 15#u32 false false 0 valid (by norm_num)
  have a0 : Built run0 2 := (b0.call (m := 1) (.first (.guard 15#u32 false)) trivial (by simp [Call.cost, Build.Call.cost]) (by norm_num)).call
    (.first (.seal true)) trivial (by simp [Call.cost, Build.Call.cost]) (by norm_num)
  have b1 : Built run1 10 := a0.call (.first (.given .K 1#usize 0#usize 0#u32)) (.inl (.inr (.inr (.inl rfl)))) (by simp [Call.cost, Build.Call.cost])
    (by norm_num)
  have a : Has run1 0 := by rw [is1]; simp [Has, Build.Has, h1, vec_val]
  have b2 : Built run2 100 := b1.call (.first (.open (lone (some (word 0))) 15#u32 0#usize))
    ⟨rfl, by simp [formWires, lone], by simpa [formWires, lone, word_val] using a⟩
    (by rw [is1]; simp [Call.cost, Build.Call.cost, head, formWires, lone, node, h1, vec_val, word_val, Build.room, starWires, room]) (by norm_num)
  exact ⟨_, b2.call (m := 300000) (.check 0#usize) trivial (by simp [Call.cost]) (by norm_num), trivial, by simp [Call.cost]⟩

theorem sealing : guards G = 15 ∧ sealers G 1 = 15 ∧ listers G 1 = 0 := by
  have a : Sealed G 0 := ⟨_, rfl, .inl (by simp [hedged, nats, vec_val, word_val])⟩
  have b : ¬ SendsLists (step G 0) := by simp [SendsLists, show (step G 0).kind = .Open from q2.1]
  have p : places G 1 = [0] := q1.2.1
  have s : (step G 0).senders.val = 15 := q2.2.2.2.1
  simp [guards, listers, sealers, sendersAt, p, a, b, s, show G.seals = some hedged from rfl, hedged]
theorem sealedKeys : ∃ k : keys.Keys, Either k ∧ k.«seal».isSome ∧ k.terms = terms ∧ k.me.val = 0 := by
  obtain ⟨k, f, e, m⟩ := SeedEngine.Witness.fits terms valid 0#usize (by simp [terms])
  let z : Array U8 64#usize := Array.repeat 64#usize 0#u8
  refine ⟨{ k with «seal» := some ⟨Array.repeat 32#usize 0#u8, vec [z, z, z, z], z, 0#u64⟩ }, ⟨f.either.fit, ?_, fun _ => ?_⟩, rfl, e, by rw [m]; rfl⟩
  · rintro _ ⟨⟩
    simp [vec_val, f.pairs, e, terms]
  · simp [markOf, m, vec_val, z, bytes]
    rfl

theorem send (aes k) (x : Online) (hp : x.plan = G) (on : x.On k) (st : x.stage = .Ready) (d : x.done = 0) (w : x.waiting = [[], [], []])
    (me : x.me = 0) {a} (th : x.mem.points 0 = .k [a]) (co : x.coins = none) (pe : x.pending = []) (sr : x.mem.stars = []) :
    ∃ out y, x.send aes k = .ok (.ok out, y) ∧ out.length = 32 + 3 * 32 := by
  obtain ⟨⟨P, me', su, rid, g, sg, dn, mem, lk, cl, cn, kp, ls, wt, pr, sm⟩, nm, pd⟩ := x
  dsimp only at *
  subst hp st d me co pe w
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = G.terms ∧ printOf k = pr := on
  have q1 : rounds G = 2 ∧ places G 1 = [0] ∧ places G 2 = [] ∧ givens G = [0] ∧ preparers G = 15 ∧ G.checks.val.length = 1 ∧ _ := q1
  have q2 : (step G 0).kind = .Open ∧ (step G 0).ring = .K ∧ (step G 0).count.val = 1 ∧ (step G 0).senders.val = 15 ∧ (step G 0).mask = none ∧
    (step G 0).packed = none ∧ (step G 0).form = some (lone (some (word 0))) ∧ (step G 0).dot = none ∧ (step G 0).parts.val = [] ∧ _ := q2
  have q3 : verdictIn G 1 = none ∧ verdictIn G 2 = some 0 ∧ (node G 0).known.val = 0 ∧ (node G 0).ready.val = 0 := q3
  have q4 : (checkOf G 0).folds.val.length = 1 := q4.1
  have nob (ring) : bundle G 1 ring = 0 := nob 1 ring (.inl rfl)
  have rl (t a n) : (Refine.Mldsa.read t a n).length = n := by simp [Refine.Mldsa.read]
  have kb (a : K) : (kBytes a).length = 32 := by simp [kBytes]
  simp [Online.send, Online.message, Party.seal, sealing, Party.On, on', q1, Online.ready, Party.form, q4, tb, List.range_succ, Party.Complete,
    Party.Prepares, th, Knows, q3, Online.prepare, Online.weigh, Online.round, Party.round, Party.mine, Sends, q2, reads, formWires, starWires,
    dotWires, lone, vec_val, word_val, nats, Batch.need, sr, Party.Owed, l15, Party.padded, nextVec, draws, nob, cq, cs, Online.tail, Online.ends,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, List.foldlM, Option.filter, List.set, keptStar, packedStars,
    ringBundles, Proof.tagsOut_length, underSeal, xorBytes, rl, bundles, ringBundleBytes, planeBytes, pack, kb, Party.written,
    Party.part, encode, wholeK, term, Batch.masked, pointsAt, evaluate, Vec.scale, Vec.first, Vec.There, Vec.move, Vec.add, Vec.sub, Vec.neg, Vec.ks,
    show (besides 15 0).length = 3 by decide]

/-- A party with sealed keys opens a run of the builder in which all parties are guards, and sends round 1 under its seal, with its tags
toward the three others. The other parties and the reply are not played. -/
theorem plays (aes : Cipher) : ∃ k x out y, k.«seal».isSome ∧ Either k ∧ Online.Reached aes x ∧ (∃ c, May c .grow ∧ (grow c).1 = some x.plan) ∧
    guards x.plan = preparers x.plan ∧ (sealers x.plan (x.done + 1)).testBit x.me ∧ x.send aes k = .ok (.ok out, y) ∧ out.length = 32 + 3 * 32 := by
  obtain ⟨R, F⟩ := grown_holds.1 run3 mayG G isG
  obtain ⟨k, f, sk, e, m⟩ := sealedKeys
  have tq : G.terms = terms := by simp [G, Q, h4, terms]
  have pr : preparers G = 15 := q1.2.2.2.2.1
  let z : Array U8 64#usize := Array.repeat 64#usize 0#u8
  let names : Slice (Array U8 64#usize) := (Array.repeat 1#usize z).to_slice
  have n : (names.val.map (bytes ·.val)).length = 1 := by simp [names]
  have s : ∃ x, Online.start aes k (bytes z.val) (names.val.map (bytes ·.val)) G = .ok x ∧ x.stage = .Ready ∧ x.plan = G ∧ x.done = 0 ∧
      x.waiting = [[], [], []] ∧ x.me = 0 ∧ x.coins = none ∧ x.pending = [] ∧ x.mem.stars = [] ∧ x.On k := by
    generalize names.val.map (bytes ·.val) = l at n
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 n
    rw [Online.start, if_pos ⟨by simp, R.plain.2, tq.trans e.symm, by rw [pr, m]; decide, sk, R.plain.1.whole.1, R.plain.1.whole.2.1, nofun⟩]
    simp only [Online.masks, Online.room]
    rw [if_neg]
    · refine ⟨_, rfl, rfl, rfl, rfl, ?_, m, rfl, rfl, ?_, rfl, rfl, e.trans tq.symm, rfl⟩
      · simp [G, Q, h4, vec_val, rounds, node, List.range', List.range_succ, Local, List.filter_cons]
      · simp [drawnOn]
    · rintro ⟨r, -, h1, h2⟩
      have : r = 0 := by simpa [G, Q, h4, vec_val] using h1
      subst this
      simp [show (region G 0).«name».1.val = 0 from q5.2.2.2.1] at h2
  obtain ⟨x, h0, a1, a2, a3, a4, a5, a6, a7, a8, on⟩ := s
  let one : alloc.vec.Vec seed_engine.k.K := vec [seed_engine.k.K.ZERO]
  have r1 : Online.Reached aes (x.give 0 (.k (elsK one.val))) := by
    refine .gift _ _ (.start k z names G x f R F h0) (.give 0 .K 1 (.K one) _ ⟨?_, ?_, .inl a1, by omega⟩ ⟨rfl, by simp [one, vec_val], rfl⟩
      nofun nofun) <;> rw [a2] <;> simp [IsWire, G, Q, h4, node, vec_val]
  obtain ⟨out, y, s1, l⟩ := send aes k (x.give 0 (.k (elsK one.val))) a2 on a1 a3 a4 a5 (a := 0) (by simp [Online.give, Party.give, one, elsK, vec_val]) a6 a7 a8
  refine ⟨k, _, out, y, sk, f, r1, ⟨run3, mayG, isG.trans (congrArg some a2.symm)⟩, ?_, ?_, s1, l⟩
  · show guards x.plan = preparers x.plan
    rw [a2, sealing.1, pr]
  · show (sealers x.plan (x.done + 1)).testBit x.me
    rw [a2, a3, a5, sealing.2.1]; decide

end Refine.SeedEngine.Batch.Full.Witness.Guarded
