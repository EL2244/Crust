import Refine.SeedEngineFirm.Witness.Audits.Stores
import Refine.SeedEngineFirm.Proof.Honest.Pair.Codes
/-! # A party fills the audit, commits, reveals and closes -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Audits
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Met.Plans
open Common (Bytes)
open seed_engine.program.firm (Test)

def Q : Plan := Q5.1
def test (ring : Ring) (i : ℕ) : Test := ⟨ring, vec [word i], vec [], word 0, vec [], false, vec [], vec [], vec [some (word (i + 2)), none], vec []⟩
def T0 : program.firm.Tallied := ⟨0#usize, vec [test .F 0, test .P26 1], word 1, (word 0, word 2), (word 2, word 4), ruled 36⟩
theorem t0 : T0.«name».val = 0 ∧ T0.regions = (word 0, word 2) := ⟨rfl, rfl⟩
theorem onQ1 : rounds Q = 2 ∧ places Q 1 = [] ∧ places Q 2 = [] ∧ givens Q = [0, 1] ∧ preparers Q = 7 ∧ tallies Q = [T0] ∧ ringsOf Q 0 = [.F, .P26] ∧
    testAt Q 0 0 = test .F 0 ∧ testAt Q 0 1 = test .P26 1 ∧ Q.run = true ∧ Q.folds.val = [] ∧ IsAudit Q ∧ Q.weighed.val = 0 := by
  simp [Q, Q5, rounds, places, givens, preparers, tallies, ringsOf, testAt, test, T0, vec_val, nats, node, List.range_succ, IsAudit]
theorem onQ2 : commitIn Q 1 = some 0 ∧ commitIn Q 2 = none ∧ revealIn Q 1 = none ∧ revealIn Q 2 = some 0 ∧ loads Q 1 = [] ∧ loads Q 2 = [] ∧
    appended Q 1 = 0 := by
  have l (r) (h : places Q r = []) : loads Q r = [] := by rw [loads, bundles_small _ _ (by simp [h])]; simp [bundleOn, h]
  refine ⟨?_, ?_, ?_, ?_, l _ onQ1.2.1, l _ onQ1.2.2.1, ?_⟩ <;> simp [Q, Q5, commitIn, revealIn, tallies, vec_val, word_val, appended]
theorem onQ3 : (∀ G ∈ Q.regions.val, G.«name».1.val = 0) ∧ Among Q .RunBlind 0 0 2 0 ∧ Among Q .RunBlind 0 0 2 1 := by
  simp [Q, Q5, QR, Q4, Full.place, Build.need, Full.turned, vec_val, Among, region]
def row (ring : Ring) (i : ℕ) : Line := ⟨ring, 1#usize, lone (some (word i)), none, some (word i), some 0#usize, ruled 1, none, vec [], 0#usize⟩
theorem onQ4 : line Q 0 = row .Residue 0 ∧ line Q 1 = row .Short 1 ∧ (node Q 2).op = .Drawn (word 0) 0#usize ∧ (node Q 3).op = .Drawn (word 1) 0#usize ∧
    (node Q 2).ring = .F ∧ (node Q 3).ring = .P26 ∧ (∀ w < 2, (node Q w).ready.val = 0 ∧ (node Q w).known.val = 0) := by
  simp [Q, Q5, line, node, row, vec_val, lone, Nat.le_one_iff_eq_zero_or_eq_one]
theorem first_some (m : Mem) : (∃ σ, Spread.first Q (test .F 0) m (coinsOf nought 0 .F) = some (.f σ)) ∧
    ∃ σ, Spread.first Q (test .P26 1) m (coinsOf nought 0 .P26) = some (.p σ) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 draws_f
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 draws_p
  constructor <;>
    simp [ha, hb, Spread.first, Slots.first, Slots.weights, Slots.before, Slots.takesAt, Slots.ringAt, Slots.order, Check.takes, test, vec_val, word_val, nats, onQ4, row,
      Field.on, fieldF, fieldP, Check.upto, Check.checkF, Check.checkP]
theorem t1 (r : Ring) (i : ℕ) : (test r i).ring = r ∧ (test r i).weighed.val = 0 ∧ (test r i).lasts.val = [] ∧ (test r i).levels.val = [] ∧
    (test r i).blocks.val = [] ∧ (test r i).gap.val = [] ∧ (test r i).rows.val = [some (word (i + 2)), none] := by
  simp [test, vec_val, word_val]
theorem t2 (r : Ring) : Slots.order (test r 0) = [0] ∧ Slots.order (test r 1) = [1] := by simp [test, vec_val, word_val, Slots.order, nats]
theorem blinds (aes k nm m) : let y := drawnOn aes Q k nm (Among Q .RunBlind 0 0 2) m
    Slots.BlindsThere Q (test .F 0) y ∧ Slots.BlindsThere Q (test .P26 1) y := by
  simp [Slots.BlindsThere, t1, drawnOn, word_val, onQ3, onQ4, Batch.total, Vec.There]
theorem given : (node Q 0).op = .Given ∧ (node Q 1).op = .Given ∧ (shown Q 0).given ∧ (shown Q 1).given := by simp [Q, Q5, node, shown, vec_val]
theorem kept (aes k nm D m) : let y := drawnOn aes Q k nm D m
    y.publics = m.publics ∧ y.stars = m.stars ∧ y.points 0 = m.points 0 ∧ y.points 1 = m.points 1 := by simp [drawnOn, given]
theorem entry (a b) {salt : Bytes} (h : salt.length = 32) : let e := wholeBytes .F (.f [a]) ++ (wholeBytes .P26 (.p26 [b]) ++ salt)
    e.length = 97 ∧ (entryOf [.F, .P26] e).isSome := by
  have c : Honest.Pair.Each [.F, .P26] [.f [a], .p26 [b]] := by simp [Honest.Pair.Each, Honest.Pair.Free, ShortRing, Vec.Has, Vec.fs, Vec.ts]
  have := Honest.Pair.entry_opens c h
  have := (Honest.Pair.each_opens c []).1
  simp_all [eachBytes, ringBytes]
  omega
theorem set_nil {l : List (List ℕ)} (h : ∀ r : ℕ, l[r]! = []) (n : ℕ) : l.set n [] = l ∧ l[n]?.getD default = [] := by
  refine ⟨List.ext_getElem (by simp) fun i _ c => ?_, by simpa using h n⟩
  have := h i
  rw [getElem!_pos l i c] at this
  rw [List.getElem_set, this, ite_self]
theorem send1 (aes k) (x : Member) (hp : x.plan = Q) (on : x.On k) (st : x.stage = .Ready) (ph : x.phase = .Working) (d : x.done = 0) (me : x.me = 0)
    (vw : x.views = [nought]) (nm : x.names = [nought]) (wk : x.works = []) (lk : x.link = none) (co : x.coins = none)
    (cl : x.claims = []) (wt : ∀ r : ℕ, x.waiting[r]! = []) (sr : x.mem.stars = []) (pt : ∀ w < 2, (x.mem.points w).There)
    (pu : ∀ u < 2, x.mem.publics u = ones u) : ∃ out y, x.send aes k = .ok (.ok out, y) ∧ y.plan = Q ∧ y.On k ∧ y.stage = .Sent ∧ y.phase = .Working ∧
      y.done = 0 ∧ y.me = 0 ∧ y.works = [] ∧ y.link = none ∧ y.coins = none ∧ y.claims = [] ∧ (∀ r : ℕ, y.waiting[r]! = []) ∧ y.mem.stars = [] ∧
      y.mem.publics = x.mem.publics ∧ y.sent = x.sent ++ [out] ∧ (∀ w < 2, y.mem.points w = x.mem.points w) ∧ y.views = x.views ∧ y.names = x.names ∧
      ∃ p, y.tally = some p ∧ p.root = none ∧ p.revealed = false ∧ p.entry.length = 97 ∧ (entryOf [.F, .P26] p.entry).isSome := by
  obtain ⟨⟨⟨P, me', su, rid, g, sg, dn, ⟨pts, vals, pubs, hand, strs⟩, lk', cl', cn, kp, ls, wt', pr, sm⟩, nm', pd⟩, cr, ph', vw', sn, ps, ky, tl, wk', mr, ak⟩ := x
  dsimp only at *
  subst hp st ph d me vw nm wk lk co cl sr
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = Q.terms ∧ printOf k = pr := on
  obtain ⟨⟨σ, hσ⟩, τ, hτ⟩ := first_some ⟨pts, vals, pubs, hand, []⟩
  have p0 := pt 0 (by omega)
  have p1 := pt 1 (by omega)
  have u0 := pu 0 (by omega)
  have u1 := pu 1 (by omega)
  have ra : Slots.RowsThere Q (test .F 0) ⟨pts, vals, pubs, hand, []⟩ ∧ Slots.RowsThere Q (test .P26 1) ⟨pts, vals, pubs, hand, []⟩ := by
    simp [Slots.RowsThere, t1, t2, onQ4, row, lone, reads, formWires, starWires, word_val, p0, p1, u0, u1, ones, nats, Check.Fresh, show ∀ l, (Vec.q l).There from nofun,
      show ∀ l, (Vec.ten l).There from nofun]
  simp [Member.send, Member.now, Party.On, on', Member.round, onQ1, Member.prepare, Party.prepare, Party.form, set_nil wt, Party.Prepares, Party.linkStep,
    Party.Complete, Party.weighRows, Batch.need, Knows, onQ4, p0, p1, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, List.foldlM, List.range_succ, Member.weigh, hσ, hτ, draws,
    t1, ra, cap, Member.handIn, Member.vectors, onQ2, Member.parted, Member.tail, Member.sums, blinds, kept, t0, word_val, Nat.le_one_iff_eq_zero_or_eq_one,
    List.filter_cons, Member.commit, Member.ends, Spread.total]
  simpa using entry _ _ (by simp [Member.secret, short])
theorem take1 (aes k) (x : Member) (hp : x.plan = Q) (on : x.On k) (st : x.stage = .Sent) (ph : x.phase = .Working) (d : x.done = 0) (me : x.me = 0)
    (wk : x.works = []) (lk : x.link = none) {p} (tl : x.tally = some p) (rt : p.root = none) (b : Bytes) (hb : b.length = 64) :
    ∃ y, x.take aes k b = .ok (.ok (), y) ∧ y.plan = Q ∧ y.On k ∧ y.stage = .Ready ∧ y.phase = .Working ∧ y.done = 1 ∧ y.me = 0 ∧ y.works = [] ∧
      y.link = none ∧ y.coins = x.coins ∧ y.claims = x.claims ∧ y.waiting = x.waiting ∧ y.mem = x.mem ∧ y.sent = x.sent ∧
      y.tally = some { p with root := some b } ∧ y.names = x.names ∧ ∃ g, g.length = 64 ∧ y.views = x.views ++ [g] := by
  obtain ⟨⟨⟨P, me', su, rid, g, sg, dn, mem, lk', cl', cn, kp, ls, wt', pr, sm⟩, nm', pd⟩, cr, ph', vw', sn, ps, ky, tl', wk', mr, ak⟩ := x
  dsimp only at *
  subst hp st ph d me wk lk tl
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = Q.terms ∧ printOf k = pr := on
  simp [Member.take, Member.now, Party.On, on', Member.taken, repliedFirm, repliedTo, onQ1, onQ2, tails, hb, Member.afterPlaces, Party.weigh, Member.takeTail,
    Member.takeRoot, rt, digest, Member.fold, Member.ends, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map]
theorem send2 (aes k) (x : Member) (hp : x.plan = Q) (on : x.On k) (st : x.stage = .Ready) (ph : x.phase = .Working) (d : x.done = 1) (me : x.me = 0)
    (wk : x.works = []) (lk : x.link = none) (cl : x.claims = []) (wt : ∀ r : ℕ, x.waiting[r]! = []) (sr : x.mem.stars = [])
    {p} (tl : x.tally = some p) (rt : p.root.isSome) (rv : p.revealed = false) :
    ∃ y, x.send aes k = .ok (.ok p.entry, y) ∧ y.plan = Q ∧ y.now = .Closed ∧ y.mem.publics = x.mem.publics ∧ y.sent = x.sent ++ [p.entry] ∧
      y.mem.points = x.mem.points ∧ y.me = 0 ∧ y.names = x.names ∧ y.views = x.views := by
  obtain ⟨⟨⟨P, me', su, rid, g, sg, dn, mem, lk', cl', cn, kp, ls, wt', pr, sm⟩, nm', pd⟩, cr, ph', vw', sn, ps, ky, tl', wk', mr, ak⟩ := x
  dsimp only at *
  subst hp st ph d me wk lk cl tl
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = Q.terms ∧ printOf k = pr := on
  simp [Member.send, Member.now, Party.On, on', Member.round, onQ1, Member.prepare, Party.prepare, Party.form, set_nil wt, Party.Prepares, Party.linkStep,
    Party.Complete, Batch.need, onQ4, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, List.foldlM, List.range_succ, Member.weigh, t1, Member.vectors, onQ2, Member.parted,
    Member.tail, Member.reveal, rt, rv, sr, Member.close, Member.ends]
/-- The memory of the run after round 1, from which the audit is filled. -/
def source : Mem := ⟨ones, noVecs, ones, noVecs, []⟩
theorem stands : ∃ s, Stands R9.1 s source := exists_store (by simp [R9, vec_val])
  (ones_typed (by simp [R9, node, vec_val])) (fun p h => (ones_typed (ring := fun p => (shown R9.1 p).ring) (count := fun p => (shown R9.1 p).count.val)
    (by simp [R9, shown, vec_val]) p h).imp fun _ => .inl) ⟨rfl, rfl, rfl⟩ ones_narrow
theorem taken : q2.2.wires.val = [(word 0, word 0), (word 1, word 1)] ∧ q2.2.publics.val = [(word 0, word 0), (word 1, word 1)] := by
  rw [Q2.2]; simp [Q2, vec_val]
theorem alike : Alike R9.1 Q q2.2 := ⟨rfl, by simp [taken, word_val, R9, Q, Q5, IsWire, heldBits, node, vec_val], by
  simp +contextual [taken, word_val, R9, Q, Q5, IsPublic, IsPicks, shown, vec_val, deg]⟩
theorem plays (aes) {k : keys.Keys} (f : Fit k) (e : k.terms = four) (m : k.me.val = 0) : ∃ x c b g, Honest.Ran aes k x ∧ Member.Reached aes x ∧ x.plan = Q ∧
    x.me = 0 ∧ x.now = .Closed ∧ (∀ w < 2, x.mem.points w = ones w) ∧ (∀ u < 2, x.mem.publics u = ones u) ∧ x.names = [nought] ∧ x.views = [nought, g] ∧
    g.length = 64 ∧ x.sent = [[], c, b] ∧ b.length = 97 ∧ (entryOf [.F, .P26] b).isSome := by
  obtain ⟨x0, h0, hp, me, on, st, ph, dn, vw, sn, nm, tl, wk, lk, co, cl, wt, sr, pu, -, gv⟩ := opens aes (P := Q) f m onQ1.2.2.2.2.2.2.2.2.2.1
    (by rw [e]; rfl) onQ1.2.2.2.2.1 rfl onQ3.1 (by simp [Q, Q5, vec_val, Local])
  replace f := f.either
  obtain ⟨s, hs⟩ := stands
  have all : AllThere q2.2 source := by simp [AllThere, taken, source, word_val, ones, Vec.There]
  let x1 : Member := { x0 with mem := pourInto q2.2 source x0.mem }
  have h1 : x0.pour q2.2 x0.me source = (.ok (), x1) := by
    rw [Member.pour, if_pos ⟨⟨.inl st, dn.le⟩, hp ▸ onQ1.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩, if_pos all]; rfl
  have p1 : x1.mem.points = Function.update (Function.update x0.mem.points 0 (ones 0)) 1 (ones 1) ∧
      x1.mem.publics = Function.update (Function.update noVecs 0 (ones 0)) 1 (ones 1) := by
    simp [x1, pourInto, pouredOn, taken, all, word_val, pu, show source.points = ones from rfl, show source.publics = ones from rfl]
  have r1 : Honest.Ran aes k x1 ∧ Member.Reached aes x1 := by
    refine ⟨.pour x0 q2.2 R9.1 s source x1 (.open _ _ _ _ _ grewQ.1 h0) hs (hp ▸ alike) h1 ⟨fun w t => ?_, fun u t => absurd (by rw [pu]; rfl) t⟩
      (by simp [hp, taken, word_val, given]) (by simp [hp, taken, word_val, given]), ?_⟩
    · have a : w ≠ 0 := fun c => t (c ▸ gv 0 given.1)
      have b : w ≠ 1 := fun c => t (c ▸ gv 1 given.2.1)
      simp [p1, a, b]
    · have := Member.Reached.pour x0 q2.2 x0.me R9.1 s source (.open k _ _ _ _ _ f grewQ.1 h0) hs (hp ▸ alike)
      rwa [h1] at this
  have u1 : (∀ w < 2, x1.mem.points w = ones w) ∧ ∀ u < 2, x1.mem.publics u = ones u := by simp [p1, Nat.le_one_iff_eq_zero_or_eq_one]
  obtain ⟨c, x2, h2, hp2, on2, st2, ph2, dn2, me2, wk2, lk2, -, cl2, wt2, sr2, pu2, sn2, pt2, vw2, nm2, p, tl2, rt, rv, en⟩ :=
    send1 aes k x1 hp on st ph dn me vw nm wk lk co cl wt sr (by simp [u1, Nat.le_one_iff_eq_zero_or_eq_one, ones, Vec.There]) u1.2
  obtain ⟨x3, h3, hp3, on3, st3, ph3, dn3, me3, wk3, lk3, -, cl3, wt3, m3, sn3, tl3, nm3, g, hg, vw3⟩ := take1 aes k x2 hp2 on2 st2 ph2 dn2 me2 wk2 lk2 tl2 rt
    (bytes zeros.to_slice.val) (by simp)
  obtain ⟨x4, h4, hp4, nw, pu4, sn4, pt4, me4, nm4, vw4⟩ := send2 aes k x3 hp3 on3 st3 ph3 dn3 me3 wk3 lk3 (cl3.trans cl2) (wt3 ▸ wt2) (m3 ▸ sr2) tl3 rfl rv
  exact ⟨x4, c, _, g, .send _ _ _ (.take _ _ _ (.send _ _ _ r1.1 h2) h3 (by simp [Member.now, st3, ph3])) h4,
    .send _ k _ (.take _ k _ _ (.send _ k _ r1.2 f h2) f h3) f h4, hp4, me4, nw, fun w h => by rw [pt4, m3, pt2 w h, u1.1 w h], by rw [pu4, m3, pu2]; exact u1.2,
    by rw [nm4, nm3, nm2]; exact nm, by simp [vw4, vw3, vw2, x1, vw], hg, by simp [sn4, sn3, sn2, x1, sn], en⟩

end Refine.SeedEngineFirm.Met.Audits
