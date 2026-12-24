import Refine.SeedEngineFirm.Witness.Audits.Play
import Refine.SeedEngine.Proof.Relay.Codes
import Refine.SeedEngine.Proof.Plan.WideCodes
/-! # The run after its first round, which a party plays and closes -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Sheets
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Met.Plans Met.Audits
open Common (Bytes)

def S4 : {x : Program // Full.settle R4.1 = x} := ⟨_, by conv_lhs => simp [R4, Full.settle, Full.later, Build.need, vec_val]⟩
def S5 : {x : Plan // { S4.1.plan with regions := (Full.place S4.1).plan.regions, rounds := Full.filed S4.1.plan (Builder.lastRound S4.1.plan) } = x} :=
  ⟨_, by conv_lhs => simp [S4, Full.place, Build.need, Full.filed, Builder.lastRound, Full.lastRound, lastReveal, tallies, most, vec_val, word_val, step,
    List.range_succ]⟩
def S : Plan := S5.1
theorem growsS : (Builder.grow r4).1 = some S := by
  refine (grow_of ((congrArg _ R4.2).trans S4.2) (by simp [S4]) (by simp [S4]) (by simp [S4, vec_val]) ?_).trans (congrArg _ S5.2)
  simp [S4, Admitted, IsBare, WholeRing, Full.Whole, Builder.lastRound, Full.lastRound, lastReveal, tallies, most, vec_val, word_val, step, nats,
    Nat.le_one_iff_eq_zero_or_eq_one]
theorem grewS : Grew S := by
  have m : Builder.May r4 (.old .grow) := ⟨_, built4, trivial, by rw [R4.2]; simp [R4, Builder.Call.cost, wordCount, vec_val]⟩
  exact ⟨(Builder.grown_holds.1 _ m _ growsS).1, _, m, growsS⟩
def opening (ring : Ring) (i : ℕ) : Step := { bare (word 1) .Open ring 1#usize 7#u32 with form := some (lone (some (word i))), «public» := some (word i) }
def load (ring : Ring) (i bytes : ℕ) : Load := ⟨.plain i, ring, 7, 1, (0, 1), some i, bytes⟩
theorem s1 : rounds S = 1 ∧ places S 1 = [0, 1] ∧ givens S = [0, 1] ∧ preparers S = 7 ∧ tallies S = [] ∧ S.run = true ∧ S.folds.val = [] ∧
    S.weighed.val = 0 ∧ step S 0 = opening .Residue 0 ∧ step S 1 = opening .Short 1 ∧ line S 0 = row .Residue 0 ∧ line S 1 = row .Short 1 ∧
    appended S 1 = 0 ∧ S.terms = four ∧ ¬ IsBare S 0 ∧ ¬ IsBare S 1 ∧ S.nodes.val.length = 2 ∧ S.publics.val.length = 2 ∧ S.steps.val.length = 2 ∧
    (∀ w < 2, (node S w).ready.val = 0 ∧ (node S w).known.val = 0) := by
  simp [S, S5, rounds, places, givens, preparers, tallies, vec_val, word_val, nats, node, List.range_succ, step, line, opening, row, bare, lone, appended, four,
    IsBare, Nat.le_one_iff_eq_zero_or_eq_one]
theorem s2 : loads S 1 = [load .Residue 0 3, load .Short 1 2] ∧ (∀ r, commitIn S r = none) ∧ ∀ r, revealIn S r = none := by
  refine ⟨?_, by simp [commitIn, s1], by simp [revealIn, commitIn, s1]⟩
  rw [loads, bundles_small _ _ (by simp [s1, opening, bare])]
  simp [bundleOn, single, s1, opening, bare, load, wordCount, Batch.size, ringBytes, List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
def twoAsks : List firm.words.Ask := [askFor .Residue 1 (0, 1), askFor .Short 1 (0, 1)]
theorem s3 : worded S 1 = twoAsks ∧ asks S 1 = twoAsks := by simp [asks, worded, committed, s2, load, twoAsks]
theorem word_shape (aes k label U j) : (∃ a, wordOf aes k label U twoAsks 0 j = .q [a]) ∧ ∃ b, wordOf aes k label U twoAsks 1 j = .ten [b] := by
  simp [wordOf, twoAsks, askFor, askRing, classOf, classNo, unitRing, combine, word_val]
theorem sends (aes k) (x : Member) (hp : x.plan = S) (on : x.On k) (st : x.stage = .Ready) (ph : x.phase = .Working) (d : x.done = 0) (me : x.me = 0)
    (wk : x.works = []) (lk : x.link = none) (co : x.coins = none) (cl : x.claims = []) (cr : x.crew = none) (wt : ∀ r : ℕ, x.waiting[r]! = [])
    (sr : x.mem.stars = []) (pt : ∀ w < 2, x.mem.points w = ones w) : ∃ (a : Fq) (b : Fs), ∃ y, x.send aes k = .ok (.ok (pack 23 [a.val] ++ pack 10 [b.val]), y) ∧
      y.plan = S ∧ y.On k ∧ y.stage = .Sent ∧ y.phase = .Working ∧ y.done = 0 ∧ y.me = 0 ∧ y.works = [] ∧ y.link = none ∧ y.mem.points = x.mem.points ∧
      y.mem.publics = x.mem.publics ∧ y.lists = [] ∧ y.views = x.views ∧ y.names = x.names ∧ y.sent = x.sent ++ [pack 23 [a.val] ++ pack 10 [b.val]] := by
  obtain ⟨⟨⟨P, me', su, rid, g, sg, dn, ⟨pts, vals, pubs, hand, strs⟩, lk', cl', cn, kp, ls, wt', pr, sm⟩, nm', pd⟩, cr', ph', vw', sn, ps, ky, tl, wk', mr, ak⟩ := x
  dsimp only at *
  subst hp st ph d me wk lk co cl cr sr
  have p0 : pts 0 = .q [1] := pt 0 (by omega)
  have p1 : pts 1 = .ten [1] := pt 1 (by omega)
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = S.terms ∧ printOf k = pr := on
  obtain ⟨⟨a, ha⟩, b, hb⟩ := word_shape aes k (wordLabel vw'[0]! 1 vw'[0]!) 7 0
  simp [Member.send, Member.now, Party.On, on', Member.round, s1, s2, Member.prepare, Party.prepare, Party.form, set_nil wt, Party.Prepares, Party.linkStep,
    Party.Complete, Party.weighRows, Batch.need, Knows, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, List.foldlM, List.range_succ, Member.vectors, Member.parted, Member.tail, Member.ends, p0, p1, Vec.There,
    Member.Owed, opening, bare, lone, reads, formWires, starWires, dotWires, word_val, nats, IsLock, IsList, Sends, keptStar, Member.vector, load, Member.words, s3,
    show twoAsks.length = 2 from rfl, Member.padded, Party.part, term, masked, pointsAt, evaluate, Vec.scale, Vec.first, narrowed, wholeOf] at ha hb ⊢
  simp [ha, hb, Vec.add, encode, Vec.qs, Vec.ss]
  exact ⟨_, _, rfl⟩
def reply : Bytes := pack 23 [1] ++ pack 10 [1]
theorem takes (aes k) (x : Member) (hp : x.plan = S) (on : x.On k) (st : x.stage = .Sent) (ph : x.phase = .Working) (d : x.done = 0) (me : x.me = 0)
    (wk : x.works = []) (lk : x.link = none) (ls : x.lists = []) (pu : x.mem.publics = noVecs) : ∃ g y, x.take aes k reply = .ok (.ok (), y) ∧ g.length = 64 ∧
      y.plan = S ∧ y.stage = .Ready ∧ y.phase = .Working ∧ y.me = 0 ∧ y.mem.points = x.mem.points ∧ y.mem.publics = ones ∧ y.views = x.views ++ [g] ∧
      y.names = x.names ∧ y.sent = x.sent ∧ y.setup = x.setup := by
  have o : x.openedAt reply 0 = some (.q [1], .none) ∧ x.openedAt reply 1 = some (.ten [1], .none) := by
    have a := Batch.Proof.Codes.unpackQ_pack (l := [1]) (by simp [q])
    have b := Batch.Proof.Codes.unpackS_pack (l := [1]) (by simp)
    simp [Party.openedAt, Party.opened, Party.entry, hp, d, s1, opening, bare, IsLoose, portions, rebuild, replied, Batch.size, ringBytes, reply, decode] at a b ⊢
    simp [a, b, residuesOf, List.take_of_length_le (l := pack 10 [1]) (i := 2) (by simp)]
  obtain ⟨⟨⟨P, me', su, rid, g, sg, dn, ⟨pts, vals, pubs, hand, strs⟩, lk', cl', cn, kp, ls, wt', pr, sm⟩, nm', pd⟩, cr', ph', vw', sn, ps, ky, tl, wk', mr, ak⟩ := x
  dsimp only at *
  subst hp st ph d me wk lk ls pu
  have on' : k.me.val = 0 ∧ bytes k.«name».val = su ∧ k.terms = S.terms ∧ printOf k = pr := on
  have l : reply.length = 5 := by simp [reply, pack]
  simp [Member.take, Member.now, Party.On, on', Member.taken, repliedFirm, repliedTo, s1, s2, tails, l, Member.afterPlaces, Party.weigh, Member.takeTail,
    Member.fold, Member.ends, Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map, o, replied, opening, bare, Batch.size, ringBytes, Nat.le_one_iff_eq_zero_or_eq_one, List.range_succ, shows, put, word_val, digest]
  exact funext fun
    | 0 | 1 | _ + 2 => by simp [ones, noVecs]

end Refine.SeedEngineFirm.Met.Sheets
