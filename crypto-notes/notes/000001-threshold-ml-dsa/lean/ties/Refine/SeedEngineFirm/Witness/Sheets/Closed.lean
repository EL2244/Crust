import Refine.SeedEngineFirm.Witness.Sheets.Mirrors
import Refine.SeedEngineFirm.Witness.Sheets.Books
/-! # The rows on the closed first round of the run -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Sheets
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most wire one addNode addShown bare addStep addLine told head vec_val word_val opening)
open Full (mapM_cons' mapM_nil' lone)
open Met.Plans Met.Audits Honest Prove
open Common (Bytes)

theorem b1 (b : Bool) : let P := bent S b
    loads P 1 = [load .Residue 0 3, load .Short 1 2] ∧ asks P 1 = twoAsks ∧ step P 0 = opening .Residue 0 ∧ step P 1 = opening .Short 1 ∧
      line P 0 = row .Residue 0 ∧ line P 1 = row .Short 1 ∧ sentFirm P 1 0 = 5 ∧ P.steps = S.steps := by
  have : sentFirm S 1 0 = 5 := by simp [sentFirm, loadAt, s2, tails, load]
  cases b <;> exact ⟨s2.1, s3.2, s1.2.2.2.2.2.2.2.2.1, s1.2.2.2.2.2.2.2.2.2.1, s1.2.2.2.2.2.2.2.2.2.2.1, s1.2.2.2.2.2.2.2.2.2.2.2.1, this, rfl⟩
/-- One row modulo q and one modulo p. -/
def pair (a : F) (b : P26) : Book := { Book.empty with f := ⟨[a], [], [], [0], []⟩, p := ⟨[b], [], [], [0], []⟩ }
theorem chosen {c : Scene} {b} (P : c.P = bent S b) (j : c.j = 0) (n : c.check = none) : c.taken [0, 1] 1 = [0, 1] := by
  simp [Scene.taken, Scene.Taken, Scene.whole, Scene.tests, n, P, j, b1, List.range_succ, load, Load.places, row, opening, bare]
theorem all_rows {c : Scene} {b x0 x1 v0 v1} (P : c.P = bent S b) (j : c.j = 0) (n : c.check = none) (p0 : c.x.points 0 = .q [x0]) (p1 : c.x.points 1 = .ten [x1])
    (o0 : c.other 1 0 = pure (.q [v0])) (o1 : c.other 1 1 = pure (.ten [v1])) (y) :
    ∃ a b z, c.all [0, 1] 1 y ⟨.empty, noVecs, [], []⟩ = some (.ok (), z) ∧ z.book = pair a b := by
  have f (p) (h : p < 2) : step c.flat p = { step c.P p with dot := none, inner := none } := by
    have l : c.P.steps.val.length = 2 := by rw [P, (b1 b).2.2.2.2.2.2.2, s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [step, Scene.flat, vec_val, l, h]
  simp only [Scene.all, List.range'_one, List.forM_eq_forM, List.forM_cons, List.forM_nil, chosen P j n, n, Scene.ends, Scene.vector, o0, o1]
  simp [P, b1, load, Scene.linear, SeedEngineFirm.termOf, f, opening, bare, masked, pointsAt, evaluate, lone, word_val, p0, p1, laid, Vec.scale, Vec.add, Vec.qs, Vec.ss,
    Scene.shortRows, Load.places]
  exact ⟨_, _, _, by rfl, by rfl⟩
theorem rows_pair (aes) (u : Reading) (keys) (g : Bytes) (P : u.g.plan = S) (c : u.closed = true) (l : logIn u.record = ⟨[nought, g], []⟩)
    (k : u.keys.isNone = u.g.shadow) (x : ∃ a b, u.g.mem.points 0 = .q [a] ∧ u.g.mem.points 1 = .ten [b])
    (m : u.keys = none → ∃ (a : Fq) (b : Fs), u.msg 1 0 = pack 23 [a.val] ++ pack 10 [b.val]) :
    ∃ a b, u.rows aes (blank keys) [0, 1] none = some (.ok (), { blank keys with book := pair a b }, u.g) := by
  obtain ⟨x0, x1, p0, p1⟩ := x
  have last : u.last = 1 := by simp [Reading.last, l, Log.done, P, s1]
  have bt : u.g.bent = bent S u.g.shadow := by rw [Glass.bent, P]
  let e := u.scene aes (blank keys) u.g.mem none
  have there : ∀ w ∈ e.wanted [0, 1] 1, (u.g.mem.points w).There := by
    simp only [Scene.wanted, List.range'_one, List.flatMap_cons, chosen (c := e) bt rfl rfl]
    simp [e, Reading.scene, bt, b1, load, Load.places, row, opening, bare, readBy, lone, dotWires, reads, formWires, starWires, nats, word_val, p0, p1, Vec.There]
  obtain ⟨v0, v1, o0, o1⟩ : ∃ v0 v1, e.other 1 0 = pure (.q [v0]) ∧ e.other 1 1 = pure (.ten [v1]) := by
    cases h : u.keys with
    | some k =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := word_shape aes k (roundLabel (logIn u.record) 1) (preparers u.g.plan) 0
      simp [e, Scene.other, Reading.scene, h, bt, b1, load, blank, ha, hb, IsWholeRing, narrowed, Load.Plain, Vec.scale]
      exact ⟨⟨_, rfl⟩, _, rfl⟩
    | none =>
      obtain ⟨a, b, hm⟩ := m h
      have qa := Batch.Proof.Codes.unpackQ_pack (l := [a.val]) (by simpa using a.val_lt)
      have qb := Batch.Proof.Codes.unpackS_pack (l := [b.val]) (by simpa using b.val_lt)
      simp [e, Scene.other, Reading.scene, h, bt, b1, load, blank, IsWholeRing, Scene.bytesIn, hm, loadAt, takeBundle, decode,
        List.take_of_length_le (l := pack 10 [b.val]) (i := 2) (by simp)] at qa qb ⊢
      rw [qa, qb]
      exact ⟨⟨_, rfl⟩, _, rfl⟩
  obtain ⟨a, b, z, hz, hb⟩ := all_rows (c := e) bt rfl rfl p0 p1 o0 o1 (logIn u.record)
  simp only [Reading.rows, last, form_there aes u.names k there, e] at hz ⊢
  rw [if_pos ⟨c, P ▸ s1.2.2.2.2.2.1, by rw [P]; rfl, by rw [P, s1.2.2.2.1]; exact (by decide : 0 ∈ members 7), Nat.zero_le _⟩, if_neg (by simp),
    if_pos (by simp [Scene.Ready, Scene.tests, Reading.scene])]
  exact ⟨a, b, by rw [show (blank keys).book = .empty from rfl, hz, ← hb]; rfl⟩
theorem room_pair (keys a b) : Page.Room { blank keys with book := pair a b } 0 ∧ SeedEngineFirm.entries Book.empty < SeedEngineFirm.entries (pair a b) := by
  simp [Page.Room, blank, valid, SeedEngineFirm.entries, pair, Book.empty, Book.sizes]
theorem s4 : audited S 1 0 = [0, 1] ∧ Rowed S ∧ Paired S ∧ S.lines.val = [row .Residue 0, row .Short 1] ∧ (∀ n ∈ S.nodes.val, n.op = .Given) ∧
    S.steps.val.filterMap (·.out) = [] ∧ (node S 0).op = .Given ∧ (node S 1).op = .Given := by
  simp [S, S5, audited, Rowed, Paired, tallies, readBy, line, node, shown, row, lone, vec_val, word_val, nats, List.range_succ]
theorem mirrors : (∃ M, IsMirror M (holding S)) ∧ ∃ M, IsMirror M (shading S) := by
  have k := kept_none (P := S) (by simp [s1, Nat.le_one_iff_eq_zero_or_eq_one, keptBy, opening, bare])
  exact ⟨typed false (by simp [S, S5, bent, vec_val]) (by simp [S, S5, bent, Paired, node, shown, vec_val]) k,
    typed true (by simp [S, S5, bent, vec_val]) (by simp [S, S5, bent, Paired, node, shown, vec_val]) k⟩
/-- The party gives both wires, sends round 1, takes the reply and closes. -/
theorem closes (aes) {k : keys.Keys} (f : Fit k) (e : k.terms = four) (m : k.me.val = 0) : ∃ x g, ∃ (a : Fq) (b : Fs), Ran aes k x ∧ x.plan = S ∧ x.me = 0 ∧
    x.now = .Closed ∧ (∀ w < 2, x.mem.points w = ones w) ∧ x.mem.publics = ones ∧ x.views = [nought, g] ∧ g.length = 64 ∧
    x.sent = [[], pack 23 [a.val] ++ pack 10 [b.val]] ∧ bytes k.«name».val = x.setup := by
  obtain ⟨x0, h0, hp, me, on, st, ph, dn, vw, sn, nm, tl, wk, lk, co, cl, wt, sr, pu, cr, gv⟩ := opens aes (P := S) f m s1.2.2.2.2.2.1
    (by rw [e]; rfl) s1.2.2.2.1 rfl (by simp [S, S5]) (fun n h => by rw [s4.2.2.2.2.1 n h]; exact id)
  have r0 := Ran.open _ _ _ _ _ grewS.1 h0
  have give (x : Member) (r : Ran aes k x) (hp : x.plan = S) (st : x.stage = .Ready) (dn : x.done = 0) (w) (hw : w < 2) (z : x.mem.points w = .none) :
      Ran aes k (x.on { x.toParty with mem := { x.mem with points := Function.update x.mem.points w (ones w) } }) := by
    obtain ⟨d, hd⟩ := ones_typed (m := deg S) (a := deg S) (ring := fun w => (node S w).ring) (count := fun w => (node S w).count.val) s4.2.2.1.1 w hw
    refine r.gift _ _ (.give w _ _ d _ ⟨⟨hp ▸ s1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hw, rfl, rfl⟩, ?_, .inl st, dn.le.trans (Nat.zero_le _)⟩ (hp ▸ hd) ?_
      fun h l c => absurd c (ones_narrow _ _ _)) ⟨fun v t => Function.update_of_ne (fun c : v = w => t (c ▸ z)) .., fun _ _ => rfl⟩
    all_goals obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
    all_goals simp [hp, s4, ones, Vec.There]
  have r1 := give _ (give _ r0 hp st dn 0 (by omega) (gv 0 s4.2.2.2.2.2.2.1)) hp st dn 1 (by omega)
    ((Function.update_of_ne one_ne_zero (ones 0) x0.mem.points).trans (gv 1 s4.2.2.2.2.2.2.2))
  obtain ⟨v, r1, pt⟩ : ∃ v, Ran aes k { x0 with mem.points := v } ∧ ∀ w < 2, v w = ones w :=
    ⟨_, r1, by simp [Nat.le_one_iff_eq_zero_or_eq_one]⟩
  obtain ⟨a, b, x2, h2, hp2, on2, st2, ph2, dn2, me2, wk2, lk2, pt2, pu2, ls2, vw2, -, sn2⟩ :=
    sends aes k { x0 with mem.points := v } hp on st ph dn me wk lk co cl cr wt sr pt
  obtain ⟨g, x3, h3, hg, hp3, st3, ph3, me3, pt3, pu3, vw3, -, sn3, su3⟩ := takes aes k x2 hp2 on2 st2 ph2 dn2 me2 wk2 lk2 ls2 (pu2.trans pu)
  have n : x3.now = .Working := by simp [Member.now, st3, ph3]
  refine ⟨x3.close, g, a, b, ((r1.send _ _ _ h2).take _ _ _ h3 (by simp [n])).close, ?_⟩
  rw [Member.close, if_pos n]
  exact ⟨hp3, me3, by simp [Member.now, st3], fun w hw => by rw [← pt w hw]; exact congrFun (pt3.trans pt2) w, pu3, by simp [vw3, vw2, vw], hg, by simp [sn3, sn2, sn],
    on2.2.1.trans su3.symm⟩
theorem closed : ∃ aes k x d, ∃ e ≤ d, BothRead aes k x d (audited x.plan e 0) none := by
  obtain ⟨k, f, e, m⟩ := SeedEngine.Witness.fits four valid 0#usize (by simp [four])
  obtain ⟨x, g, a, b, r, P, me, now, pt, pu, vw, hg, sn, -⟩ := closes default f e (by rw [m]; rfl)
  obtain ⟨y, l, -⟩ := exists_record hg
  let on (keys) (g : Glass) : Reading := ⟨keys, g, x.names, y, true, fun r _ => x.sent.getD r []⟩
  obtain ⟨_, _, hu⟩ := rows_pair default (on (some k) (holding S)) (some k) g rfl rfl l rfl ⟨_, _, rfl, rfl⟩ nofun
  obtain ⟨_, _, hs⟩ := rows_pair default (on none (shading S)) none g rfl rfl l rfl ⟨_, _, rfl, rfl⟩ fun _ => ⟨a, b, by simp [on, sn]⟩
  have e : audited x.plan 1 0 = [0, 1] := P ▸ s4.1
  refine ⟨default, k, x, 1, 1, le_rfl, Batch.Witness.aligned _, f.either, P ▸ grewS, r, ⟨by simp [P, s4], by simp [P, s1], by simp [P, s4, row], fun n h => ?_⟩,
    P ▸ s4.2.1, on (some k) (holding S), on none (shading S), blank (some k), blank none, _, _, _, _,
    ⟨now, rfl, rfl, P ▸ split (P ▸ s4.2.2.1) (by simp [P, s1]) (P ▸ mirrors) pt (by simp [pu]), rfl, rfl, rfl, ?_, fun _ => rfl⟩, rfl, me.symm, me.symm,
    e ▸ hu, e ▸ hs, (room_pair ..).1, (room_pair ..).1, empty_clear, (room_pair none ..).2⟩
  · simp [s4.2.2.2.2.1 n (P ▸ h)]
  · simp [logAt, opensBy, P, s1, vw, on, l]
/-- Four holders read round 1 on mirrors whose points are one. -/
theorem four_read : ∃ aes P setup seed k, ∃ (u : ℕ → Reading) (p p' : ℕ → Page) (g : ℕ → Glass) (ids : Slice (Array U8 64#usize)) (lines : List ℕ),
    let A := everyone P.terms
    Lawful aes ∧ Grew P ∧ Rowed P ∧ (∀ L ∈ P.lines.val, ∀ n, L.ring = .Z n → n.val = 17) ∧ OneSetup P.terms setup seed A k ∧
    Mirroring P A (u · |>.g) ∧ Hands P.terms A p ∧ (∀ i ∈ lines, i < P.lines.val.length) ∧ ∀ l ∈ members A, (u l).keys = some (k l) ∧
      (u l).names = ids.val.map (bytes ·.val) ∧ (p' l).Room 0 ∧ (u l).rows aes (p l) lines none = some (.ok (), p' l, g l) ∧
      SeedEngineFirm.entries (p l).book < SeedEngineFirm.entries (p' l).book ∧ ∀ i ∈ members A, (u l).record = (u i).record ∧ (p l).j = (p i).j := by
  obtain ⟨setup, seed, k, h, -⟩ := Keys.crewsMet.1 four (everyone four) ⟨valid, rfl, rfl, by decide, by decide⟩
  obtain ⟨y, l, -⟩ := exists_record (g := nought) (by simp [nought])
  let u (j) : Reading := ⟨some (k j), holding S, oneName.val.map (bytes ·.val), y, true, fun _ _ => []⟩
  choose a b hu using fun j => rows_pair default (u j) (some (k j)) _ rfl rfl l rfl ⟨_, _, rfl, rfl⟩ nofun
  exact ⟨default, S, setup, seed, k, u, fun j => blank (some (k j)), _, _, oneName, [0, 1], Batch.Witness.aligned _, grewS, s4.2.1, by simp [s4, row], h,
    ⟨fun _ _ => ⟨rfl, rfl, mirrors.1⟩, fun _ _ _ _ => ⟨rfl, fun _ => .rfl⟩, fun w _ => lie _ _ _ _ (ones w)⟩,
    ⟨fun _ _ => ⟨empty_ok.1, empty_ok.2, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, fun i _ _ _ _ => lie _ _ _ _ ((Honest.cells .empty).getD i (.K, .none)).2⟩, by simp [s4],
    fun j _ => ⟨rfl, rfl, (room_pair ..).1, hu j, (room_pair none ..).2, fun _ _ => ⟨rfl, rfl⟩⟩⟩

end Refine.SeedEngineFirm.Met.Sheets
