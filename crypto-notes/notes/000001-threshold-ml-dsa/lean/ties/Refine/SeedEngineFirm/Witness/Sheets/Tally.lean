import Refine.SeedEngineFirm.Witness.Sheets.Closed
/-! # The rows on the tally of the audit -/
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

theorem c1 (b : Bool) : let P := bent Q b
    loads P 1 = [] ∧ loads P 2 = [] ∧ tallies P = [T0] ∧ line P 0 = row .Residue 0 ∧ line P 1 = row .Short 1 ∧ sentFirm P 2 0 = 97 ∧ P.terms = four ∧
      ∀ w < 4, operands (node P w).op = [] ∧ ¬ ∃ U, (node P w).op = .OfSet U := by
  have : sentFirm Q 2 0 = 97 := by simp [sentFirm, loadAt, onQ1, onQ2, tails, eachBytes, ringBytes]
  cases b <;> exact ⟨onQ2.2.2.2.2.1, onQ2.2.2.2.2.2.1, onQ1.2.2.2.2.2.1, onQ4.1, onQ4.2.1, this, rfl, by
    simp [Q, Q5, bent, bentOp, node, vec_val, operands, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one]⟩
theorem c2 : (∀ w, keptAs Q w = none) ∧ Q.nodes.val.length = 4 ∧ IsDrawn Q 2 ∧ IsDrawn Q 3 ∧ HasName Q 1 2 ∧ HasName Q 1 3 ∧ under Q 0 = [0, 1] := by
  refine ⟨kept_none (by simp [Q, Q5]), by simp [Q, Q5, vec_val], ⟨_, _, onQ4.2.2.1⟩, ⟨_, _, onQ4.2.2.2.1⟩, ?_, ?_, by simp [under, onQ1, T0, t2, vec_val]⟩
  · simpa [HasName, onQ4, word_val] using onQ3.2.1.2.2.2
  · simpa [HasName, onQ4, word_val] using onQ3.2.2.2.2.2
/-- A mirror that holds the two copies forms the two blinds. -/
theorem forms (aes) {g : Glass} {keys : Option keys.Keys} (P : g.plan = Q) (k : keys.isNone = g.shadow) (h : ∀ w, (g.mem.points w).There ↔ w < 2) :
    ∃ y, g.form aes keys [nought] [0, 1, 2, 3] = (true, y) ∧ (∀ w < 4, (y.mem.points w).There) ∧ y.mem.publics = g.mem.publics ∧ y.mem.stars = g.mem.stars := by
  have n (w) : Needs g [0, 1, 2, 3] w ↔ w = 2 ∨ w = 3 := by
    refine ⟨fun c => ?_, fun c => .wanted (by rcases c with rfl | rfl <;> simp) (by rw [h]; omega)⟩
    induction c with
    | wanted a b => rw [h] at b; simp at a; omega
    | read _ a _ ih => rcases ih with rfl | rfl <;> simp [Glass.reads, Glass.bent, P, c2, c1] at a
  obtain ⟨P', s, m⟩ := g
  subst P
  cases keys <;> cases s <;> simp at k <;>
    simp [Glass.form, n, c2, List.range_succ, Glass.formOne, Glass.setPoint, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, (h 0).2, (h 1).2,
      zeroAt, onQ4, drawnBy, allDrawn, drawnOn, Batch.total, Vec.zero, show ∀ l, (Vec.f l).There from nofun, show ∀ l, (Vec.p26 l).There from nofun]
/-- One product and one row in F, and the same in the ring over p. -/
def blinded (a : F × F × F) (b : P26 × P26 × P26) : Book := { Book.empty with f := ⟨[a.1], [a.2.1], [a.2.2], [1], []⟩, p := ⟨[b.1], [b.2.1], [b.2.2], [1], []⟩ }
theorem one_row {R T : Type} [CommRing R] (C : Field R T) {c : Scene} (ring small : Ring) (i) (hi : line c.P i = row small i ∧ i < 2 ^ 32) (rest o)
    (e : c.P.terms = four) (v : Slots.view c.views 0 = nought) (hw : (Slots.weights C c.P (test ring i) (coinsOf nought 0 ring) 0).isSome) :
    ∃ a : R × R × R, c.toldIn C (test ring i) 0 rest o ⟨[], [], [], [], []⟩ = some (true, ⟨[a.1], [a.2.1], [a.2.2], [1], []⟩) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hw
  have s : (test ring i).small.val = [word i] ∧ (test ring i).whole.val = [] := by simp [test, vec_val]
  have x (s' now) : (Slots.claim C c.P (test ring i) c.x w.1 true s' now).xw = [] := by
    simp [Slots.claim, Slots.smalls, Slots.wholes, s, t1, Slots.lastsIn, Slots.weighed, Slots.order, nats, word_val hi.2, hi.1, row, lone, Slots.starLefts,
      Check.dotLefts]
  simp [Scene.toldIn, t1, Slots.after, Slots.coins, v, Slots.first, hw, Prove.tally, Prove.levels, e, four, List.range_succ, x, Rows.product, Rows.row]
theorem run_ok {α β : Type} (f : α → Rowing β) (a : α) (w) : (liftM (Except.ok a : Except Abort α) >>= f) w = f a w ∧ (liftM (some a) >>= f) w = f a w := ⟨rfl, rfl⟩
theorem run_get {β : Type} (f : Making → Rowing β) (w) : (get >>= f) w = f w w := rfl
theorem run_set {β : Type} (f : PUnit → Rowing β) (w w' : Making) : (set w' >>= f) w = f () w' := rfl
theorem run_modify {β : Type} (f : PUnit → Rowing β) (w) (u : Making → Making) : (modify u >>= f) w = f () (u w) := rfl
theorem told_rows {c : Scene} {b g} (P : c.P = bent Q b) (j : c.j = 0) (n : c.check = some 0) (v : Slots.view c.views 0 = nought)
    (m : c.word = none → (c.msg 2).length = 97 ∧ (entryOf [.F, .P26] (c.msg 2)).isSome) :
    ∃ a b z, c.all [0, 1] 1 ⟨[nought, g], []⟩ ⟨.empty, noVecs, [], []⟩ = some (.ok (), z) ∧ z.book = blinded a b := by
  have t : c.tests = [test .F 0, test .P26 1] := by simp [Scene.tests, n, P, c1, T0, vec_val]
  obtain ⟨e, he⟩ : ∃ e, c.ends 1 = modify fun w => { w with ends := e } := by
    rw [Scene.ends, if_pos (by simp [n, Scene.commit, P, c1, T0, word_val])]
    cases w : c.word with
    | some _ => exact ⟨_, rfl⟩
    | none =>
      obtain ⟨l, e⟩ := m w
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 e
      simp [Scene.bytesIn, P, j, c1, l, loadAt, t, t1, List.take_of_length_le l.le, e, orElse]
      exact ⟨_, rfl⟩
  have w : (Slots.weights fieldF c.P (test .F 0) (coinsOf nought 0 .F) 0).isSome ∧ (Slots.weights fieldP c.P (test .P26 1) (coinsOf nought 0 .P26) 0).isSome := by
    simp [draws_f, draws_p, Slots.weights, Slots.before, Slots.takesAt, Slots.ringAt, Slots.order, Check.takes, test, vec_val, nats, word_val, P, c1, row, Field.on,
      fieldF, fieldP, Check.upto, Check.checkF, Check.checkP]
  have r : Log.replies ⟨[nought, g], []⟩ c.P 0 = some [] := by simp [Log.replies, opensBy, P, c1, T0, vec_val, t1, eachBytes, eachOf]
  obtain ⟨x, hx⟩ := one_row fieldF (c := c) .F .Residue 0 (by simp [P, c1]) [e[0]!] [] (by simp [P, c1]) v w.1
  obtain ⟨y, hy⟩ := one_row fieldP (c := c) .P26 .Short 1 (by simp [P, c1]) [e[1]!] [] (by simp [P, c1]) v w.2
  have k : c.taken [0, 1] 1 = [] := by simp [Scene.taken, P, c1]
  simp only [Scene.all, List.range'_one, List.forM_eq_forM, List.forM_cons, List.forM_nil, k, n, he, Option.toList, r, t]
  simp [List.range_succ, Scene.told, t, t1, orElse] at hx hy ⊢
  refine ⟨_, _, _, _, _, _, ⟨blinded x y, noVecs, [], e⟩, ?_, rfl⟩
  simp only [run_modify, run_ok, run_get, run_set, nats, List.map_nil, List.nil_append, Book.empty, hx, hy, Option.map_some, Bool.true_eq_false, if_false, pure_bind]
  rfl
theorem room_blinded (keys a b) : Page.Room { blank keys with book := blinded a b } 0 ∧ SeedEngineFirm.entries Book.empty < SeedEngineFirm.entries (blinded a b) := by
  simp [Page.Room, blank, valid, SeedEngineFirm.entries, blinded, Book.empty, Book.sizes]
theorem rows_tally (aes) (u : Reading) (keys) (g : Bytes) (P : u.g.plan = Q) (c : u.closed = true) (n : u.names = [nought]) (l : logIn u.record = ⟨[nought, g], []⟩)
    (v : Slots.view u.record.views.deref 0 = nought) (k : u.keys.isNone = u.g.shadow) (h : ∀ w, (u.g.mem.points w).There ↔ w < 2)
    (p : u.g.mem.publics = ones ∨ u.g.mem.publics = nils) (s : u.g.mem.stars = [])
    (m : u.keys = none → (u.msg 2 0).length = 97 ∧ (entryOf [.F, .P26] (u.msg 2 0)).isSome) :
    ∃ a b y, u.rows aes (blank keys) [0, 1] (some 0) = some (.ok (), { blank keys with book := blinded a b }, y) := by
  have last : u.last = 1 := by simp [Reading.last, l, Log.done, P, onQ1]
  have bt : u.g.bent = bent Q u.g.shadow := by rw [Glass.bent, P]
  have w : (u.scene aes (blank keys) u.g.mem (some 0)).wanted [0, 1] 1 = [0, 1, 2, 3] := by
    simp [Scene.wanted, Scene.taken, Reading.scene, bt, c1, row, readBy, lone, nats, word_val, T0, List.range']
  obtain ⟨y, hy, pt, pu, sr⟩ := forms aes P k h
  obtain ⟨a, b, z, hz, hb⟩ := told_rows (c := u.scene aes (blank keys) y.mem (some 0)) (g := g) bt rfl rfl v fun e => m (by simpa [Reading.scene] using e)
  simp only [Reading.rows, last, w, n, hy, l]
  rw [if_pos ⟨c, P ▸ onQ1.2.2.2.2.2.2.2.2.2.1, by rw [P]; rfl, by rw [P, onQ1.2.2.2.2.1]; exact (by decide : 0 ∈ members 7),
    by simp [Scene.commit, Reading.scene, bt, c1, T0, word_val]⟩, if_neg (by simp), if_pos]
  · exact ⟨a, b, y, by rw [show (blank keys).book = .empty from rfl, hz, ← hb]; rfl⟩
  · rcases p with p | p <;>
      simp [Scene.Ready, Scene.tests, Reading.scene, bt, c1, T0, vec_val, t1, t2, Slots.RowsThere, row, lone, reads, formWires, starWires, word_val, pt, pu, p, sr, s,
        nats, Check.Fresh, ones, nils, show ∀ l, (Vec.q l).There from nofun, show ∀ l, (Vec.ten l).There from nofun]
theorem tallied : ∃ aes k x d, IsAudit x.plan ∧ ∃ c < (tallies x.plan).length, BothRead aes k x d (under x.plan c) (some c) := by
  obtain ⟨k, f, e, m⟩ := SeedEngine.Witness.fits four valid 0#usize (by simp [four])
  obtain ⟨x, c, b, g, r, -, P, me, now, pt, pu, nm, vw, hg, sn, en⟩ := plays default f e (by rw [m]; rfl)
  obtain ⟨y, l, v⟩ := exists_record hg
  let on (keys) (g : Glass) : Reading := ⟨keys, g, x.names, y, true, fun r _ => x.sent.getD r []⟩
  have t (w) : ((ones w).There ↔ w < 2) ∧ ((nils w).There ↔ w < 2) := by rcases w with _ | _ | w <;> simp [ones, nils, Vec.There]
  obtain ⟨_, _, _, hu⟩ := rows_tally default (on (some k) (holding Q)) (some k) g rfl rfl nm l v rfl (fun w => (t w).1) (.inr rfl) rfl nofun
  obtain ⟨_, _, _, hs⟩ := rows_tally default (on none (shading Q)) none g rfl rfl nm l v rfl (fun w => (t w).2) (.inl rfl) rfl fun _ => by simpa [on, sn] using en
  have u : under x.plan 0 = [0, 1] := P ▸ c2.2.2.2.2.2.2
  have M : (∃ M, IsMirror M (holding Q)) ∧ ∃ M, IsMirror M (shading Q) :=
    ⟨typed false (by simp [Q, Q5, bent, vec_val]) (by simp [Q, Q5, bent, Paired, node, shown, vec_val]) c2.1,
      typed true (by simp [Q, Q5, bent, vec_val]) (by simp [Q, Q5, bent, Paired, node, shown, vec_val]) c2.1⟩
  refine ⟨default, k, x, 1, P ▸ audits.1, 0, by simp [P, onQ1], Batch.Witness.aligned _, f.either, P ▸ grewQ, r,
    ⟨by simp [P, Q, Q5], by simp [P, onQ1, T0, vec_val, t1, nats], by simp [P, Q, Q5, vec_val], by simp [P, Q, Q5, vec_val]⟩, by simp [P, Q, Q5, Rowed],
    on (some k) (holding Q), on none (shading Q), blank (some k), blank none, _, _, _, _,
    ⟨now, rfl, rfl, P ▸ split (by simp [P, Q, Q5, Paired, node, shown, vec_val]) (by simp [P, Q, Q5, vec_val]) (P ▸ M) pt pu, rfl, rfl, rfl, ?_, fun _ => rfl⟩,
    rfl, me.symm, me.symm, u ▸ hu, u ▸ hs, (room_blinded ..).1, (room_blinded ..).1, empty_clear, (room_blinded none ..).2⟩
  simp [logAt, opensBy, P, onQ1, T0, vec_val, t1, vw, on, l]

end Refine.SeedEngineFirm.Met.Sheets
