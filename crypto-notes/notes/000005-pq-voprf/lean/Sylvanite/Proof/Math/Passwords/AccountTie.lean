import Sylvanite.Proof.Math.Passwords.AccountTieRun
import Sylvanite.Proof.Math.Passwords.AccountTieBad
import Sylvanite.Proof.Math.Passwords.AccountTieCost
/-! The accounts play `mild` behind the layer, until `Rear.bad`. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Final.Model Harden Web Ind
open Sylvanite.Comp hiding pure

variable {K St SK τ : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} {shape : Bytes → Option Shape}
  {s : Rear K St} {V : ℕ → Option ℕ} {t : Table} {A : ℕ → Acct St} {kept : ℕ → Option Bytes} {m : Mode}

variable (shape) in
def testR (c : Cfg) (d : Desk) (k : ℕ) (dec : Bytes) (s : Shared K) (a : Acct St) (r : Ref) (door : Door) (q : Web.Ask) :
    Hon K St SK (Out × Acct St × Shared K) :=
  let a₁ := if door = .moves then noteR k a [.offer r] else a
  match a.book.notes.record with
  | none => runR c d k dec s (noteR k a₁ (if a.book.notes.unknown = none then [.unknown] else [])) (a.book.notes.unknown.getD k)
      r door 0 (begin shape · q)
  | some (v, g) => runR c d k dec s a₁ g r door v (begin shape · q)

noncomputable def testsL (x : Left) (l : Shown) (c : Cfg) (d : Desk) (k : ℕ) (t : Table) (r r' : Ref) (door : Door) (changes : Bool) :=
  let es : List Entry := if door = .moves then [.offer r'] else []
  let p g v refs := do sized l [r, r']; onDesk ready; testL x l c refs g r r' door changes v
  match l.notes.record with
  | none => runL c d k ((if l.notes.unknown = none then [Entry.unknown] else []) ++ es) t (l.notes.unknown.getD k) r' door 0
      (p (l.notes.unknown.getD k) 0)
  | some (v, g) => runL c d k es t g r' door v (p g v)

variable (shape) in
def bodyR (c : Cfg) (d : Desk) (k : ℕ) (dec : Bytes) (s : Shared K) (a : Acct St) (e : Event) : Hon K St SK (Out × Acct St × Shared K) :=
  let (b, n) := (a.book, a.book.notes)
  let sets (a : Acct St) (l : List Entry) (r : Ref) :=
    runR c d k dec s (noteR k a (l ++ .offer r :: if n.era = none then [.era] else [])) (n.era.getD k) r .seen 0
  let idle : Hon K St SK (Out × Acct St × Shared K) := pure (none, a, s)
  match e with
  | .named _ => idle
  | .enrol r => (b.read r).elim idle fun pw => sets a [] r (begin shape · (.enrol a.name pw))
  | .check r door => (b.read r).elim idle fun pw => testR shape c d k dec s a r door (.check a.name pw)
  | .change r r' => (b.read r).elim idle fun pw => (b.read r').elim idle fun new =>
      testR shape c d k dec s a r' .moves (.change a.name pw new)
  | .renew =>
    a.renewal.elim idle fun x => n.next.elim idle fun r => sets { a with renewal := none } [.renewed] r (renew shape · x)
  | .answer g j x =>
    (a.jobs g)[j]?.join.elim idle fun (job, r, door, v) =>
      runR c d k dec s { a with jobs := Function.update a.jobs g ((a.jobs g).set j none) } g r door v fun _ => resume x job
  | .lose => pure (none, noteR k { a with record := none } [.lose], s)

open Classical in
noncomputable def bodyL (x : Left) (l : Shown) (c : Cfg) (d : Desk) (k : ℕ) (t : Table) (e : Event) :
    Comp More More.Ans (Out × List (ℕ × Entry) × Option Bytes × Table) :=
  let n := l.notes
  let sets (es : List Entry) (r : Ref) (p : ℕ → List Bytes → Lay Move) :=
    runL c d k (es ++ .offer r :: if n.era = none then [.era] else []) t (n.era.getD k) r .seen 0 (p (n.era.getD k))
  let idle : Comp More More.Ans (Out × List (ℕ × Entry) × Option Bytes × Table) := pure (none, [], none, t)
  match e with
  | .named _ => idle
  | .enrol r =>
    if l.size r = none then idle else sets [] r fun g refs => do
      sized l [r]; onDesk ready
      if (← get).1.get = .fails then throw none
      if n.record ≠ none then throw (some .conflict)
      setL x c refs g r false
  | .check r door => if l.size r = none then idle else testsL x l c d k t r r door false
  | .change r r' => if l.size r = none ∨ l.size r' = none then idle else testsL x l c d k t r r' .moves true
  | .renew => n.next.elim idle fun r => sets [.renewed] r fun g refs => do
      onDesk ready; if n.moves then moveL x l c refs r else setL x c refs g r true
  | .answer g j a =>
    ((t.jobs g)[j]?.join.filter fun _ => (g, .era) ∈ l.recent ∨ (g, .unknown) ∈ l.recent).elim idle fun w =>
      let (r, door, v) : Ref × Door × ℕ := match w with
        | .check _ _ _ _ r door v => (r, door, v)
        | .set _ f _ => (f.pw, .seen, 0)
      runL c d k [] { t with jobs := Function.update t.jobs g ((t.jobs g).set j none) } g r door v fun _ => resumeL l g a w
  | .lose => pure (none, [(k, .lose)], none, t)

theorem step_body (c d k e) (a : Acct St) (s : Shared K) : step (SK := SK) shape (c, d, k, e) a s =
    s.decoy.elim (Comp.ask (R := Call.Ans) (.rand 32)) pure >>= fun dec =>
    if k < s.count then pure (none, a, { s with decoy := some dec }) else
    let s := { s with decoy := some dec, count := k + 1 }
    if !a.book.notes.named then
      match e with
      | .named x => if x ∈ s.names ∨ 2 ^ 20 ≤ x.length then pure (none, a, s) else
        pure (none, noteR k { a with name := x } [.named], { s with names := x :: s.names })
      | _ => pure (none, a, s)
    else bodyR shape c d k dec s a e := by
  cases e <;> rfl

theorem stepL_body (x l c d k e t) : stepL x l (c, d, k, e) t = Comp.ask (R := More.Ans) .draw >>= fun _ =>
    if k < t.count then pure (none, [], none, t) else
    let t := { t with count := k + 1 }
    if !l.notes.named then
      match e with
      | .named a => if a ∈ t.names ∨ 2 ^ 20 ≤ a.length then pure (none, [], none, t) else
        pure (none, [(k, .named)], none, { t with names := a :: t.names })
      | _ => pure (none, [], none, t)
    else bodyL x l c d k t e := by
  cases e <;> rfl

/-- The check of sizes and of the ledger before a first step. -/
theorem first_J {U z₀ l rs} {bad : Bool} {P : Act K St SK (Next St)} {X : Lay Move} {Φ} (hz : Inv none U z₀ z₀)
    (e : rs.any (l.size · = some false) = bad) (E : ∀ w z, Inv none U z₀ z → z₀.Kept z → Φ (.error w) (.error w) z)
    (k : ∀ z, Inv none U z₀ z → z₀.Calm z → Jg h shape false z P X Φ) :
    Jg h shape false z₀ (if bad then fail .malformed >>= fun _ : Unit => ready >>= fun _ => P else ready >>= fun _ => P)
      (sized l rs >>= fun _ => onDesk ready >>= fun _ => X) Φ := by
  simp only [sized, e]
  cases bad
  · exact (Ledgy.ready.J hz.desk).next (fun _ _ z _ c => k z (hz.calm c.2) c.2)
      fun w z _ c => E w z (hz.calm c) ⟨c.2.2.2.1, by rw [c.2.2.1], c.2.2.2.2.1⟩
  · exact Cp.pure fun _ => E _ _ hz ⟨rfl, rfl, rfl⟩

theorem long (pw : Bytes) : decide ((some pw).map (fun x => decide (x.length < 2 ^ 20)) = some false) = decide (2 ^ 20 ≤ pw.length) := by
  generalize 2 ^ 20 = n; simp

theorem lookup_run {α} (a) (k : Option Bytes → Act K St SK α) (d : Desk) : (lookup a >>= k).run d = match d.get with
    | .works => (k (d.records a)).run d
    | .fails => pure (.error none, d)
    | .odd => (k ((d.records a).map fun _ => [])).run d := by
  obtain ⟨_, _, _, _ | _ | _, _⟩ := d <;> rfl

theorem Res.error {a a₁ : Acct St} {k g r door v} {z₀ z : Both K St} {w} (x : z₀.Kept z) :
    Res V m a a₁ k g r door v z₀ (.error w) (.error w) z := ⟨rfl, .inr ⟨⟨nofun, nofun⟩, .inl ⟨x, fun _ => ⟨nofun, nofun⟩⟩⟩⟩

theorem Res.sent {a a₁ : Acct St} {k g r door v U P} {z₀ z : Both K St} {p : Act K St SK (Next St)} {x : Lay Move}
    (j : J h shape false z p x (fun a a' z => Inv none U z₀ z ∧ z₀.Kept z ∧ Sent a₁.name a₁.book.read r door v P z₀ a a' z)
      fun _ z => Inv none U z₀ z ∧ z₀.Kept z)
    (e : ∀ job w s', Later none z₀.s s' → P job w → Extra V s' a₁.book g (job, r, door, v) w) :
    Jg h shape false z p x fun x y z => Inv none U z₀ z ∧ Res V m a a₁ k g r door v z₀ x y z := Jg.mono j fun x y z _ q => by
  rcases x with _ | x <;> rcases y with _ | y
  · obtain ⟨rfl, q⟩ := q; exact ⟨q.1, .error q.2⟩
  · exact q.elim
  · exact q.elim
  obtain ⟨i, kp, q, job, w, rfl, rfl, a₂, a₃, a₄⟩ := q
  exact ⟨i, rfl, .inl ⟨kp, q, job, w, rfl, rfl, ⟨a₂, e _ _ _ i.grows.later a₄⟩, a₃⟩⟩

section
variable (F : Farm V A kept t s) (G : Global t s) {n k : ℕ} (hk : t.count ≤ k ∧ m.since ≤ k) (nm : (A n).book.notes.named)
include F G hk

theorem Farm.bump : One V { t with count := k + 1 } s (A n) (kept n) :=
  (F.one n).grow (.refl none s) (fun _ _ => id) (fun _ _ _ _ => nofun) (fun _ _ => ⟨rfl, rfl⟩) List.prefix_rfl (fun _ => id)
    (by have := hk.1; dsimp only; omega) fun _ _ _ => rfl

/-- A step in which no party runs; the account's book only notes the entries `es`. -/
theorem Farm.quiet {sh : Shared K} {names a' es} (hs : Sh sh { t with count := k + 1, names } s)
    (one : One V { t with count := k + 1, names } s a' (kept n)) (sub : t.names ⊆ names)
    (book : a'.book = (noteR k (A n) es).book) (fits : ∀ e ∈ es, m.fits (m.offered ((A n).book.shows m).recent (A n).book.notes.next) (k, e))
    (name : a'.book.notes.named → (A n).book.notes.named ∧ a'.name = (A n).name ∨ a'.name ∉ t.names)
    (keeps : (A n).book.notes.named → a'.book.notes.named ∧ a'.name = (A n).name ∧
      ∀ g, (A n).book.notes.unknown = some g → a'.book.notes.unknown = some g) :
    After V s m t (A n) (kept n) (none, a', sh) ((none, es.map (k, ·), none, { t with count := k + 1, names }), s) := by
  refine ⟨rfl, ?_, { G with }, hs, V, one, ⟨none, .refl .., nofun⟩, fun _ _ => id,
    ⟨fun v i x => have := F.vers.1 v i x; ⟨this.1, by have := hk.1; dsimp only; omega, this.2.2⟩, F.vers.2⟩, fun _ _ => ⟨rfl, rfl⟩,
    ⟨List.prefix_rfl, sub, by have := hk.1; dsimp only; omega⟩, fun _ _ => rfl, fun e x => ?_, name, keeps, ⟨0, fun _ _ _ => .inl⟩, fun _ => .inl⟩
  · rw [put_eq, book]; · rfl
    intro x y
    obtain ⟨x, z, rfl⟩ := List.mem_map.1 y
    exact fits x z
  · dsimp only at x; rw [book] at x
    refine (List.mem_append.1 x).symm.imp_right fun y => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 y; exact hk.1

theorem Farm.idle {sh : Shared K} (hs : Sh sh { t with count := k + 1 } s) :
    After V s m t (A n) (kept n) (none, A n, sh) ((none, [], none, { t with count := k + 1 }), s) :=
  F.quiet G hk (es := []) hs (F.bump G hk) (fun _ => id) rfl nofun (fun x => .inl ⟨x, rfl⟩) fun x => ⟨x, rfl, fun _ => id⟩

include nm
theorem Farm.pre {es U a₁} (one : One V { t with count := k + 1 } s a₁ (kept n))
    (book : a₁.book = (noteR k (A n) es).book ∧ a₁.name = (A n).name)
    (fits : ∀ e ∈ es, m.fits (m.offered ((A n).book.shows m).recent (A n).book.notes.next) (k, e))
    (named : a₁.book.notes.named ∧ ∀ g, (A n).book.notes.unknown = some g → a₁.book.notes.unknown = some g)
    (unknown : s.back.unknown ⊆ U ∧ ∀ u ∈ U, u ∈ s.back.unknown ∨ ∃ g, u = ((A n).name, len64 g) ∧ a₁.book.notes.unknown = some g) :
    Pre V s m t (A n) k es none U { t with count := k + 1 } a₁ (kept n) :=
  ⟨one, G, F.vers, ⟨F.two.trans hk.1, hk⟩, book, fits, rfl, fun _ => ⟨rfl, fun _ => rfl, fun _ _ x => ⟨x, fun _ => nofun⟩⟩, nofun,
    ⟨nm, named⟩, unknown⟩

/-- The notes before a password is set. -/
theorem Farm.offer (r) : let a₁ := noteR k (A n) (.offer r :: if (A n).book.notes.era = none then [.era] else [])
    One V { t with count := k + 1 } s a₁ (kept n) ∧ a₁.book.notes = { (A n).book.notes with era := some ((A n).book.notes.era.getD k) } ∧
      a₁.book.offers ((A n).book.notes.era.getD k) r := by
  have o := F.bump G hk (n := n)
  have k₂ : 2 ≤ k ∧ k + 1 = k + 1 := ⟨F.two.trans hk.1, rfl⟩
  rcases e : (A n).book.notes.era with _ | g
  · exact ⟨(o.era k₂ nm (F.free k hk.1) fun x => ((F.one n).stamps _ x).2.not_ge hk.1).offer k₂ nm r, rfl, k, le_rfl, .head _⟩
  · refine ⟨o.offer k₂ nm r, by rw [Option.getD_some]; exact (rfl : _ = (A n).book.notes).trans (by rw [← e]), k, ?_, .head _⟩
    exact (((F.one n).stamps _ ((notes_era _).1 g e)).2.trans_le hk.1).le

variable (hs : Still h) {sh : Shared K} (hh : Sh sh { t with count := k + 1 } s) {c : Cfg} {d : Desk}
include hs hh

theorem Farm.test {r r' pw pw' door q} {ch : Bool} (hr : (A n).book.read r = some pw) (hr' : (A n).book.read r' = some pw')
    (hc : ch = false → r' = r) (tr : door ≠ .quiet → r ∈ m.tried) (st : door = .moves → r' ∈ m.set)
    (sz : (r ∈ m.quiet ∨ r ∈ m.tried ∨ r ∈ m.set) ∧ (r' ∈ m.quiet ∨ r' ∈ m.tried ∨ r' ∈ m.set))
    (new : m.since = 0 ∨ (((A n).book.shows m).notes.record.elim ((A n).book.shows m).notes.unknown fun x => some (min x.1 x.2)) ≠ some 0)
    (hq : ∀ w : Web K, begin (St := St) (SK := SK) shape w q = if decide (2 ^ 20 ≤ pw.length) || decide (2 ^ 20 ≤ pw'.length) then
      fail .malformed >>= fun _ : Unit => ready >>= fun _ => test shape w (A n).name pw (if ch then some pw' else none)
      else ready >>= fun _ => test shape w (A n).name pw (if ch then some pw' else none)) :
    Cp h shape (testR shape c d k s.back.decoy sh (A n) r' door q)
      ((testsL ⟨some (A n).name, (A n).book.read, kept n⟩ ((A n).book.shows m) c d k { t with count := k + 1 } r r' door ch).sim
        (Rear.step shape false) s) (After V s m t (A n) (kept n)) := by
  obtain ⟨v₁, v₂, v₃⟩ := shows_new new
  have k₂ : 2 ≤ k ∧ k + 1 = k + 1 := ⟨F.two.trans hk.1, rfl⟩
  have o := F.one n
  have any : [r, r'].any (((A n).book.shows m).size · = some false) = (decide (2 ^ 20 ≤ pw.length) || decide (2 ^ 20 ≤ pw'.length)) := by
    simp only [List.any_cons, List.any_nil, shows_size sz.1, shows_size sz.2, hr, hr', long, Bool.or_false]
  obtain ⟨a₀, es, e₀, e₁, b₀, o₀, n₀, of, ft⟩ : ∃ a₀ es, (if door = .moves then noteR k (A n) [.offer r'] else A n) = a₀ ∧
      (if door = .moves then [Entry.offer r'] else []) = es ∧ a₀ = noteR k (A n) es ∧ One V { t with count := k + 1 } s a₀ (kept n) ∧
      a₀.book.notes = (A n).book.notes ∧ (door = .moves → (k, .offer r') ∈ a₀.book.log) ∧
      ∀ e ∈ es, m.fits (m.offered ((A n).book.shows m).recent (A n).book.notes.next) (k, e) := by
    by_cases dm : door = .moves
    · exact ⟨_, _, if_pos dm, if_pos dm, rfl, (F.bump G hk).offer k₂ nm r', rfl, fun _ => .head _,
        by rintro _ (_ | ⟨_, ⟨⟩⟩); exact ⟨hk.2, .inl (st dm)⟩⟩
    · exact ⟨_, _, if_neg dm, if_neg dm, rfl, F.bump G hk, rfl, fun x => (dm x).elim, nofun⟩
  unfold testR testsL
  simp only [e₀, e₁, v₁, hq]
  rcases e : (A n).book.notes.record with _ | ⟨v, g⟩ <;> dsimp only
  · rw [v₂ e]
    obtain ⟨a₁, g, e₂, e₃, o₁, n₁, own, le, sub⟩ : ∃ a₁ g,
        noteR k a₀ (if (A n).book.notes.unknown = none then [.unknown] else []) = a₁ ∧ (A n).book.notes.unknown.getD k = g ∧
        One V { t with count := k + 1 } s a₁ (kept n) ∧ a₁.book.notes = { (A n).book.notes with unknown := some g } ∧
        (g, .unknown) ∈ a₁.book.log ∧ (g ≤ k ∧ (g = k ∧ (A n).book.notes.unknown = none ∨ (A n).book.notes.unknown = some g)) ∧
        a₀.book.log ⊆ a₁.book.log := by
      rcases u : (A n).book.notes.unknown with _ | g
      · exact ⟨_, _, rfl, rfl, o₀.unknown k₂ (n₀ ▸ nm) (F.free k hk.1), by rw [← n₀]; rfl, .head _, ⟨le_rfl, .inl ⟨rfl, rfl⟩⟩,
          List.subset_cons_self ..⟩
      · exact ⟨_, _, rfl, rfl, o₀, n₀.trans (by rw [Option.getD_some, ← u]), (notes_era _).2 g (n₀ ▸ u),
          ⟨((o.stamps _ ((notes_era _).2 g u)).2.trans_le hk.1).le, .inr rfl⟩, fun _ => id⟩
    have b₁ : a₁.book = (noteR k (A n) ((if (A n).book.notes.unknown = none then [.unknown] else []) ++ es)).book ∧
        a₁.name = (A n).name := by subst e₂ b₀; simp [noteR]
    have rd : a₁.book.read = (A n).book.read := by rw [b₁.1]; rfl
    rw [e₂, e₃]
    have p := F.pre G hk nm (U := (a₁.name, len64 g) :: s.back.unknown) o₁ b₁
      (fun x y => (List.mem_append.1 y).elim (fun y => by
        split at y
        exacts [by cases List.mem_singleton.1 y; exact hk.2, nomatch y]) (ft x))
      ⟨by rw [n₁]; exact nm, fun g' x => by rw [n₁]; exact le.2.elim (fun y => nomatch y.2.symm.trans x) fun y => y.symm.trans x⟩
      ⟨List.subset_cons_self .., fun u x => (List.mem_cons.1 x).symm.imp_right fun x => ⟨g, b₁.2 ▸ x, by rw [n₁]⟩⟩
    refine p.run hh (.inr own) fun w refs bw => first_J (p.inv d) any (fun _ _ x y => ⟨x, .error y⟩) fun z iz cz => ?_
    have rc : z.d.records a₁.name = none := by rw [cz.2.2.2.1]; simp [start, o₁.empty (by rw [n₁]; exact e)]
    rw [← b₁.2, ← rd]
    refine Res.sent (test_J bw iz ⟨cz.2.2.2.1, by rw [cz.2.2.1], cz.2.2.2.2.1⟩ hs (rd ▸ hr) (rd ▸ hr') hc
      (by rw [v₁, e, rc]; simp) (fun _ => ⟨.head _, fun u x => ?_⟩) (by rw [rc]; nofun)) ?_
    · rw [b₁.2] at x ⊢
      rcases List.mem_cons.1 x with rfl | x
      · simp
      obtain ⟨n', g', x₁, rfl, x₃⟩ := F.unknown u x
      have lg := (notes_era _).2 g' x₃
      refine propext ⟨fun y => ?_, fun y => ?_⟩
      · obtain rfl := F.names _ _ x₁ nm y
        rcases le.2 with z | z
        exacts [(nomatch z.2.symm.trans x₃), by cases z.symm.trans x₃; rfl]
      · obtain rfl := (len64_inj (a := []) (b := []) (congrArg (· ++ []) y)).1
        rcases le.2 with z | z
        · have := ((F.one n').stamps _ lg).2; have := hk.1; dsimp only at *; omega
        · rw [F.stamps _ _ _ lg _ ((notes_era _).2 _ z) rfl]
    · rintro _ _ _ - ⟨_, _, _, _, i, _, _, rfl, rfl, x⟩
      exact ⟨fun y q => ((x y q).2 (cz.2.2.2.1 ▸ rc)).elim, fun dm => ⟨k, le.1, sub (of dm)⟩⟩
  · have b₁ : a₀.book = (noteR k (A n) es).book ∧ a₀.name = (A n).name := by subst b₀; exact ⟨rfl, rfl⟩
    have rd : a₀.book.read = (A n).book.read := by rw [b₁.1]; rfl
    have p := F.pre G hk nm (U := s.back.unknown) o₀ b₁ ft ⟨n₀ ▸ nm, fun _ x => n₀ ▸ x⟩ ⟨fun _ => id, fun _ => .inl⟩
    obtain ⟨a₁, a₂, i, y, e', q', f, c₁, c₂, c₃, c₄, c₅, c₆, k', c₇, c₈⟩ := o.record v g e
    have a₃ : (g, .era) ∈ a₀.book.log := by rw [b₁.1]; exact List.mem_append_right _ a₂
    refine p.run hh (.inl a₃) fun w refs bw => first_J (p.inv d) any (fun _ _ x y => ⟨x, .error y⟩) fun z iz cz => ?_
    have rc : z.d.records a₀.name = some y := by rw [cz.2.2.2.1]; subst b₀; simpa [start, noteR] using c₃
    rw [← b₁.2, ← rd]
    refine Res.sent (test_J bw iz ⟨cz.2.2.2.1, by rw [cz.2.2.1], cz.2.2.2.2.1⟩ hs (rd ▸ hr) (rd ▸ hr') hc
      (by rw [v₁, e, rc]; simp) (by rw [rc]; nofun) ?_) ?_
    · rw [rc]; rintro _ ⟨⟩
      refine ⟨i, e', q', f, by rw [cz.2.2.1]; exact c₂, by rw [cz.2.1, b₁.2]; exact c₄, by rw [cz.2.2.1]; exact c₅, fun dq => ?_⟩
      have : (k', Entry.offer f.pw) ∈ ((A n).book.shows m).recent := (recent_iff o.sorted ((v₃ _ _ e).trans c₇)).2 c₈
      exact ⟨fun x => Option.some.inj (hr.symm.trans (x.2.2.trans c₆)),
        fun x => ⟨tr dq, .inr (.inr ⟨_, this⟩), by rw [hr, c₆, x]⟩⟩
    · rintro _ _ _ - ⟨_, _, _, _, i', _, _, rfl, rfl, x⟩
      refine ⟨fun y q => ⟨?_, a₁, notes_record _ v g (n₀ ▸ e)⟩, fun dm => ⟨k, ((o.stamps _ a₂).2.trans_le hk.1).le, of dm⟩⟩
      cases c₂.symm.trans (x y q).1; exact c₁

theorem Farm.body (nb : ¬ s.bad shape) {e} (ad : m.admits ((A n).book.shows m) e) :
    Cp h shape (bodyR shape c d k s.back.decoy sh (A n) e)
      ((bodyL ⟨some (A n).name, (A n).book.read, kept n⟩ ((A n).book.shows m) c d k { t with count := k + 1 } e).sim
        (Rear.step shape false) s) (After V s m t (A n) (kept n)) := by
  have o := F.one n
  have k₂ : 2 ≤ k ∧ k + 1 = k + 1 := ⟨F.two.trans hk.1, rfl⟩
  have idle := Cp.pure (h := h) (shape := shape) (F.idle G hk hh (n := n))
  have sn : ¬ 2 ^ 20 ≤ (A n).name.length := (o.name nm).2.not_ge
  have era {l : List Entry} (x : ∀ e ∈ l, m.fits (m.offered ((A n).book.shows m).recent (A n).book.notes.next) (k, e)) :
      ∀ e ∈ l ++ if (A n).book.notes.era = none then [.era] else [],
        m.fits (m.offered ((A n).book.shows m).recent (A n).book.notes.next) (k, e) :=
    fun e y => (List.mem_append.1 y).elim (x e) fun y => by
      split at y
      exacts [by cases List.mem_singleton.1 y; exact hk.2, nomatch y]
  cases e <;> simp only [bodyR, bodyL, Mode.admits] at ad ⊢
  case named => exact idle
  case lose =>
    exact .pure (F.quiet G hk (es := [.lose]) hh ((F.bump G hk).lose k₂ nm) (fun _ => id) rfl (by rintro _ (_ | ⟨_, ⟨⟩⟩); exact hk.2)
      (fun _ => .inl ⟨nm, rfl⟩) fun x => ⟨x, rfl, fun _ => id⟩)
  case check r door =>
    have sz : r ∈ m.quiet ∨ r ∈ m.tried ∨ r ∈ m.set := by have := ad.1; split at this <;> tauto
    rw [shows_size sz]
    rcases hr : (A n).book.read r with _ | pw
    · exact idle
    exact F.test G hk nm hs hh hr hr (fun _ => rfl) (fun x => by simpa [x] using ad.1) ad.2.1 ⟨sz, sz⟩ ad.2.2 fun w => by
      have : [(A n).name, pw].any (2 ^ 20 ≤ ·.length) = (decide (2 ^ 20 ≤ pw.length) || decide (2 ^ 20 ≤ pw.length)) := by
        simp only [List.any_cons, List.any_nil, decide_eq_false sn, Bool.false_or, Bool.or_false, Bool.or_self]
      rw [← this]; rfl
  case change r r' =>
    rw [shows_size (.inr (.inl ad.1)), shows_size (.inr (.inr ad.2.1))]
    rcases hr : (A n).book.read r with _ | pw
    · simpa using idle
    rcases hr' : (A n).book.read r' with _ | pw'
    · simpa using idle
    exact F.test G hk nm hs hh hr hr' nofun (fun _ => ad.1) (fun _ => ad.2.1) ⟨.inr (.inl ad.1), .inr (.inr ad.2.1)⟩ ad.2.2 fun w => by
      have : [(A n).name, pw, pw'].any (2 ^ 20 ≤ ·.length) = (decide (2 ^ 20 ≤ pw.length) || decide (2 ^ 20 ≤ pw'.length)) := by
        simp only [List.any_cons, List.any_nil, decide_eq_false sn, Bool.false_or, Bool.or_false]
      rw [← this]; rfl
  case enrol r =>
    have sz := shows_size (b := (A n).book) (.inr (.inr ad.1))
    rw [sz, shows_era ad.2]
    rcases hr : (A n).book.read r with _ | pw
    · exact idle
    obtain ⟨o₁, n₁, of⟩ := F.offer G hk nm r
    have p := F.pre G hk nm (U := s.back.unknown) o₁ ⟨rfl, rfl⟩
      (era (l := [.offer r]) (by rintro _ (_ | ⟨_, ⟨⟩⟩); exact ⟨hk.2, .inl ad.1⟩)) ⟨by rw [n₁]; exact nm, fun _ x => by rw [n₁]; exact x⟩
      ⟨fun _ => id, fun _ => .inl⟩
    have own := (notes_era _).1 _ (congrArg Notes.era n₁)
    simp only [Option.elim_some, Option.map_some, reduceCtorEq, if_false, List.nil_append]
    refine p.run hh (.inl own) fun w refs bw => ?_
    have hq : begin (St := St) (SK := SK) shape w (.enrol (A n).name pw) =
        let P := lookup (A n).name >>= fun x => if x.isSome then fail .conflict else set shape w (A n).name pw none none
        if [(A n).name, pw].any (2 ^ 20 ≤ ·.length) then fail .malformed >>= fun _ : Unit => ready >>= fun _ => P
        else ready >>= fun _ => P := rfl
    beta_reduce
    rw [hq]
    refine first_J (p.inv d) (bad := [(A n).name, pw].any (2 ^ 20 ≤ ·.length))
      (by simp only [List.any_cons, List.any_nil, sz, hr, long, decide_eq_false sn, Bool.false_or]) (fun _ _ x y => ⟨x, .error y⟩) fun z iz cz => Jg.get ?_
    have kp : Both.Kept _ z := ⟨cz.2.2.2.1, by rw [cz.2.2.1], cz.2.2.2.2.1⟩
    have rc : z.d.records (A n).name = (A n).record := by rw [cz.2.2.2.1]; simp [start, noteR]
    have gt : z.l.1.get = z.d.get := by rw [iz.desk]
    have lk (x : Lay Move) (y : z.d.get ≠ .fails) {k : Option Bytes → Act K St SK (Next St)} {Φ}
        (j : ∀ o : Option Bytes, o.isSome = (A n).record.isSome → Jg h shape false z (k o) x Φ) :
        Jg h shape false z (lookup (A n).name >>= k) x Φ := by
      rw [← rc] at j
      rcases e : z.d.get with _ | _ | _
      · exact Cp.left (fun _ => by rw [lookup_run, e]) (j _ rfl)
      · exact (y e).elim
      · exact Cp.left (fun _ => by rw [lookup_run, e]) (j _ (Option.isSome_map ..))
    rw [gt]
    by_cases f : z.d.get = .fails
    · rw [if_pos f]
      exact Cp.left (c := pure (.error none, z.d)) (fun _ => by rw [lookup_run, f])
        (.pure fun _ => ⟨iz, .error kp⟩)
    rw [if_neg f]
    refine lk _ f fun x y => ?_
    rcases e : (A n).book.notes.record with _ | ⟨v, g⟩
    · rw [y, o.empty e, if_neg (not_not.2 (shows_none.2 e))]
      refine Res.sent (set_J (keep := none) (old := none) hs bw iz kp hr rfl nofun) ?_
      rintro _ _ _ - ⟨_, _, _, _, rfl, rfl, rfl⟩
      exact ⟨own, of, nofun⟩
    · obtain ⟨-, -, _, _, _, _, _, -, -, q, -⟩ := o.record v g e
      rw [y, q, if_pos (show _ ≠ none from fun x => by rw [shows_none, e] at x; cases x)]
      exact Cp.pure fun _ => ⟨iz, .error kp⟩
  case renew =>
    rw [shows_era ad.1, show ((A n).book.shows m).notes.next = (A n).book.notes.next from rfl]
    have nx := o.next
    rcases e₁ : (A n).renewal with _ | x <;> rcases e₂ : (A n).book.notes.next with _ | r <;> rw [e₁, e₂] at nx <;> try cases nx
    · exact idle
    obtain ⟨o₁, n₁, of⟩ := F.offer G hk nm r
    obtain ⟨o₂, bs⟩ := o₁.renewed k₂ (by rw [n₁]; exact nm) (by rw [n₁]) (by rw [n₁]; simp [e₂])
    obtain ⟨x₁, x₂, x₃, x₄, x₅, -, x₆, x₇⟩ := o.renewal x e₁
    have n₂ := (notes_note { noteR k (A n) (.offer r :: if (A n).book.notes.era = none then [.era] else []) with renewal := none }
      (k, .renewed)).trans (congrArg (·.add (k, .renewed)) n₁)
    simp only [Notes.add, e₂, reduceCtorEq, if_false] at n₂
    have p := F.pre G hk nm (U := s.back.unknown) (es := [.renewed] ++ .offer r :: if (A n).book.notes.era = none then [.era] else [])
      o₂ ⟨rfl, rfl⟩ (era (l := [.renewed, .offer r]) (by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩); exacts [hk.2, ⟨hk.2, .inr (.inl e₂)⟩]))
      ⟨by rw [n₂]; exact nm, fun _ x => by rw [n₂]; exact x⟩ ⟨fun _ => id, fun _ => .inl⟩
    have own := (notes_era _).1 _ (congrArg Notes.era n₂)
    simp only [Option.elim_some]
    refine p.run hh (.inl own) fun w refs bw => ((Ledgy.ready.J (p.inv d).desk).next (fun _ _ z _ cz => ?_)
      fun w z _ c => ⟨(p.inv d).calm c, .error ⟨c.2.2.2.1, by rw [c.2.2.1], c.2.2.2.2.1⟩⟩)
    rw [show ((A n).book.shows m).notes.moves = x.handle.isSome from x₆]
    rcases hd : x.handle with _ | hd' <;> rw [hd] at x₆ x₇
    swap
    · refine Res.sent (move_J bw ((p.inv d).calm cz.2) ⟨cz.2.2.2.2.1, by rw [cz.2.2.2.1], cz.2.2.2.2.2.1⟩ (x₄ r e₂) hd ?_ ⟨x₁, x₂, x₃⟩) ?_
      · rw [shows_moved (by simp [e₂]) (ad.2 x₆), cz.2.2.1, cz.2.2.2.1]; exact x₇ rfl
      rintro _ _ _ l ⟨_, _, _, _, rfl, rfl, rfl⟩
      exact ⟨own, of.imp fun _ x => ⟨x.1, .tail _ x.2⟩, by rintro _ ⟨⟩; exact ⟨_, bs, by rw [n₁]; exact x₅.grow l fun _ _ => id⟩⟩
    rw [Option.elim_none, x₁]
    refine Res.sent (set_J (keep := some x.secret) (old := some x.old) hs bw ((p.inv d).calm cz.2)
      ⟨cz.2.2.2.2.1, by rw [cz.2.2.2.1], cz.2.2.2.2.2.1⟩ (x₄ r e₂) rfl (by rintro _ ⟨⟩; exact ⟨x₂, x₃⟩)) ?_
    rintro _ _ _ l ⟨_, _, _, _, rfl, rfl, rfl⟩
    exact ⟨own, of.imp fun _ x => ⟨x.1, .tail _ x.2⟩, by rintro _ ⟨⟩; exact ⟨_, bs, by rw [n₁]; exact x₅.grow l fun _ _ => id⟩⟩
  case answer g j r =>
    have iff : (g, .era) ∈ ((A n).book.shows m).recent ∨ (g, .unknown) ∈ ((A n).book.shows m).recent ↔ (A n).book.owns g :=
      or_congr (recent_iff o.sorted ad) (recent_iff o.sorted ad)
    by_cases own : (A n).book.owns g
    swap
    · simp only [o.idle g own, iff, own, decide_false]
      simpa using idle
    simp only [iff, own, decide_true, show ∀ x : Option Wait, x.filter (fun _ => true) = x from fun x => by cases x <;> rfl]
    have q := rel_get (o.jobs g own) j
    generalize ((A n).jobs g)[j]? = a at q
    generalize e₂ : (t.jobs g)[j]? = a' at q
    rcases q with (_ | q) | _
    rotate_left
    · exact idle
    · exact idle
    rename_i job w q
    have st {g' y : ℕ} {u : Wait} (a : (Function.update t.jobs g ((t.jobs g).set j none) g')[y]? = some (some u)) :
        (t.jobs g')[y]? = some (some u) ∧ some u.j ≠ some w.j := by
      by_cases e : g' = g
      · subst e; rw [Function.update_self] at a
        by_cases e : j = y
        · subst e; rw [List.getElem?_set] at a; simp at a
        · rw [List.getElem?_set_ne e] at a
          exact ⟨a, fun x => e (F.apart _ _ _ _ _ _ e₂ a (Option.some.inj x).symm).2⟩
      · rw [Function.update_of_ne e] at a
        exact ⟨a, fun x => e (F.apart _ _ _ _ _ _ a e₂ (Option.some.inj x)).1⟩
    have b := F.bump G hk (n := n)
    have p : Pre V s m t (A n) k [] (some w.j) s.back.unknown
        { t with count := k + 1, jobs := Function.update t.jobs g ((t.jobs g).set j none) }
        { A n with jobs := Function.update (A n).jobs g (((A n).jobs g).set j none) } (kept n) := by
      refine ⟨{ b with jobs := fun g' x => ?_, idle := fun g' x => ?_ }, G, F.vers, ⟨k₂.1, hk⟩, ⟨rfl, rfl⟩, nofun, rfl,
        fun g' => ⟨?_, fun x => Function.update_of_ne (by rintro rfl; exact x own) .., fun _ _ x => ⟨(st x).1, fun _ => (st x).2⟩⟩,
        by rintro _ ⟨⟩; exact ⟨g, j, w, own, e₂, rfl⟩, ⟨nm, nm, fun _ => id⟩, fun _ => id, fun _ => .inl⟩
      · have tr {g l l'} (y : List.Forall₂ (Option.Rel (Due V s (A n) g)) l l') {js} :
            List.Forall₂ (Option.Rel (Due V s { A n with jobs := js } g)) l l' := y
        by_cases e : g' = g
        · subst e; simp only [Function.update_self]; exact tr (rel_set (o.jobs _ x) j .none)
        · simp only [Function.update_of_ne e]; exact tr (o.jobs _ x)
      · exact (Function.update_of_ne (by rintro rfl; exact x own) ..).trans (o.idle _ x)
      · by_cases e : g' = g
        · subst e; simp
        · simp [e]
    have rc : ∀ v g, (A n).book.notes.record = some (v, g) → ∃ y, (A n).record = some y ∧ Ver V s v y := fun v g e =>
      have ⟨_, _, i, y, _, _, _, c₁, _, c₃, c₄, _⟩ := o.record v g e
      ⟨y, c₃, i, c₁, by simp [Rear.record, c₄]⟩
    have ver {β y i} (b₂ : V β = some i) (b₃ : s.record (some i) = some y) :
        (A n).book.notes.record.map (·.1) = some β ↔ (A n).record = some y := by
      rcases e' : (A n).book.notes.record with _ | ⟨v, g'⟩
      · simp [o.empty e']
      obtain ⟨y', z, i', z₁, z₂⟩ := rc _ _ e'
      rw [z, Option.map_some, Option.some.injEq, Option.some.injEq]
      refine ⟨fun e => ?_, fun e => F.vers.2 _ _ _ z₁ ?_⟩
      · cases e; cases z₁.symm.trans b₂; exact Option.some.inj (z₂.symm.trans b₃)
      · have d : (s.back.stored.map (·.1)).Nodup := by by_contra c; exact nb (by simp [Rear.bad, c])
        rwa [(List.getElem?_inj (i := i') (j := i) (by simpa using (F.vers.1 _ _ z₁).2.2) d).1
          (by simpa [Rear.record] using z₂.trans (e ▸ b₃.symm))]
    have go := p.run (h := h) (shape := shape) (c := c) (d := d) (r := job.2.1) (door := job.2.2.1) (v := job.2.2.2) hh own
      (P := fun _ => resume r job.1) (X := fun _ => resumeL ((A n).book.shows m) g r w) fun _ _ _ =>
      (resume_J hs (p.inv d) q.1 ?_ ?_).mono ?_
    · obtain ⟨q, -⟩ := q
      cases q <;> exact go
    · obtain ⟨q, x⟩ := q
      rcases q with _ | @⟨_, _, _, _, _, old, _⟩ <;> rintro _ _ _ ⟨⟩
      simp only [start, if_true]
      rcases old with _ | y
      · simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.map_eq_none_iff, shows_none]
        refine ⟨o.empty, fun e => ?_⟩
        rcases e' : (A n).book.notes.record with _ | ⟨v, g'⟩
        · rfl
        · obtain ⟨_, z, -⟩ := rc _ _ e'; cases e.symm.trans z
      obtain ⟨β, b₁, i, b₂, b₃⟩ := x.2.2 y rfl
      simp only [Option.isSome_some, if_true]
      rw [shows_base ad b₁ ⟨(F.vers.1 _ _ b₂).1, fun u e => have ⟨_, _, _, z, _⟩ := rc u.1 u.2 e; (F.vers.1 _ _ z).1⟩]
      exact ver b₂ b₃
    · obtain ⟨q, x⟩ := q
      rcases q with @⟨_, _, _, _, _, _, i, _⟩ | _
      swap; · nofun
      intro _ y _ _ e
      have e := (Job.check.inj e).2.1
      rcases i with _ | i
      · cases e
      obtain ⟨b₁, b₂, -⟩ := x.1 i rfl
      simp only [start, if_true]
      rw [shows_still (ad.trans b₂) (F.vers.1 _ _ b₁).1]
      exact ver b₁ e
    · rintro x y z nb ⟨i, e⟩
      refine ⟨i, e.seen, .inr ⟨e.silent, ?_⟩⟩
      obtain ⟨q, ex⟩ := q
      rcases e.store with kp | ⟨n₁, n₂, _, f, _, b, e', pw, rfl, c₁, c₂, c₃, c₄, c₅, c₆⟩
      · by_cases dm : job.2.2.1 = .moves
        swap; · exact .inl ⟨kp, fun x => (dm x).elim⟩
        by_cases ps : ∃ u, x = .ok (.passed u)
        · obtain ⟨u, rfl⟩ := ps
          obtain ⟨rfl, d₁, d₂, d₃, d₅, _, i', _, _, _, _, _, rfl, d₄⟩ := e.passed u rfl (by rw [dm]; nofun)
          cases q
          obtain ⟨⟨v₁, v₂, v₅⟩, k', v₃, v₄⟩ := (⟨ex.1 _ rfl, ex.2 dm⟩ : _ ∧ _)
          exact .inr (.inl ⟨kp, dm, u, _, rfl, rfl, ⟨d₁, d₃, d₂, ⟨i', v₁, d₄⟩, v₅, d₅⟩, hk.2, ad.trans v₂,
            .inr (.inr ⟨k', (recent_iff o.sorted (ad.trans v₃)).2 v₄⟩)⟩)
        · refine .inl ⟨kp, fun _ => ⟨fun u x => ps ⟨u, x⟩, ?_⟩⟩
          rintro u _ _ rfl
          have := e.seen
          rw [dm] at this
          rcases x with _ | _ | _ | _ <;> simp [Next.seen, Move.seen] at this ps
      · cases q
        exact .inr (.inr ⟨n₁, n₂, f, b, e', pw, c₁, c₂, by rw [c₃]; exact Function.update_self .., c₄, c₅, c₆, ex.1, ex.2.1⟩)
end

def Rear.set (s : Rear K St) (d : Bytes) : Rear K St := { s with back.decoy := d, drawn := true }

/-- The accounts and their web server against the layer. -/
def Whole (x : (ℕ → Acct St) × Shared K) (y : (ℕ → Book × Bytes × Option Bytes) × Table) (s : Rear K St) : Prop :=
  (∃ V, Farm V x.1 (fun n => (y.1 n).2.2) y.2 s) ∧
  (∀ n, (y.1 n).1 = (x.1 n).book ∧ ((x.1 n).book.notes.named → (y.1 n).2.1 = (x.1 n).name)) ∧
  (x.2.keys = s.back.shop.keys ∧ x.2.names = y.2.names ∧ x.2.count = y.2.count ∧
    x.2.decoy = if s.drawn then some s.back.decoy else none) ∧ ∃ d, Global y.2 (s.set d) ∧ (s.drawn → d = s.back.decoy)

theorem Whole.draw (hs : Still h) {x y} (W : Whole x y s) {α β} {f : Bytes → Hon K St SK α} {f' : Rear K St → Hon K St SK (β × Rear K St)} {Φ}
    (k : ∀ s' : Rear K St, Whole (x.1, { x.2 with decoy := some s'.back.decoy }) y s' → Global y.2 s' →
      Cp h shape (f s'.back.decoy) (f' s') Φ) :
    Cp h shape (x.2.decoy.elim (Comp.ask (R := Call.Ans) (.rand 32)) pure >>= f) (s.draw >>= f') Φ := by
  obtain ⟨⟨V, F⟩, b, sh, d, G, e⟩ := W
  have W d' (l : d'.length = 32) : Whole (x.1, { x.2 with decoy := some d' }) y (s.set d') ∧ Global y.2 (s.set d') :=
    have G' : Global y.2 (s.set d') := { G with drawn := ⟨rfl, l⟩ }
    ⟨⟨⟨V, F.still (s' := s.set d') ⟨List.prefix_rfl, List.prefix_rfl, fun _ _ _ e => e, fun _ _ e => e,
      List.prefix_rfl, List.prefix_rfl, fun _ _ e => e⟩ rfl rfl le_rfl⟩, b,
      ⟨sh.1, sh.2.1, sh.2.2.1, rfl⟩, d', G', fun _ => rfl⟩, G'⟩
  rw [sh.2.2.2, Rear.draw]
  split
  · rename_i dr
    obtain rfl := e dr
    have := W s.back.decoy G.drawn.2
    rw [show s.set s.back.decoy = s by cases s; cases dr; rfl] at this
    exact k s this.1 this.2
  · rw [bind_map_left]
    refine Cp.both (P := (·.length = 32)) (fun t o ho => ?_) fun d' l => k (s.set d') (W d' l).1 (W d' l).2
    simp only [Option.elim, run_ask, hs.rand, PMF.mem_support_map_iff] at ho
    obtain ⟨_, a, rfl⟩ := ho
    exact mem_bytes.1 a

theorem step_plain {q} (e : q = .draw ∨ ∃ a b, q = .call (.load a b)) :
    Rear.step (SK := SK) shape false q s = s.draw >>= Rear.act shape false q := by
  rcases e with rfl | ⟨_, _, rfl⟩ <;> exact id_map _

theorem Cp.good {α β} {c : Hon K St SK α} {c' : Comp More More.Ans β} {Φ}
    (x : ¬ s.bad shape → Cp h shape c (c'.sim (Rear.step shape false) s) Φ) : Cp h shape c (c'.sim (Rear.step shape false) s) Φ := by
  by_cases n : s.bad shape
  · exact fun t => Lift.of_forall fun _ _ u hu => .inl (bad_sim _ _ n _ u hu)
  · exact x n

theorem step_Cp (hs : Still h) {x y} (W : Whole x y s) {n i} (ad : leakage.admits m i ((x.1 n).book.shows m)) :
    Cp h shape (step shape i (x.1 n) x.2)
      ((stepL ⟨some (y.1 n).2.1, (x.1 n).book.read, (y.1 n).2.2⟩ ((x.1 n).book.shows m) i y.2).sim (Rear.step shape false) s)
      fun o o' => o.1 = o'.1.1 ∧ Whole (Function.update x.1 n o.2.1, o.2.2) (Function.update y.1 n (abstract.put m o'.1.2.1 (x.1 n).book,
        (match i.2.2.2 with | .named a => if (x.1 n).book.notes.named then (y.1 n).2.1 else a | _ => (y.1 n).2.1),
        o'.1.2.2.1.or (y.1 n).2.2), o'.1.2.2.2) o'.2 := by
  obtain ⟨c, d, k, e⟩ := i
  obtain ⟨A, sh⟩ := x
  obtain ⟨X, t⟩ := y
  rw [step_body, stepL_body, sim_bind, sim_ask]
  rw [step_plain (.inl rfl), bind_assoc]
  simp only [Rear.act, pure_bind]
  refine W.draw hs fun s W G => Cp.good fun nb => ?_
  obtain ⟨⟨V, F⟩, b, hh, -⟩ := W
  dsimp only at F b hh G ad ⊢
  have fin {o o'} (a : After V s m t (A n) (X n).2.2 o o') {nm} (e : o.2.1.book.notes.named → nm = o.2.1.name) :
      o.1 = o'.1.1 ∧ Whole (Function.update A n o.2.1, o.2.2)
        (Function.update X n (abstract.put m o'.1.2.1 (A n).book, nm, o'.1.2.2.1.or (X n).2.2), o'.1.2.2.2) o'.2 := by
    obtain ⟨a₁, a₂, a₃, a₄, V', a₅⟩ := a
    refine ⟨a₁, ⟨V', ?_⟩, fun k => ?_, ⟨a₄.1, a₄.2.1, a₄.2.2.1, by rw [if_pos a₃.drawn.1]; exact a₄.2.2.2⟩,
      _, { a₃ with drawn := ⟨rfl, a₃.drawn.2⟩ }, fun _ => rfl⟩
    · exact cast (congrArg (Farm V' _ · _ _) (Function.comp_update (fun x : Book × Bytes × Option Bytes => x.2.2) X n _).symm)
        (F.update a₅)
    · by_cases q : k = n
      · subst q; simp only [Function.update_self]; exact ⟨a₂.symm, e⟩
      · simp only [Function.update_of_ne q]; exact b k
  rw [hh.2.2.1]
  split
  · refine .pure (fin (o := (none, A n, ⟨some s.back.decoy, sh.keys, sh.names, t.count⟩)) (o' := ((none, [], none, t), s)) ⟨rfl, (put_eq (u := []) nofun).symm, G,
      ⟨hh.1, hh.2.1, rfl, rfl⟩, V, F.one n, ⟨none, .refl .., nofun⟩, fun _ _ => id, F.vers, fun _ _ => ⟨rfl, rfl⟩,
      ⟨List.prefix_rfl, fun _ => id, le_rfl⟩, fun _ _ => rfl, fun _ => .inl, fun x => .inl ⟨x, rfl⟩, fun x => ⟨x, rfl, fun _ => id⟩,
      ⟨0, fun _ _ _ => .inl⟩, fun _ => .inl⟩ fun x => ?_)
    cases e <;> simp only [x, if_true] <;> exact (b n).2 x
  rename_i lt
  have hk : t.count ≤ k ∧ m.since ≤ k := ⟨not_lt.1 lt, ad.1⟩
  have h₁ : Sh { sh with decoy := some s.back.decoy, count := k + 1 } { t with count := k + 1 } s := ⟨hh.1, hh.2.1, rfl, rfl⟩
  rw [show ((A n).book.shows m).notes.named = (A n).book.notes.named from rfl]
  rcases nm : (A n).book.notes.named with _ | _
  · have idle {a} := fin (nm := a) (F.idle G hk h₁) fun x => nomatch nm.symm.trans x
    cases e <;> simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false] <;> try exact .pure idle
    rename_i a
    rw [hh.2.1] at idle ⊢
    split
    · exact .pure idle
    rename_i fr
    have o := F.one n
    have L := o.blank nm
    have N : (noteR k { A n with name := a } [.named]).book.notes = { named := true } := by simp [noteR, Book.notes, L, Notes.add]
    have N₀ : (A n).book.notes = {} := by simp [Book.notes, L]
    have no g : ¬ (noteR k { A n with name := a } [.named]).book.owns g := by simp [noteR, Book.owns, L]
    refine .pure (fin (F.quiet G hk (es := [.named]) (names := a :: t.names) (a' := noteR k { A n with name := a } [.named])
      (sh := ⟨some s.back.decoy, sh.keys, a :: t.names, k + 1⟩) ⟨hh.1, rfl, rfl, rfl⟩ ?_ (List.subset_cons_self ..) rfl
      (by rintro _ (_ | ⟨_, ⟨⟩⟩); exact hk.2) (fun _ => .inr fun x => fr (.inl x)) fun x => nomatch nm.symm.trans x) fun _ => rfl)
    have rn : (A n).renewal = none := by have := o.next; rw [N₀] at this; simpa using this
    refine ⟨by simp [noteR, L], by have := F.two; have := hk.1; simp [noteR, L]; omega,
      fun _ => ⟨.head _, not_le.1 fun x => fr (.inr x)⟩, by rw [N]; nofun, fun _ => o.empty (by rw [N₀]), by rw [N]; nofun,
      by rw [N]; exact congrArg Option.isSome rn, fun x y => (nomatch rn.symm.trans y), by rw [N]; exact ⟨nofun, fun _ => nofun⟩,
      fun g x => (no g x).elim, fun g _ => o.idle g (by simp [Book.owns, L])⟩
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
    rw [(b n).2 nm]
    refine (F.body G hk nm hs h₁ nb ad.2).mono fun o o' _ a => fin a fun _ => ?_
    obtain ⟨-, -, -, -, _, a⟩ := a
    cases e <;> exact (a.keeps nm).2.1.symm

variable {Leak : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak) (hard) (shape : Bytes → Option Shape)

/-- The accounts of a web server that draws its secret also when it loads a key. -/
noncomputable def eager : Clients leakage := { clients shape with
  ask := fun x (s : Shared _) => s.decoy.elim (Comp.ask (R := Call.Ans) (.rand 32)) pure >>= fun d =>
    (clients shape).ask x { s with decoy := some d } }

theorem eager_close (N : M.Slices) (A : Adv M Leak _ _ Bool) :
    adv ((eager shape).game.play S hard A) ((mild shape false).play S hard (layer.adv A)) ≤
    (mildSlip shape false).play S hard (layer.adv A) true := by
  refine close_bad S hard shape N layer (g := (eager shape).game) Whole rfl
    ⟨⟨_, .init⟩, fun _ => ⟨rfl, nofun⟩, ⟨rfl, rfl, rfl, rfl⟩, List.replicate 32 0, ⟨rfl, ⟨rfl, rfl⟩, .nil, ⟨rfl, rfl⟩, nofun, rfl, nofun⟩, nofun⟩
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ A
  rintro O (⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨A, sh⟩ ⟨X, t⟩ s W <;>
    change ℕ → Acct S.St at A <;> change Shared S.CK at sh <;> have b := W.2.1 <;> dsimp only at b
  · have k := fun ad => step_Cp (h := fun q l => (world S hard q l).eval O) (shape := shape) (m := m) (still S hard O) W (n := n) (i := i) ad
    have e := (b n).1
    dsimp only [Clients.game, layer, eager, clients] at k ⊢
    rw [e]
    split
    · rw [sim_map]
      exact (k ‹_›).map (fun _ _ _ y => ⟨congrArg some y.1, y.2⟩) fun _ => rfl
    · exact .pure ⟨rfl, W⟩
  · obtain ⟨⟨V, F⟩, -, r⟩ := W
    refine .pure ⟨rfl, ⟨V, cast (congrArg (Farm V _ · _ _) ?_) (F.tell n u)⟩, fun k => ?_, r⟩
    · funext k
      by_cases q : k = n
      · subst q; simp
      · simp [q]
    · by_cases q : k = n
      · subst q; dsimp only; erw [Function.update_self, Function.update_self]; exact ⟨by rw [(b k).1]; rfl, (b k).2⟩
      · dsimp only; erw [Function.update_of_ne q, Function.update_of_ne q]; exact b k
  · simp only [Clients.game, layer, eager, clients, loadL, sim_map, sim_ask, Functor.map_map, map_bind]
    rw [step_plain (.inr ⟨_, _, rfl⟩), map_bind]
    refine W.draw (still S hard O) fun s W G => ?_
    obtain ⟨⟨V, F⟩, -, hh, -⟩ := W
    simp only [Rear.act, Back.step, Shop.step, Functor.map_map]
    refine Cp.same (Sure.triv _) fun k _ => ?_
    have L : Later none s { s with back.shop.keys := s.back.shop.keys ++ k.toList.map (x.2, ·) } :=
      ⟨List.prefix_rfl, List.prefix_rfl, fun _ _ _ e => e, fun _ _ e => e, List.prefix_rfl, List.prefix_rfl, fun _ _ e => e⟩
    cases k
    · exact ⟨rfl, ⟨V, F.still L rfl rfl le_rfl⟩, b, ⟨congrArg (· ++ _) hh.1, hh.2⟩, _,
        { G with keys := by simpa [Rear.set] using G.keys, drawn := ⟨rfl, G.drawn.2⟩ }, fun _ => rfl⟩
    · exact ⟨rfl, ⟨V, F.still L rfl rfl le_rfl⟩, b, ⟨congrArg (· ++ _) hh.1, hh.2⟩, _,
        { G with keys := by simpa [Rear.set] using G.keys, drawn := ⟨rfl, G.drawn.2⟩ }, fun _ => rfl⟩
  · exact .pure ⟨by show Book.shows _ _ = Book.shows _ _; rw [(b n).1], W⟩

theorem lazy {Q Q' σ σ₀ τ α δ : Type} {R : Q → Type} {R' : Q' → Type} {H : ∀ q, σ → Comp Q' R' (R q × σ)} {W : Option δ → σ₀ → σ}
    {p : PMF δ} (h : ∀ q s, H q (W none s) = (Comp.coin p >>= fun d => H q (W (some d) s)) ∨
      ∃ c : Comp Q' R' (R q × σ₀), ∀ o, H q (W o s) = Prod.map id (W o) <$> c) (k : ∀ q, τ → PMF (R' q × τ))
    (A : Comp Q R α) (s t) : (Prod.fst <$> A.sim H (W none s)).run k t = p.bind fun d => (Prod.fst <$> A.sim H (W (some d) s)).run k t := by
  induction A generalizing s t with
  | pure a => exact (PMF.bind_const ..).symm
  | sample u f ih =>
    show u.bind _ = p.bind fun d => u.bind _
    rw [PMF.bind_comm]; exact congrArg _ (funext fun b => ih b s t)
  | query q f ih =>
    simp only [sim_query, map_bind]
    rcases h q s with e | ⟨c, e⟩
    · rw [e, bind_assoc]; rfl
    · simp only [e, bind_map_left, run_bind]
      rw [PMF.bind_comm]; exact congrArg _ (funext fun o => ih _ _ _)

theorem step_drawn {K St SK} (i) (a : Acct St) (s : Shared K) : (step (SK := SK) shape i a s).All (·.2.2.decoy ≠ none) := by
  obtain ⟨c, d, k, e⟩ := i
  rw [step_body]
  refine (Comp.All.triv _).bind fun y _ => ?_
  have r {s : Shared K} (x : s.decoy ≠ none) {a g r door v p} : (runR (SK := SK) c d k y s a g r door v p : Hon K St SK _).All (·.2.2.decoy ≠ none) := by
    refine (Comp.All.triv _).bind fun w _ => ?_
    cases w
    exacts [.pure _ x, .map (.of_forall _ fun _ => x)]
  have el {β γ} {o : Option β} {x : Hon K St SK γ} {f P} (p : x.All P) (q : ∀ b, (f b).All P) : (o.elim x f).All P := by
    cases o; exacts [p, q _]
  dsimp only
  split
  · exact .pure _ nofun
  split
  · split
    · split <;> exact .pure _ nofun
    · exact .pure _ nofun
  cases e <;> simp only [bodyR, testR]
  case enrol | answer => exact el (.pure _ nofun) fun _ => r (Option.some_ne_none _)
  case renew => exact el (.pure _ nofun) fun _ => el (.pure _ nofun) fun _ => r (Option.some_ne_none _)
  case check => exact el (.pure _ nofun) fun _ => by split <;> exact r (Option.some_ne_none _)
  case change => exact el (.pure _ nofun) fun _ => el (.pure _ nofun) fun _ => by split <;> exact r (Option.some_ne_none _)
  all_goals exact .pure _ nofun

theorem eager_eq (A : Adv M Leak _ _ Bool) : (clients shape).game.play S hard A = (eager shape).game.play S hard A := by
  let W (o : Option Bytes) (s : ((ℕ → Acct S.St) × Shared S.CK) × List Leak) : ((ℕ → Acct S.St) × Shared S.CK) × List Leak :=
    ((s.1.1, { s.1.2 with decoy := o }), s.2)
  let g : ∀ q, ((ℕ → Acct S.St) × Shared S.CK) × List Leak → M.Prog (SumR (SumR M.RE H) (SumR (Obs.Ans leakage) fun _ => List Leak) q ×
      ((ℕ → Acct S.St) × Shared S.CK) × List Leak) := (clients shape).game.handle (M := M) S hard
  let g' : ∀ q, ((ℕ → Acct S.St) × Shared S.CK) × List Leak → M.Prog (SumR (SumR M.RE H) (SumR (Obs.Ans leakage) fun _ => List Leak) q ×
      ((ℕ → Acct S.St) × Shared S.CK) × List Leak) := (eager shape).game.handle (M := M) S hard
  have same q s (x : s.1.2.decoy ≠ none) : g' q s = g q s := by
    obtain ⟨⟨a, ⟨_ | d, _⟩⟩, l⟩ := s
    · exact (x rfl).elim
    rcases q with _ | (_ | _ | _ | _) | _ <;> rfl
  have draw {β} (f : Bytes → Hon S.CK S.St S.SK β) (l) {γ} (u : β × List Leak → γ) :
      hon (M := M) (u <$> (Comp.ask (R := Call.Ans) (.rand 32) >>= f).sim (world S hard) l) =
        Comp.coin (bytes 32) >>= fun d => hon (u <$> (f d).sim (world S hard) l) := rfl
  have a q s : (g q (W none s) = Comp.coin (bytes 32) >>= fun d => g q (W (some d) s)) ∨
      ∃ c : M.Prog _, ∀ o, g q (W o s) = Prod.map id (W o) <$> c := by
    rcases q with q | (⟨n, m, c, d, k, e⟩ | _ | x | _) | q
    · exact .inr ⟨(·, s) <$> Comp.ask q, fun _ => rfl⟩
    · by_cases ad : leakage.admits m (c, d, k, e) ((s.1.1 n).book.shows m)
      · left
        simp only [g, W, Game.handle, Clients.game, clients, if_pos ad, step_body, Option.elim, map_bind, pure_bind]
        exact draw ..
      · exact .inr ⟨pure (none, s), fun _ => by simp only [g, W, Game.handle, Clients.game, clients, if_neg ad]; rfl⟩
    · exact .inr ⟨g _ s, fun _ => rfl⟩
    · refine .inr ⟨g _ s, fun _ => ?_⟩
      simp only [g, W, Game.handle, Clients.game, clients, hon, sim_map, subst_map, Functor.map_map]; rfl
    · exact .inr ⟨g _ s, fun _ => rfl⟩
    · exact .inr ⟨g _ s, fun _ => rfl⟩
  have a' q s : (g' q (W none s) = Comp.coin (bytes 32) >>= fun d => g' q (W (some d) s)) ∨
      ∃ c : M.Prog _, ∀ o, g' q (W o s) = Prod.map id (W o) <$> c := by
    have b := a q s
    rcases q with q | (q | q | x | q) | q
    case ask =>
      left
      simp only [g', W, Game.handle, Clients.game, eager, Option.elim, map_bind, pure_bind]
      exact draw ..
    all_goals exact b
  have keep q s (x : s.1.2.decoy ≠ none) : (g q s).All (·.2.1.2.decoy ≠ none) := by
    have all {β} {c : Hon S.CK S.St S.SK β} {P} (y : c.All P) (l) : (c.sim (world S hard) l).All (P ·.1) := by
      induction y generalizing l with
      | pure a h => exact .pure _ h
      | query q _ _ ih => exact (Comp.All.triv (world S hard q l)).bind fun o _ => ih _ _
      | sample p _ _ ih => exact .sample p _ fun b e => ih b e l
    have via {β} {c : Hon S.CK S.St S.SK (β × (ℕ → Acct S.St) × Shared S.CK)} (y : c.All (·.2.2.decoy ≠ none)) :
        (hon (M := M) ((fun o => (o.1.1, o.1.2, o.2)) <$> c.sim (world S hard) s.2)).All (·.2.1.2.decoy ≠ none) := by
      refine Comp.All.subst (Comp.All.map ?_) _
      exact all y _
    rcases q with q | (_ | _ | _ | _) | q
    · exact .map (.of_forall _ fun _ => x)
    · refine via ?_
      simp only [Clients.game]
      split
      exacts [.map (step_drawn ..), .pure _ x]
    · exact .pure _ x
    · refine via ?_
      simp only [Clients.game, clients, Functor.map_map]
      exact .map (.of_forall _ fun _ => x)
    · exact .pure _ x
    · exact .pure _ x
  have eq {k : ∀ q, M.σ → PMF (SumR M.RE H q × M.σ)} (A : Adv M Leak _ _ Bool) s (x : s.1.2.decoy ≠ none) (t) :
      (Prod.fst <$> A.sim g' s).run k t = (Prod.fst <$> A.sim g s).run k t := by
    induction A generalizing s t with
    | pure => rfl
    | sample u f ih => exact congrArg u.bind (funext fun b => ih b s x t)
    | query q f ih =>
      rw [sim_query, sim_query, same q s x]
      erw [map_bind, map_bind, run_bind, run_bind]
      exact bind_congr_support _ fun o ho => ih _ _ ((keep q s x).run k t o ho) _
  rw [Game.play_eq, Game.play_eq]
  refine congrArg M.init.bind (funext fun t => congrArg _ ?_)
  exact (lazy a _ A ((fun _ => {}, {}), []) t).trans
    ((congrArg _ (funext fun d => (eq A _ (Option.some_ne_none _) t).symm)).trans (lazy a' _ A ((fun _ => {}, {}), []) t).symm)

theorem real_close (N : M.Slices) (A : Adv M Leak _ _ Bool) :
    adv ((clients shape).game.play S hard A) ((mild shape false).play S hard (layer.adv A)) ≤
    (mildSlip shape false).play S hard (layer.adv A) true := eager_eq S hard shape A ▸ eager_close S hard shape N A

end Sylvanite.Pw.Account
