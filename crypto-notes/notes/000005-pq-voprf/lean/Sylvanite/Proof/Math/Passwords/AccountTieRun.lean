import Sylvanite.Proof.Math.Passwords.AccountTieFarm
import Sylvanite.Proof.Math.Passwords.AccountTieBegin
import Sylvanite.Proof.Math.Passwords.AccountTieClose
/-! The part of a step that runs the machine. -/
namespace Sylvanite.Pw.Account
open Final Harden Web
open Sylvanite.Comp hiding pure

variable {K St SK τ : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} {shape : Bytes → Option Shape}
  {s : Rear K St} {V : ℕ → Option ℕ} {t t₁ : Table} {a a₁ : Acct St} {kept : Option Bytes} {m : Mode} {k : ℕ} {es : List Entry}
  {j : Option ℕ} {U : List Two}

def noteR (k : ℕ) (a : Acct St) (l : List Entry) : Acct St := { a with book.log := l.map (k, ·) ++ a.book.log }

def runR (c : Cfg) (d : Desk) (k : ℕ) (decoy : Bytes) (s : Shared K) (a : Acct St) (g : ℕ) (r : Ref) (door : Door) (v : ℕ)
    (p : Web K → Act K St SK (Next St)) : Hon K St SK (Out × Acct St × Shared K) := do
  let .ok w ← ({ c with decoy }.web s.keys).run | pure (none, a, s)
  (fun o => (some (Next.seen door o.1, o.2.written, o.2.stored), match o.1 with
    | .ok (.send _ j) => { a with jobs := Function.update a.jobs g (a.jobs g ++ [some (j, r, door, v)]) }
    | .ok (.passed x) => if door = .moves then noteR k { a with renewal := some x } [.pass v r x.handle.isSome] else a
    | _ => if o.2.stored then noteR k { a with record := o.2.records a.name } [.store g] else a, s)) <$>
    (p w).run { d with records := fun x => if x = a.name then a.record else none, written := [], stored := false }

def runL (c : Cfg) (d : Desk) (k : ℕ) (es : List Entry) (t : Table) (g : ℕ) (r : Ref) (door : Door) (v : ℕ)
    (p : List Bytes → Lay Move) : Comp More More.Ans (Out × List (ℕ × Entry) × Option Bytes × Table) :=
  (t.keys[c.key]?.filter fun _ => c.stretch.ok).elim (pure (none, es.map (k, ·), none, t)) fun key =>
    (fun o => (some (Move.seen door o.1, o.2.1.written, o.2.1.stored), match o.1 with
      | .ok (.send _ w) => (es.map (k, ·), none, { o.2.2 with jobs := Function.update o.2.2.jobs g (o.2.2.jobs g ++ [some w]) })
      | .ok (.passed x mv j) => if door = .moves then ((Entry.pass v r mv :: es).map (k, ·), some x,
          if mv then { o.2.2 with due := Function.update o.2.2.due v j } else o.2.2) else (es.map (k, ·), none, o.2.2)
      | _ => (((if o.2.1.stored then [Entry.store g] else []) ++ es).map (k, ·), none, o.2.2))) <$>
      (p (key :: c.older.filterMap (t.keys[·]?))).run ({ d with written := [], stored := false }, t)

theorem built (g : Global t s) (c : Cfg) :
    match t.keys[c.key]?.filter fun _ => c.stretch.ok with
    | none => ∃ e, ({ c with decoy := s.back.decoy }.web s.back.shop.keys : Party K St SK _).run = pure (.error e)
    | some k => ∃ w, ({ c with decoy := s.back.decoy }.web s.back.shop.keys : Party K St SK _).run = pure (.ok w) ∧
        Built c (k :: c.older.filterMap (t.keys[·]?)) w s := by
  have l := g.drawn.2
  by_cases o : c.stretch.ok
  swap
  · have : (t.keys[c.key]?.filter fun _ => c.stretch.ok) = none := by simp [o]
    rw [this]; exact ⟨.malformed, by simp [Cfg.web, check, o]⟩
  rw [g.keys, List.getElem?_map]
  rcases e : s.back.shop.keys[c.key]? with _ | k
  · exact ⟨.unknownKey, by simp [Cfg.web, check, o, l, e, need]⟩
  simp only [Option.map_some, Option.filter, o, if_true]
  refine ⟨⟨c.tenant, k, c.older.filterMap (s.back.shop.keys[·]?), c.stretch, s.back.decoy⟩, by simp [Cfg.web, check, o, l, e, need],
    rfl, @fun _ _ => by simp only [Cfg.web, check, o, l, e, need, and_self, decide_true, if_true, pure_bind], ?_, rfl, o⟩
  simp [List.map_filterMap]

def Sh (x : Shared K) (t : Table) (s : Rear K St) : Prop :=
  x.keys = s.back.shop.keys ∧ x.names = t.names ∧ x.count = t.count ∧ x.decoy = some s.back.decoy

/-- The account and the table after the entries `es` and the closing of call `j`, before the machine runs. -/
structure Pre (V : ℕ → Option ℕ) (s : Rear K St) (m : Mode) (t : Table) (a : Acct St) (k : ℕ) (es : List Entry) (j : Option ℕ)
    (U : List Two) (t₁ : Table) (a₁ : Acct St) (kept : Option Bytes) : Prop where
  one : One V t₁ s a₁ kept
  glob : Global t s
  vers : Vers V t.count s
  late : 2 ≤ k ∧ t.count ≤ k ∧ m.since ≤ k
  book : a₁.book = (noteR k a es).book ∧ a₁.name = a.name
  fits : ∀ e ∈ es, m.fits (m.offered (a.book.shows m).recent a.book.notes.next) (k, e)
  table : t₁ = { t with count := k + 1, jobs := t₁.jobs }
  jobs : ∀ g, (t₁.jobs g).length = (t.jobs g).length ∧ (¬ a.book.owns g → t₁.jobs g = t.jobs g) ∧
    ∀ (x : ℕ) w, (t₁.jobs g)[x]? = some (some w) → (t.jobs g)[x]? = some (some w) ∧ (a₁.book.owns g → some w.j ≠ j)
  close : ∀ n ∈ j, ∃ (g x : ℕ) (w : Wait), a.book.owns g ∧ (t.jobs g)[x]? = some (some w) ∧ w.j = n
  named : a.book.notes.named ∧ a₁.book.notes.named ∧ ∀ g, a.book.notes.unknown = some g → a₁.book.notes.unknown = some g
  unknown : s.back.unknown ⊆ U ∧ ∀ u ∈ U, u ∈ s.back.unknown ∨ ∃ g, u = (a.name, len64 g) ∧ a₁.book.notes.unknown = some g

def After (V : ℕ → Option ℕ) (s : Rear K St) (m : Mode) (t : Table) (a : Acct St) (kept : Option Bytes)
    (o : Out × Acct St × Shared K) (o' : (Out × List (ℕ × Entry) × Option Bytes × Table) × Rear K St) : Prop :=
  o.1 = o'.1.1 ∧ o.2.1.book = abstract.put m o'.1.2.1 a.book ∧ Global o'.1.2.2.2 o'.2 ∧ Sh o.2.2 o'.1.2.2.2 o'.2 ∧
    ∃ V', Step V t s a V' o'.1.2.2.2 o'.2 o.2.1 (o'.1.2.2.1.or kept)

/-- The results of the machine and of the layer. -/
def Res (V : ℕ → Option ℕ) (m : Mode) (a a₁ : Acct St) (k g : ℕ) (r : Ref) (door : Door) (v : ℕ) (z₀ : Both K St)
    (x : Except Why (Next St)) (y : Except Why Move) (z : Both K St) : Prop :=
  Next.seen door x = Move.seen door y ∧
  (z₀.Kept z ∧ (∃ q job w, x = .ok (.send q job) ∧ y = .ok (.send q w) ∧ Due V z.s a₁ g (job, r, door, v) w ∧
      z₀.s.back.jobs.length ≤ w.j) ∨
    ((∀ q w, x ≠ .ok (.send q w)) ∧ ∀ q w, y ≠ .ok (.send q w)) ∧
    (z₀.Kept z ∧ (door = .moves → (∀ n, x ≠ .ok (.passed n)) ∧ ∀ n mv i, y ≠ .ok (.passed n mv i)) ∨
    z₀.Kept z ∧ door = .moves ∧ (∃ n i, x = .ok (.passed n) ∧ y = .ok (.passed n.secret n.handle.isSome i) ∧
      (n.account = a₁.name ∧ n.secret.length = 32 ∧ a₁.book.read r = some n.pw ∧ Ver V z₀.s v n.old ∧
        (∃ e, (v, e) ∈ a.book.log) ∧ (n.handle.isSome → Movable z.s a₁.name i n)) ∧
      m.fits (m.offered (a.book.shows m).recent a.book.notes.next) (k, .pass v r n.handle.isSome)) ∨
    (∀ n, x ≠ .ok (.passed n)) ∧ (∀ n mv i, y ≠ .ok (.passed n mv i)) ∧ ∃ f b e pw, a₁.book.read f.pw = some pw ∧ z.d.stored ∧
      z.d.records a₁.name = some b ∧ z.l.2.cur = Function.update z₀.l.2.cur g (some z₀.s.back.stored.length) ∧
      z.s.back.stored = z₀.s.back.stored ++ [(b, (a₁.name, e), (pw, [1]))] ∧ z.l.2.stored = z₀.l.2.stored ++ [f] ∧
      (g, .era) ∈ a₁.book.log ∧ a₁.book.offers g f.pw))

def start (d : Desk) (a₁ : Acct St) (t₁ : Table) (s : Rear K St) : Both K St :=
  ⟨{ d with records := fun x => if x = a₁.name then a₁.record else none, written := [], stored := false },
    ({ d with written := [], stored := false }, t₁), s⟩

namespace Pre
variable (p : Pre V s m t a k es j U t₁ a₁ kept)
include p

theorem global : Global t₁ s := by rw [p.table]; exact { p.glob with }
theorem count : t₁.count = k + 1 := by rw [p.table]
theorem inv (d) : Inv j U (start d a₁ t₁ s) (start d a₁ t₁ s) :=
  ⟨rfl, p.global, ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl, fun _ _ _ e => e, fun _ _ e => e,
    List.prefix_rfl, List.prefix_rfl, fun _ _ e => e⟩, p.unknown.1, ⟨rfl, rfl, rfl, rfl⟩, List.prefix_rfl⟩

/-- The step as a whole, from what the run left of the account and the table. -/
theorem after {V' t' s' a' kept' out out' new} {sh : Shared K} {g} (e : out = out') (hs : Sh sh t₁ s) (gr : Grows j s s') (gl : Global t' s')
    (un : s'.back.unknown ⊆ U) (one : One V' t' s' a' (kept'.or kept)) (more : ∀ v i, V v = some i → V' v = some i)
    (vers : Vers V' (k + 1) s') (book : a'.book = (noteR k a₁ new).book ∧ a'.name = a₁.name)
    (fits : ∀ e ∈ new, m.fits (m.offered (a.book.shows m).recent a.book.notes.next) (k, e))
    (keeps : a'.book.notes.named ∧ a'.book.notes.unknown = a₁.book.notes.unknown) (own : a₁.book.owns g)
    (tb : t'.names = t₁.names ∧ t'.count = t₁.count ∧ t₁.stored <+: t'.stored ∧ ∀ g' ≠ g, t'.cur g' = t₁.cur g' ∧ t'.jobs g' = t₁.jobs g')
    (jb : ∀ (x : ℕ) (w : Wait), (t'.jobs g)[x]? = some (some w) →
      (t₁.jobs g)[x]? = some (some w) ∨ x = (t₁.jobs g).length ∧ s.back.jobs.length ≤ w.j)
    (du : ∀ v, (∀ e, (v, e) ∉ a.book.log) → t'.due v = t₁.due v) :
    After V s m t a kept (out, a', sh) ((out', (new ++ es).map (k, ·), kept', t'), s') := by
  have L : a'.book = { a.book with log := (new ++ es).map (k, ·) ++ a.book.log } := by
    rw [book.1, noteR, p.book.1]; simp [noteR]
  have sub : ∀ {g}, a₁.book.owns g → a'.book.owns g := fun x => by
    rw [book.1]; exact x.imp (List.mem_append_right _) (List.mem_append_right _)
  have sub₀ : ∀ {g}, a.book.owns g → a₁.book.owns g := fun x => by
    rw [p.book.1]; exact x.imp (List.mem_append_right _) (List.mem_append_right _)
  have T := p.table
  have c := p.count
  refine ⟨e, ?_, gl, ⟨hs.1.trans gr.keys.symm, hs.2.1.trans tb.1.symm, hs.2.2.1.trans tb.2.1.symm, gr.decoy ▸ hs.2.2.2⟩, V', one,
    ⟨j, gr.later, p.close⟩, more, by rwa [tb.2.1, c], fun g' x => ?_, ⟨?_, ?_, ?_⟩, fun v x => (du v x).trans (by rw [T]), fun x y => ?_,
    fun _ => .inl ⟨p.named.1, book.2.trans p.book.2⟩, fun _ => ⟨keeps.1, book.2.trans p.book.2, fun g x => keeps.2 ▸ p.named.2.2 g x⟩,
    ⟨g, fun g' x w y => ?_⟩, fun u x => ?_⟩
  · rw [put_eq, L]
    intro x y
    obtain ⟨x, z, rfl⟩ := List.mem_map.1 y
    exact (List.mem_append.1 z).elim (fits x) (p.fits x)
  · have := tb.2.2.2 g' (by rintro rfl; exact x (sub own))
    dsimp only
    rw [this.1, this.2, (p.jobs g').2.1 fun y => x (sub (sub₀ y))]
    exact ⟨by rw [T], rfl⟩
  · have := tb.2.2.1; rwa [T] at this
  · dsimp only; rw [tb.1, T]
  · dsimp only; have := p.late; omega
  · dsimp only at y; rw [L] at y
    refine (List.mem_append.1 y).symm.imp_right fun y => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 y; exact p.late.2.1
  · dsimp only at y
    by_cases q : g' = g
    · subst q
      exact (jb x w y).imp (fun y => ((p.jobs _).2.2 _ _ y).1) fun y => ⟨rfl, (p.jobs _).1 ▸ y.1, y.2⟩
    · rw [(tb.2.2.2 g' q).2] at y; exact .inl ((p.jobs _).2.2 _ _ y).1
  · exact (p.unknown.2 u (un x)).imp_right fun ⟨g, y, z⟩ => ⟨g, keeps.1, by rw [book.2, p.book.2]; exact y, keeps.2 ▸ z⟩

theorem run {c d g r door v} {sh : Shared K} (hs : Sh sh t₁ s) (own : a₁.book.owns g)
    {P : Web K → Act K St SK (Next St)} {X : List Bytes → Lay Move}
    (J : ∀ w refs, Built c refs w s → Jg h shape false (start d a₁ t₁ s) (P w) (X refs) fun x y z =>
      Inv j U (start d a₁ t₁ s) z ∧ Res V m a a₁ k g r door v (start d a₁ t₁ s) x y z) :
    Cp h shape (runR c d k s.back.decoy sh a₁ g r door v P) ((runL c d k es t₁ g r door v X).sim (Rear.step shape false) s)
      (After V s m t a kept) := by
  have v₀ : Vers V (k + 1) s := ⟨fun v i x => have := p.vers.1 v i x; ⟨this.1, by have := p.late; omega, this.2.2⟩, p.vers.2⟩
  have hk : 2 ≤ k ∧ t₁.count = k + 1 := ⟨p.late.1, p.count⟩
  unfold runR runL
  have := built (SK := SK) p.global c
  rw [hs.1]
  split at this <;> rename_i y <;> rw [y]
  · obtain ⟨_, z⟩ := this
    rw [z, pure_bind]
    exact .pure (p.after (new := []) (kept' := none) rfl hs (p.inv d).grows p.global p.unknown.1 p.one (fun _ _ => id) v₀ ⟨rfl, rfl⟩ nofun
      ⟨p.named.2.1, rfl⟩ own ⟨rfl, rfl, List.prefix_rfl, fun _ _ => ⟨rfl, rfl⟩⟩ (fun _ _ => .inl) fun _ _ => rfl)
  obtain ⟨w, z, bw⟩ := this
  rw [z, pure_bind]
  dsimp only [Option.elim]
  rw [sim_map]
  refine Cp.map (J w _ bw) (fun o o' n q => ?_) fun _ => rfl
  obtain ⟨I, sn, q⟩ := q n
  obtain ⟨x, d₁⟩ := o
  obtain ⟨⟨y, d₂, t'⟩, s'⟩ := o'
  have dk : d₂.written = d₁.written ∧ d₂.stored = d₁.stored := by have := I.desk; dsimp only [Both.desk] at this; rw [this]; exact ⟨rfl, rfl⟩
  have gr : Grows j s s' := I.grows
  have tb : t'.jobs = t₁.jobs ∧ t'.names = t₁.names ∧ t'.count = t₁.count := ⟨I.table.1, I.table.2.1, I.table.2.2.1⟩
  have du : t'.due = t₁.due := I.table.2.2.2
  have st : t₁.stored <+: t'.stored := I.stored
  have vs : Vers V (k + 1) s' := ⟨fun v i x => have := v₀.1 v i x; ⟨this.1, this.2.1, this.2.2.trans_le gr.stored.length_le⟩, v₀.2⟩
  have nj : ∀ g, a₁.book.owns g → ∀ y, some y ∈ t₁.jobs g → some y.j ≠ j := fun g o y x =>
    have ⟨_, x⟩ := List.getElem?_of_mem x; ((p.jobs g).2.2 _ _ x).2 o
  have kp (cu : t'.cur = t₁.cur) : One V t' s' a₁ kept :=
    p.one.grow gr.later (fun _ _ => id) nj (fun _ _ => by rw [cu, tb.1]; exact ⟨rfl, rfl⟩) st (by rw [tb.2.1]) tb.2.2.ge
      fun _ _ _ => congrFun du _
  have out : some (Next.seen door x, d₁.written, d₁.stored) = some (Move.seen door y, d₂.written, d₂.stored) := by
    rw [dk.1, dk.2]; exact congrArg (fun u => some (u, _)) sn
  have same (cu : t'.cur = t₁.cur) : t'.names = t₁.names ∧ t'.count = t₁.count ∧ t₁.stored <+: t'.stored ∧
      ∀ g' ≠ g, t'.cur g' = t₁.cur g' ∧ t'.jobs g' = t₁.jobs g' := ⟨tb.2.1, tb.2.2, st, fun _ _ => by rw [cu, tb.1]; exact ⟨rfl, rfl⟩⟩
  rcases q with ⟨⟨-, cu, -⟩, q, job, w, rfl, rfl, cl, le⟩ | ⟨ns, ⟨⟨-, cu, sd⟩, np⟩ | ⟨⟨-, cu, -⟩, rfl, nn, jj, rfl, rfl, ps, ft⟩ |
    ⟨n₁, n₂, f, b, e, pw, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩⟩ <;> dsimp only [start] at *
  · have o := kp cu
    refine p.after (new := []) (kept' := none) out hs gr { I.global with } I.unknown { o with jobs := fun g' x => ?_, idle := fun g' x => ?_ }
      (fun _ _ => id) vs ⟨rfl, rfl⟩ nofun ⟨p.named.2.1, rfl⟩ own
      ⟨tb.2.1, tb.2.2, st, fun g' x => ⟨by rw [cu], (Function.update_of_ne x ..).trans (by rw [tb.1])⟩⟩ (fun x u y => ?_)
      fun _ _ => congrFun du _
    · have tr {g l l'} (y : List.Forall₂ (Option.Rel (Due V s' a₁ g)) l l') {js} :
          List.Forall₂ (Option.Rel (Due V s' { a₁ with jobs := js } g)) l l' := y
      by_cases q : g' = g
      · subst q; simp only [Function.update_self]
        exact tr (List.rel_append (o.jobs _ x) (.cons (.some cl) .nil))
      · simp only [Function.update_of_ne q]; exact tr (o.jobs _ x)
    · exact (Function.update_of_ne (by rintro rfl; exact x own) ..).trans (o.idle _ x)
    · simp only [Function.update_self, tb.1] at y
      rcases lt_or_ge x (t₁.jobs g).length with l | l
      · rw [List.getElem?_append_left l] at y; exact .inl y
      · rw [List.getElem?_append_right l] at y
        have := (List.getElem?_eq_some_iff.1 y).1
        cases List.mem_singleton.1 (List.mem_of_getElem? y)
        exact .inr ⟨by simp at this; omega, le⟩
  · have := p.after (new := []) (kept' := none) out hs gr I.global I.unknown (kp cu) (fun _ _ => id) vs ⟨rfl, rfl⟩ nofun
      ⟨p.named.2.1, rfl⟩ own (same cu) (fun _ _ y => .inl (tb.1 ▸ y)) fun _ _ => congrFun du _
    have sd' : d₂.stored = false := dk.2.trans sd
    by_cases dm : door = .moves
    · have np := np dm
      rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;>
        first | exact absurd rfl (ns.1 _ _) | exact absurd rfl (ns.2 _ _) | exact absurd rfl (np.1 _) | exact absurd rfl (np.2 _ _ _) |
          simpa only [sd, sd', Bool.false_eq_true, if_false] using this
    · rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;>
        first | exact absurd rfl (ns.1 _ _) | exact absurd rfl (ns.2 _ _) |
          simpa only [sd, sd', dm, Bool.false_eq_true, if_false, List.nil_append] using this
  · obtain ⟨_, vl⟩ := ps.2.2.2.2.1
    have := p.after (new := [.pass v r nn.handle.isSome]) (kept' := some nn.secret)
      (t' := { t' with due := if nn.handle.isSome then Function.update t'.due v jj else t'.due }) out hs gr { I.global with } I.unknown
      ((kp cu).pass ⟨hk.1, tb.2.2.trans hk.2⟩ p.named.2.1 ⟨ps.1, ps.2.1, ps.2.2.1, ps.2.2.2.1.grow gr.later fun _ _ => id,
        ⟨_, by rw [p.book.1]; exact List.mem_append_right _ vl⟩, fun x => by
          rw [if_pos x, Function.update_self]; exact ps.2.2.2.2.2 x⟩)
      (fun _ _ => id) vs ⟨rfl, rfl⟩ (by rintro _ (_ | ⟨_, ⟨⟩⟩); exact ft) ⟨p.named.2.1, rfl⟩ own (same cu) (fun _ _ y => .inl (tb.1 ▸ y))
      fun u x => by
        dsimp only; split
        exacts [(Function.update_of_ne (by rintro rfl; exact x _ vl) ..).trans (congrFun du _), congrFun du _]
    revert this
    cases nn.handle.isSome <;> exact id
  · have nk v i (x : V v = some i) : v ≠ k := by have := (p.vers.1 v i x).2.1; have := p.late; omega
    have more v i (x : V v = some i) : Function.update V k (some s.back.stored.length) v = some i := by
      rwa [Function.update_of_ne (nk v i x)]
    have o : One (Function.update V k (some s.back.stored.length)) { t' with cur := t₁.cur } s' a₁ kept :=
      p.one.grow gr.later more nj (fun _ _ => by rw [tb.1]; exact ⟨rfl, rfl⟩) st (by rw [tb.2.1]) tb.2.2.ge
      fun _ _ _ => congrFun du _
    have ln : t₁.stored.length = s.back.stored.length := p.global.stored.length_eq
    have o' : One (Function.update V k (some s.back.stored.length)) t' s'
        (Acct.mark { a₁ with record := d₁.records a₁.name } (k, .store g)) kept :=
      o.store (cur := t'.cur) ⟨hk.1, tb.2.2.trans hk.2⟩ p.named.2.1 ⟨by have := (p.one.stamps _ b₇).2; have := hk.2; dsimp only at *; omega, b₇, _, b, e, pw, f,
        Function.update_self .., by rw [b₄]; exact Function.update_self .., b₃, by simp [b₅], by simp [b₆, ← ln], b₁, b₈⟩
    have := p.after (new := [.store g]) (kept' := none) out hs gr I.global I.unknown o' more ?_ ⟨rfl, rfl⟩
      (by rintro _ (_ | ⟨_, ⟨⟩⟩); exact p.late.2.2) ⟨p.named.2.1, rfl⟩ own
      ⟨tb.2.1, tb.2.2, st, fun _ x => by rw [b₄, tb.1]; exact ⟨Function.update_of_ne x .., rfl⟩⟩ (fun _ _ y => .inl (tb.1 ▸ y))
      fun _ _ => congrFun du _
    · have sd' : d₂.stored = true := dk.2.trans b₂
      rcases x with _ | _ | _ | _ <;> rcases y with _ | _ | _ | _ <;>
        first | exact absurd rfl (ns.1 _ _) | exact absurd rfl (ns.2 _ _) | exact absurd rfl (n₁ _) | exact absurd rfl (n₂ _ _ _) |
          simpa only [b₂, sd', if_true, noteR, Acct.mark, List.map, List.cons_append, List.nil_append] using this
    · have cs v i (x : Function.update V k (some s.back.stored.length) v = some i) :
          v = k ∧ i = s.back.stored.length ∨ V v = some i := by
        by_cases q : v = k
        · subst q; rw [Function.update_self] at x; exact .inl ⟨rfl, (Option.some.inj x).symm⟩
        · rw [Function.update_of_ne q] at x; exact .inr x
      refine ⟨fun v i x => (cs v i x).elim (by rintro ⟨rfl, rfl⟩; exact ⟨hk.1, by omega, by simp [b₅]⟩) (vs.1 v i), fun v v' i x y => ?_⟩
      rcases cs _ _ x with x | x <;> rcases cs _ _ y with y | y
      · exact x.1.trans y.1.symm
      · have := (v₀.1 _ _ y).2.2; omega
      · have := (v₀.1 _ _ x).2.2; omega
      · exact v₀.2 _ _ _ x y
end Pre

end Sylvanite.Pw.Account
