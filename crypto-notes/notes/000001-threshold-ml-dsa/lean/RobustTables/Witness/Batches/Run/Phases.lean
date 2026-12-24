import RobustTables.Witness.Batches.Run.Moves
import SeedEngine.Proof.HonestRun

/-! # An honest run of a batch on messages: what each preparer holds in each phase -/
noncomputable section
namespace RobustTables.Batch.Witness.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools RobustTools.Extra RobustTools.Witness.Batch
open SeedEngine.Proof.Honest
variable {p : Profile} {F : Frame p} {Y : Yard F} {C' : Sets p.Party p.f} {E : Extra (F.setting ∅ C')} {X : Rules F ∅ C'} {α β : Type}
  {Q : Type} {A : Q → Type} {N : ℕ} {late : Bool} {W : Ports E Q A} {key : Key} {υ : F.Dg → Finset p.Party → F.Rounds} {g : Fn E} {h : Host E A}
  {c : Choice Y E} {t : (F.setting ∅ C').Table × E.Marks} {s : Home Y} {e : E.Mem × E.Held}

variable (E) in
/-- What belongs to one party, for one name. -/
structure Loc where
  (salts : ℕ) (runs : ℕ → Option (F.Dg × Request F)) (stage : Name → Firm.Stage) (under : Name → ℕ) (has : Set Item)
  (course : ℕ → Option (Course (F.setting ∅ C'))) (seat : E.commits.Key → Option E.commits.Seat) (noted : Option (E.Seed × F.Dg))
  (count : ℕ) (salt : Option F.Dg) (live : ℕ → Option (F.setting ∅ C').Live) (out : ℕ → Option (F.setting ∅ C').Result)
def loc (rid : F.Dg) (j : p.Party) (s : Home Y) (e : E.Mem × E.Held) : Loc E :=
  ⟨s.salts j, s.runs j, s.front.stage j, s.under j, s.has j, e.1.runs j, (e.1.tally.seat · j), e.1.locks.noted (rid, true) j, e.2.count j, e.2.salt j, e.2.runs j, e.2.out j⟩
variable (c υ) in
/-- The known streams, with the pieces `υ_U`. -/
def known (P : (F.setting ∅ C').Program) : (F.setting ∅ C').Table := { c.known with src := fun rid => withRounds (c.known.src rid) (υ rid P.preparers) }
variable (c υ t) in
/-- What no move changes after the streams are named. -/
structure Steady (s : Home Y) (e : E.Mem × E.Held) : Prop where
  (key : s.held.desk.book.key ≠ none) (fixed : s.fixed.isSome) (hid : e.2.hid = t) (known : e.2.known = some (known υ c, c.marks))
theorem Steady.table (a : Steady υ c t s e) (P) : e.2.table P = t.1.mix (Run.known υ c P) := by rw [Held.table, a.hid, a.known]; rfl
theorem Steady.marks (a : Steady υ c t s e) : e.2.marks = t.2.mix c.marks := by rw [Held.marks, a.hid, a.known]; rfl
theorem seat_put (T : E.commits.State) (κ j x κ' l) : (T.put κ j x).seat κ' l = if κ' = κ ∧ l = j then some x else T.seat κ' l := by
  by_cases a : κ' = κ <;> by_cases b : l = j <;> simp [Committing.State.put, a, b]
theorem seat_other (T : E.commits.State) (κ x) {j l} (ne : l ≠ j) : (fun κ' => (T.put κ j x).seat κ' l) = (T.seat · l) :=
  funext fun _ => (seat_put ..).trans (if_neg fun z => ne z.2)
theorem next_other {m m' : E.Mem} {j l n u κ x} (a : Next m m' j n u κ x) (ne : l ≠ j) : (fun κ' => m'.tally.seat κ' l) = (m.tally.seat · l) :=
  funext fun κ' => by by_cases e : κ' = κ; exacts [e ▸ a.seats l ne, congrFun (a.keys κ' e) l]

variable (X c υ t g) (lead : p.Party) (ν : p.Party → F.Dg) (j : p.Party)
/-- The plan of the engine, the request with its salts, and the entry of a preparer in a tally. -/
abbrev pl : (F.setting ∅ C').Plan := c.plan X (known υ c (c.prog X)) lead
abbrev req : (F.setting ∅ C').Request := ⟨c.prog X, ν, fun _ x => x.elim⟩
def entry (b : Bool) (v : (F.setting ∅ C').View) : E.tallies.Entry :=
  entryOf X.profile b (c.prog X) v (world (pl X υ c lead) t.1 ν v j) (t.2.mix c.marks) j
/-- The run is known to the holder, which has not locked. -/
def Home' (rid : F.Dg) (l : Loc E) : Prop := l.runs 1 = some (rid, { c.o with salt := ν }) ∧ l.stage (Y.lot rid c.o.crew) = .fresh
/-- The note of the preparer stands. -/
def Noted (rid : F.Dg) (notes : p.Party → F.Dg) (y : E.Seed) (l : Loc E) : Prop :=
  l.noted = some (y, notes j) ∧ g (.inr (.inr ((rid, true), j, y))) = notes j
/-- The preparer has committed in Join (`b = false`) or in the last tally, under the salt `z`, and may have taken a root. -/
structure Seated (b : Bool) (v : (F.setting ∅ C').View) (notes : p.Party → F.Dg) (root : Option F.Dg) (z : E.Salt) (l : Loc E) : Prop where
  home : Home' c ν v.rid l
  course : ∃ k, l.course 1 = some ⟨req X c ν, v, if b then .closing else .joining, k, notes⟩
  seat : ∃ full, l.seat (tag b v) = some ⟨frame X.profile b (c.prog X) v, entry X υ c t lead ν j b v, z, root, False, False, full⟩
  live : ∃ a, l.live 1 = some { (pl X υ c lead).live ν j v with sent := a }
  rest : if b then ∃ y, Noted g j v.rid notes y l else l.noted = none ∧ ∀ d, l.seat (v.rid, some d) = none
/-- The answer holds the commitment. -/
def Committed (b : Bool) (v : (F.setting ∅ C').View) (notes : p.Party → F.Dg) (r : E.Answer) (l : Loc E) : Prop :=
  ∃ z, Seated X υ g c t lead ν j b v notes none z l ∧ digest r = some (g (.inr (.inl (.commit (tag b v) j (entry X υ c t lead ν j b v) z))))
/-- The preparer has sent the message of the round after the view. -/
structure Speaking (v : (F.setting ∅ C').View) (a : F.Values) (notes : p.Party → F.Dg) (r : E.Answer) (l : Loc E) : Prop where
  home : Home' c ν v.rid l
  course : ∃ k nt, l.course 1 = some ⟨req X c ν, v, .live, k, nt⟩ ∧ (v.len ≠ 0 → nt = notes)
  live : l.live 1 = some { (pl X υ c lead).live ν j v with sent := sent r }
  said : sent r = msgOf (pl X υ c lead) t.1 ν v a j 0
  noted : ∃ y, Noted g j v.rid notes y l
  free : ∀ d, l.seat (v.rid, some d) = none
/-- The preparer has locked, and the answer holds its string. -/
structure Latched (v : (F.setting ∅ C').View) (notes : p.Party → F.Dg) (r : E.Answer) (l : Loc E) : Prop where
  home : l.runs 1 = some (v.rid, { c.o with salt := ν }) ∧ l.stage (Y.lot v.rid c.o.crew) = .locked ∧ l.under (Y.lot v.rid c.o.crew) = 1
  course : ∃ k, l.course 1 = some ⟨req X c ν, v, .locked, k, notes⟩
  live : ∃ L, l.live 1 = some L
  opens : g (.inr (.inr ((v.rid, true), j, string r))) = notes j
variable {X c υ t g lead ν j} {v : (F.setting ∅ C').View} {notes : p.Party → F.Dg} {a : F.Values}
theorem tab_eq : tab (pl X υ c lead) t.1 j = t.1.mix (known υ c (c.prog X)) := if_neg (notMem_empty j)

variable (b : Behind X W h)
include b
/-- All preparers take the root and reveal. Then the list fits. -/
theorem goes_roots {k : Bool} {o : p.Party → E.Answer} {Φ} (st : Steady υ c t s e) (hs : ∀ j ∈ c.o.crew, Committed X υ g c t lead ν j k v notes (o j) (loc v.rid j s e))
    (zero : ∀ y ∈ (frame (E := E) X.profile k (c.prog X) v).rings, ∑ j ∈ c.o.crew, entry X υ c t lead ν j k v y = 0)
    (next : ∀ (ρ : F.Dg) (l : p.Party → E.tallies.Entry × E.Salt) s e, Steady υ c t s e → Gives g (tag k v) (frame X.profile k (c.prog X) v) ρ l →
      (∀ j ∈ c.o.crew, (l j).1 = entry X υ c t lead ν j k v ∧ Seated X υ g c t lead ν j k v notes (some ρ) (l j).2 (loc v.rid j s e)) →
      Goes X N late W key υ g h (all c.o.crew (fun _ => .refused) fun j => post j (.list l)) s e Φ) :
    Goes X N late W key υ g h (tally c (tag k v) o) s e Φ := by
  choose! z hz using hs
  refine .bind (goes_hash b ?_)
  generalize hρ : g (.inr (.inl (.root (tag k v) fun j => if j ∈ c.o.crew then digest (o j) else none))) = ρ
  refine (goes_all (loc v.rid) (I := Steady υ c t) (B := fun j l => Seated X υ g c t lead ν j k v notes none (z j) l)
    (D := fun j r l => r = .reveal (entry X υ c t lead ν j k v, z j) ∧ Seated X υ g c t lead ν j k v notes (some ρ) (z j) l)
    (fun j _ s ⟨m, u⟩ st ⟨ho, ⟨n, co⟩, ⟨full, se⟩, li, re⟩ => goes_post b ?_) st fun j hj => (hz j hj).1).seq fun l s e ⟨st, d, _⟩ =>
      next ρ _ s e st ⟨Eq.trans ?_ hρ, fun y hy => (sum_congr rfl fun j hj => by dsimp only; rw [(d j hj).1]; rfl).trans (zero y hy)⟩
        fun j hj => by dsimp only; rw [(d j hj).1]; exact ⟨rfl, (d j hj).2⟩
  · have tg : tag (G := F.setting ∅ C') (decide ((if k then Phase.closing else .joining) = .closing)) v = tag k v := by cases k <;> simp
    refine sure_root co (by cases k <;> simp) (tg ▸ se) ⟨rfl, id⟩ fun full => ⟨nofun, ⟨st.key, st.fixed, st.hid, st.known⟩, ⟨rfl, ho, ⟨n, co⟩,
      ⟨full, (seat_put ..).trans (if_pos ⟨tg.symm, rfl⟩)⟩, li, ?_⟩, fun l ne => by simp only [loc, seat_other _ _ _ ne]⟩
    cases k
    · exact ⟨re.1, fun d => (seat_put ..).trans ((if_neg fun x => nomatch x.1.trans tg).trans (re.2 d))⟩
    · exact re
  · congr; funext j
    change ite (j ∈ c.o.crew) _ _ = _
    split_ifs with hj
    · dsimp only; rw [(d j hj).1, (hz j hj).2]; rfl
    · rfl
/-- Join. -/
theorem goes_join {rid o} (st : Steady υ c t s e) (lt : 0 < (c.prog X).last) (hs : ∀ j ∈ c.o.crew, Committed X υ g c t lead ν j false ⟨rid, []⟩ notes (o j) (loc rid j s e)) :
    Goes X N late W key υ g h (tally c (rid, none) o) s e fun r s e => Steady υ c t s e ∧
      (∀ j ∈ c.o.crew, Speaking X υ g c t lead ν j ⟨rid, []⟩ 0 (fun l => (digest (r l)).getD rid) (r j) (loc rid j s e)) ∧ ∀ j ∉ c.o.crew, r j = .refused := by
  refine goes_roots (v := ⟨rid, []⟩) (k := false) b st hs (join_zero (c.prog X) _ _) fun ρ l s e st fit hs => ?_
  refine (goes_all (loc rid) (I := Steady υ c t)
    (D := fun j r l => ∃ d, digest r = some d ∧ ∀ notes : p.Party → F.Dg, notes j = d → Speaking X υ g c t lead ν j ⟨rid, []⟩ 0 notes r l)
    (B := fun j y => (l j).1 = entry X υ c t lead ν j false ⟨rid, []⟩ ∧ Seated X υ g c t lead ν j false ⟨rid, []⟩ notes (some ρ) (l j).2 y)
    (fun j _ s ⟨m, u⟩ st ⟨en, ho, ⟨n, co⟩, ⟨full, se⟩, ⟨x, li⟩, re⟩ => goes_post b ?_) st hs).mono fun r s e ⟨st, d, z⟩ =>
      ⟨st, fun j hj => let ⟨_, x, y⟩ := d j hj; y _ (by rw [x]; rfl), z⟩
  refine sure_join co rfl se rfl ⟨id, id⟩ (Prod.ext en rfl) fit (notMem_empty j) re.1 li rfl lt fun y m' nx own other => ⟨nofun,
    ⟨st.key, st.fixed, st.hid, st.known⟩, ⟨_, rfl, fun nt hn => ⟨ho, ⟨_, _, nx.run, fun z => absurd rfl z⟩, put_self u.runs j 1 _, ?_, ⟨y, own.trans ?_, hn.symm⟩,
      fun d => (congrFun (nx.keys (rid, some d) nofun) j).trans (re.2 d)⟩⟩, fun l ne => ?_⟩
  · rw [msgOf, tab_eq, ← st.table]; rfl
  · exact congrArg (fun d => some (y, d)) hn.symm
  · simp only [loc, Setting.put, update_of_ne ne, nx.runs l ne, next_other nx ne, other l ne]
/-- The last tally, with the locks. -/
theorem goes_latch {o} (st : Steady υ c t s e) (zero : ∀ y ∈ (frame (E := E) X.profile true (c.prog X) v).rings, ∑ j ∈ c.o.crew, entry X υ c t lead ν j true v y = 0)
    (hs : ∀ j ∈ c.o.crew, Committed X υ g c t lead ν j true v notes (o j) (loc v.rid j s e)) :
    Goes X N late W key υ g h (tally c (v.rid, some v.now) o) s e fun r s e => Steady υ c t s e ∧
      ∀ j ∈ c.o.crew, Latched X g c ν j v notes (r j) (loc v.rid j s e) := by
  refine goes_roots (k := true) b st hs zero fun ρ l s e st fit hs => ?_
  refine (goes_all (loc v.rid) (I := Steady υ c t) (D := fun j => Latched X g c ν j v notes)
    (B := fun j y => (l j).1 = entry X υ c t lead ν j true v ∧ Seated X υ g c t lead ν j true v notes (some ρ) (l j).2 y)
    (fun j _ s ⟨m, u⟩ st ⟨en, ho, ⟨n, co⟩, ⟨full, se⟩, ⟨x, li⟩, ⟨y, re⟩⟩ => goes_lock b ho.1 ho.2 ?_) st hs).mono fun r s e z => ⟨z.1, z.2.1⟩
  refine sure_lock co rfl se rfl ⟨id, id⟩ (Prod.ext en rfl) fit re.1 fun m' nx same => ⟨⟨_, rfl⟩, fun s' ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, a₆, a₇⟩ =>
    ⟨⟨a₁ ▸ st.key, a₂ ▸ st.fixed, st.hid, st.known⟩, ⟨⟨(congrFun₂ a₄ j 1).trans ho.1, ?_, ?_⟩, ⟨_, nx.run⟩, ⟨_, li⟩, re.2⟩, fun l ne => ?_⟩⟩
  · simp only [loc, a₆, update_self]
  · simp only [loc, a₇, update_self]
  · simp only [loc, a₃, a₄, a₅, a₆, a₇, update_of_ne ne, nx.runs l ne, next_other nx ne, same]

omit b in
/-- A commit. -/
theorem sure_seated {k : Bool} {m : E.Mem} {u : E.Held} {n x} {Φ : Option F.Dg × E.Mem × E.Held → Prop} (st : Steady υ c t s (m, u)) (hj : j ∈ c.o.crew)
    (free : m.tally.seat (tag k v) j = none) (li : u.runs j 1 = some { (pl X υ c lead).live ν j v with sent := x }) (ho : Home' c ν v.rid (loc v.rid j s (m, u)))
    (re : if k then ∃ y, Noted g j v.rid notes y (loc v.rid j s (m, u)) else (loc v.rid j s (m, u)).noted = none ∧ ∀ d, (loc v.rid j s (m, u)).seat (v.rid, some d) = none)
    (a : ∀ d m', (∀ r, digest r = d → Committed X υ g c t lead ν j k v notes r (loc v.rid j s (m', u))) → (∀ l ≠ j, loc v.rid l s (m', u) = loc v.rid l s (m, u)) → Φ (d, m', u)) :
    Sure g (commits' X.profile hashOf' (parties X.profile hashOf) m j 1 k ⟨req X c ν, v, if k then .closing else .joining, n, notes⟩ u) Φ := by
  refine sure_commits ⟨(@mem_sdiff _ (_) _ _ _).2 ⟨hj, notMem_empty j⟩, free, by cases k <;> exact ⟨.two, by simp [frame, Profile.rings, Rules.profile, Request.program, Frame.Order.program]⟩⟩ li fun z m' nx same => ?_
  have en : entryOf X.profile k (c.prog X) v (Live.world { (pl X υ c lead).live ν j v with sent := x } (u.table (c.prog X))) u.marks j = entry X υ c t lead ν j k v := by
    rw [entry, world, tab_eq, ← st.table, ← st.marks]; rfl
  have nt : m'.locks.noted (v.rid, true) j = m.locks.noted (v.rid, true) j := by rw [same]
  refine a _ _ (fun r hr => ⟨z, ⟨ho, ⟨_, nx.run⟩, ⟨False, nx.seat.trans (by rw [← en])⟩, ⟨_, li⟩, ?_⟩, hr.trans (by rw [← en])⟩) fun l ne => ?_
  · cases k
    · exact ⟨nt.trans re.1, fun d => (congrFun (nx.keys (v.rid, some d) nofun) j).trans (re.2 d)⟩
    · exact re.imp fun y z => ⟨nt.trans z.1, z.2⟩
  · simp only [loc, nx.runs l ne, next_other nx ne, same]

end RobustTables.Batch.Witness.Run
