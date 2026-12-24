import RobustTools.Proof.BatchToTurnsSpoil
/-! Commits and openings come in turn. -/
noncomputable section
namespace RobustTools.Proof.Batch.Turns
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}
  {c : Runs G} {m m' : E.Mem} {s : Hy E} {h h' : E.Sim} {R : G.Real} {a : Aux G} {T T₀ : Tape G} {tb : Tb₁ E} {i : G.H} {n : ℕ}
  {u u' : Course G}

variable (X M) in
structure Turn (m : E.Mem) (h : E.Sim) (R : G.Real) (a : Aux G) (T : Tape G) : Prop where
  (link : Link E X M m.runs h R a T) (book : Book X m) (why : Why X m h R)
variable (X M) in
/-- A call has met a clash, or all acts came in turn and the invariant holds on an earlier tape. -/
def Good (m : E.Mem) (s : Hy E) (st : RS G) : Prop := s.flag ∨ (¬ s.odd ∧ ∃ T, Turn X M m s.sim st.1.1 st.2 T ∧ Grows T.tab st.1.2.tab)

theorem Tied.phase {t} (k : Tied E X h R t i n u) {p : Phase} (old : u.phase ≠ .ready) (new : p ≠ .ready ∧ p ≠ .joining ∧ p ≠ .live)
    (jd : Joined p → Joined u.phase) (dead : p = .dead → h.world u.view.rid ≠ none) (shut : Shut p → Shut u.phase) :
    Tied E X h R t i n { u with phase := p } :=
  ⟨k.name, k.leads, k.mem, k.rid, fun _ => let ⟨L, a, b, d⟩ := k.base old
    ⟨L, a, b, fun w => ⟨(d w).1, fun z => absurd z new.2.1, fun z => (d w).2.2 (jd z)⟩⟩, fun w => ⟨(k.calm w).1, fun z => dead z w⟩,
    fun w => ⟨new.1, (k.own w).2⟩, fun z => absurd z new.2.1, fun z => absurd z new.2.2, fun z => k.shut (shut z), k.chain⟩
theorem onward (e : m.runs i n = some u) (mv : Moves u u') : Onward m.runs (m.put i n u').runs := fun _ _ _ q => put_moves e mv q
theorem Onward.refl : Onward c c := fun _ _ w q => ⟨w, q, .refl⟩
theorem Why.mem (f : Fine E X M) (w : Why X m h R) (k : Sane X M (R, T)) (o : Onward m.runs m'.runs)
    (tight : ∀ rid g, m'.tally.tight (rid, some g) → m.tally.tight (rid, some g)) : Why X m' h R :=
  w.move f k k (.of_runs rfl rfl rfl rfl) o tight rfl rfl rfl
theorem Turn.phase (f : Fine E X M) (k : Turn X M m h R a T) (e : m.runs i n = some u) (mv : Moves u u') (t : Tied E X h R T.tab i n u')
    (b : Filed m i u') : Turn X M (m.put i n u') h R a T :=
  ⟨k.link.phase e mv.rid mv.req t, k.book.put (onward e mv) b, k.why.mem f k.link.sane (onward e mv) fun _ _ => id⟩
theorem Turn.next (f : Fine E X M) (k : Turn X M m s.sim R a T) (e : m.runs i n = some u) (mv : Moves u u') (b : Filed m i u') {s' st}
    (x : Next X M (put m.runs i n (some u')) s R s' st) : Turn X M (m.put i n u') s'.sim st.1.1 st.2 st.1.2 :=
  ⟨x.link, k.book.put (onward e mv) b, k.why.move f k.link.sane x.link.sane x.back (onward e mv) (fun _ _ => id) x.verdict x.world x.shown⟩
theorem Turn.books (f : Fine E X M) (k : Turn X M m h R a T) (b : Book X m') (r : m'.runs = m.runs) (t : m'.tally.tight = m.tally.tight) :
    Turn X M m' h R a T := ⟨r ▸ k.link, b, k.why.mem f k.link.sane (r ▸ .refl) fun _ _ => t ▸ id⟩

theorem Why.tighter (w : Why X m h R) (r : m'.runs = m.runs) (t : ∀ rid g, m'.tally.tight (rid, some g) → m.tally.tight (rid, some g) ∨
    (∃ v, h.verdict rid = some (v, True) ∧ v.now = g) ∨ Dead m.runs rid) : Why X m' h R :=
  ⟨fun rid g q => r ▸ (t rid g q).elim (w.tight rid g) id, r ▸ w.verdict, r ▸ w.world, r ▸ w.shown⟩
theorem Why.closed (w : Why X m h R) {v ok P} (hv : h'.verdict = update h.verdict v.rid (some (v, ok))) (old : h.verdict v.rid = none)
    (ne : (honest P).Nonempty) (all : ∀ l ∈ honest P, ∃ n u, m.runs l n = some u ∧ u.req.prog = P ∧ u.view = v ∧ Past u.phase)
    (shown : h'.shown = h.shown) (world : h'.world = h.world ∨ ¬ ok ∧ ∃ z, h'.world = update h.world v.rid (some z))
    (zero : ok ↔ Zero X E R P v) : Why X m h' R := by
  have mono (r) (q : h.world r ≠ none) : h'.world r ≠ none := by
    rcases world with z | ⟨-, y, z⟩ <;> rw [z]
    · exact q
    · by_cases d : r = v.rid
      · simp [d]
      · rwa [update_of_ne d]
  have keep {r y} (q : h.verdict r = some y) : h'.verdict r = some y := by
    rw [hv, update_of_ne fun z => (by rw [z, old] at q; cases q), q]
  refine ⟨fun r g q => (w.tight r g q).imp_left fun ⟨v', x, y⟩ => ⟨v', keep x, y⟩, fun r v' ok' q => ?_, fun r q => ?_,
    fun r q => (w.shown r (shown ▸ q)).imp_left (mono r)⟩
  · by_cases d : r = v.rid
    · rw [hv, d, update_self] at q
      cases q
      exact ⟨d.symm, P, ne, all, fun _ _ => zero⟩
    · rw [hv, update_of_ne d] at q
      obtain ⟨x, P', ne', all', z⟩ := w.verdict r v' ok' q
      exact ⟨x, P', ne', all', fun y => z (by_contra fun y' => mono r y' y)⟩
  · by_cases d : h.world r = none
    · rcases world with z | ⟨no, y, z⟩
      · exact absurd d (z ▸ q)
      · obtain rfl : r = v.rid := by_contra fun x => q (by rw [z, update_of_ne x, d])
        exact ⟨.inr ⟨v, ok, by rw [hv, update_self], no⟩, .inr (by rw [hv, update_self]; nofun)⟩
    · obtain ⟨x, y⟩ := w.world r d
      refine ⟨x.imp_right fun ⟨v', ok', b, z⟩ => ⟨v', ok', keep b, z⟩, y.imp (shown ▸ id) fun z => ?_⟩
      obtain ⟨y', b⟩ := Option.ne_none_iff_exists'.1 z
      rw [keep b]; nofun

theorem not_tight {P : G.Program} {v : G.View} {t} (sh : h.shown v.rid = none)
    (q : (spoiledGoal X P v (spoilt h R P v.rid t)).Tight (X.rings P)) : ∀ c ∈ X.rings P, testedOn (E := E) P v (t, carOf R P v.rid) c = 0 := by
  intro c hc
  obtain ⟨y, hy⟩ := q c hc
  simp only [spoiledGoal, spoilt, update_self, Option.map_some, sh, Option.elim_none, Option.some.injEq, Prod.mk.injEq] at hy
  funext b
  have : testedOn (E := E) P v (t, carOf R P v.rid) c b ∈ (Ideal.span (Set.range (testedOn (E := E) P v (t, carOf R P v.rid) c))).toAddSubgroup :=
    Ideal.subset_span ⟨b, rfl⟩
  rw [hy.2] at this
  exact this

/-- The last commit for the check, where the first memory holds the course before its commit. -/
theorem closes_next (f : Fine E X M) (k : Turn X M m h R a T) (e : m.runs i n = some { u with phase := .over }) (p : u.phase = .closing)
    (lk : Link E X M (m.put i n u).runs h R a T) (jn : ∀ l ∈ honest u.req.prog, m.tally.seat (u.view.rid, none) l ≠ none)
    (last : ∀ l ∈ (honest u.req.prog).erase i, m.tally.seat (tag true u.view) l ≠ none) {x}
    (hx : x ∈ (lawWith (below X M) (closesH X M up₁ drawn i u h) (((R, T₀), a), tb)).support) :
    ¬ x.1.2.2 ∧ x.2.1.1 = (R, T₀) ∧ Link E X M (m.put i n u).runs x.1.2.1 R x.2.1.2 T ∧ Why X (m.put i n u) x.1.2.1 R ∧
      (x.1.1.Tight (X.rings u.req.prog) → x.1.2.1.verdict u.view.rid = some (u.view, True) ∨ Dead (m.put i n u).runs u.view.rid) := by
  have o : Onward m.runs (m.put i n u).runs :=
    onward e ⟨rfl, rfl, fun z => absurd rfl z.1.2, (by rintro (z | z) <;> cases z), nofun⟩
  have w' : Why X (m.put i n u) h R := k.why.mem f k.link.sane o fun _ _ => id
  have e' : (m.put i n u).runs i n = some u := Plain.put_self ..
  have nv : h.verdict u.view.rid = none := by
    rcases q : h.verdict u.view.rid with _ | ⟨v, ok⟩
    · rfl
    · exact absurd rfl (k.why.past f k.link e q).2.1.2
  unfold closesH at hx
  dsimp only at hx
  split_ifs at hx with w
  · obtain rfl := mem_lawWith_pure.1 hx
    have sh := (w'.world _ w).2.resolve_right (not_not.2 nv)
    exact ⟨sh, rfl, lk, w', fun _ => .inr (w'.shown _ sh).2⟩
  replace w := not_not.1 w
  have t := lk.tied _ _ _ e'
  have len := t.shut (.inl p)
  have nl : ¬ Locked ({ u with phase := .over } : Course G).phase := by rintro (z | z) <;> cases z
  have all : AllIn (mirrors R) u.req.prog u.view.rid := (k.book.allIn f k.link e nl jn :)
  have each (l) (hl : l ∈ honest u.req.prog) :
      ∃ n' u', (m.put i n u).runs l n' = some u' ∧ u'.req.prog = u.req.prog ∧ u'.view = u.view ∧ Past u'.phase := by
    by_cases d : l = i
    · subst d; exact ⟨n, u, e', rfl, rfl, by rw [p]; exact ⟨⟨nofun, nofun⟩, nofun⟩⟩
    · obtain ⟨n', u', b, -, r, z⟩ := k.book.course k.link e (last l (mem_erase.2 ⟨d, hl⟩))
      obtain ⟨u'', b', mv⟩ := o _ _ _ b
      obtain ⟨z₁, -, z₃⟩ := z _ rfl
      exact ⟨n', u'', b', congrArg (·.prog) (mv.req.trans r), (mv.past z₃).1.trans (k.link.view b e z₁ :), (mv.past z₃).2⟩
  have unready (l n' u') (b : (m.put i n u).runs l n' = some u') (q : u'.view.rid = u.view.rid) : u'.phase ≠ .ready := by
    rcases put_cases b with ⟨-, -, z⟩ | ⟨-, b⟩
    · cases z; rw [p]; nofun
    · exact k.book.unready f k.link e nl b q
  have live (l) (hl : l ∈ honest u.req.prog) : ∃ n' L, R.runs l n' = .live L ∧ L.view = u.view := by
    obtain ⟨n', u', b, -, v, z⟩ := each l hl
    obtain ⟨L, -, -, y⟩ := (lk.tied _ _ _ b).base (unready _ _ _ b (by rw [v]))
    exact ⟨n', L, (y (v ▸ w)).2.2 z.1, (y (v ▸ w)).1.trans v⟩
  have live' (l) (hl : l ∈ honest u.req.prog) : ∃ n' d, h.base.runs l n' = .live d ∧ d.view = u.view :=
    let ⟨n', L, x, y⟩ := live l hl; ⟨n', copy L, by rw [lk.copies, mirrors, x]; rfl, y⟩
  have odd : ¬ (h.verdict u.view.rid ≠ none ∨ ¬ Whole h.base.runs i u.req.prog u.view) :=
    not_or.2 ⟨not_not.2 nv, not_not.2 ⟨lk.copies ▸ all, live' i t.mem, len, live'⟩⟩
  obtain ⟨⟨y, st⟩, hy, hx⟩ := mem_lawWith_seq.1 hx
  obtain ⟨y₁, y₂⟩ := mem_track hy
  rw [if_pos all] at y₁
  obtain ⟨st, tb'⟩ := st
  dsimp only at y₁ y₂ hx
  subst y₁ y₂
  obtain ⟨⟨ok, st, tb''⟩, hz, hx⟩ := mem_lawWith_seq.1 hx
  obtain ⟨z₁, z₂⟩ := mem_pure_up rfl hz
  dsimp only at z₁ z₂ hx
  have zero : ok ↔ Zero X E R u.req.prog u.view := by
    rw [z₁]
    exact ⟨fun q c hc => funext (q.2.2.2.2.2 c hc), fun q => ⟨by rw [lk.spoiled]; exact not_not.2 w, all, live i t.mem, len, live,
      fun c hc => congrFun (q c hc)⟩⟩
  subst z₂
  have lk' := lk.good (fun v' => a.good v' ∨ (ok ∧ v' = u.view)) (update h.verdict u.view.rid (some (u.view, ok))) h.shown
  rw [← z₁] at hx
  split_ifs at hx with q
  · obtain rfl := mem_lawWith_pure.1 hx
    exact ⟨odd, rfl, lk', w'.closed rfl nv all.1 each rfl (.inl rfl) zero, fun _ => .inl (by simp only [update_self, eq_true q])⟩
  · obtain ⟨r, hr, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨r₁, t', r₂, gives⟩ := mem_spoils (h := { h with verdict := update h.verdict u.view.rid (some (u.view, ok)) }) w
      (a := ⟨a.spoiled, fun v' => a.good v' ∨ (ok ∧ v' = u.view)⟩) (fun z => (lk.spoiled _).1 z w) all lk.known (lk.isSome e' (by rw [p]; nofun)) hr
    have gv := gives (lk'.gives f e' (by rw [p]; nofun) all fun v ok' z => by
      simp only [update_self, Option.some.injEq, Prod.mk.injEq] at z
      exact z.1 ▸ z.2 ▸ ⟨rfl, zero⟩)
    dsimp only
    rw [r₁, r₂]
    refine ⟨fun z => odd (z.resolve_right id), rfl, lk'.spoil f e' w unready (fun l hl => let ⟨n', u', b, _, v, _⟩ := each l hl; ⟨n', u', b, by rw [v]⟩) t',
      w'.closed rfl nv all.1 each rfl (.inr ⟨q, _, rfl⟩) zero, fun z => absurd ((gv.2 u.view ok (by simp only [update_self])).2 (not_tight ?_ z)) q⟩
    exact by_contra fun z => (w'.shown _ z).1 w

theorem flag_done {α : Type} {p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)} {st r}
    (hr : r ∈ (lawWith (below X M) (doneH up₁ s p) st).support) (q : s.flag) : r.1.2.flag := (mem_done hr).1 q

theorem commit_good (f : Fine E X M) {check : Bool} (k : Turn X M (m.put i n { u with phase := .over }) s.sim R a T) (g : Grows T.tab T₀.tab)
    (odd : ¬ s.odd) (lk : Link E X M (put m.runs i n (some u)) s.sim R a T) (p : u.phase = if check then .closing else .joining)
    (jn : check → ∀ l ∈ honest u.req.prog, m.tally.seat (u.view.rid, none) l ≠ none) {r}
    (hr : r ∈ (lawWith (below X M) (commits' X hash₁ ((hyb X M up₁ drawn).core X) m i n check u s) (((R, T₀), a), tb)).support) :
    Good X M r.1.2.1 r.1.2.2 r.2.1 := by
  unfold commits' at hr
  dsimp only at hr
  split_ifs at hr with op
  swap
  · obtain rfl := mem_lawWith_pure.1 hr
    exact .inr ⟨odd, T, k, g⟩
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  obtain ⟨b, hb, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨d, hd, hy⟩ := mem_lawWith_seq.1 hy
  obtain rfl := mem_lawWith_pure.1 hy
  have st := (mem_aside _ _ (fun x => mem_hash₁ _) hz).trans (congrArg Prod.fst (mem_lawWith_sample.1 hd).2)
  have seat := ToIdeal.leaves_via (I := fun r => ∃ salt, r.2 = Committing.State.put _ _ i ⟨_, _, salt, none, False, False, False⟩)
    (fun salt _ => ⟨salt, rfl⟩) _ _ _ z hz
  obtain ⟨salt, seat⟩ := seat
  by_cases ok : b.1.2.flag
  · exact .inl ok
  obtain ⟨-, x₀, hx₀, e₁, e₂, e₃, sane, e₄⟩ := mem_done hb
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hx₀
  have pp : (m.put i n { u with phase := .over }).put i n u = m.put i n u := by simp only [Mem.put, put, update_idem, update_self]
  have e : (m.put i n { u with phase := .over }).runs i n = some { u with phase := .over } := Plain.put_self ..
  have e' : (m.put i n u).runs i n = some u := Plain.put_self ..
  have o : Onward (m.put i n { u with phase := .over }).runs (m.put i n u).runs :=
    pp ▸ onward e ⟨rfl, rfl, fun z => absurd rfl z.1.2, (by rintro (z | z) <;> cases z), nofun⟩
  have main : ¬ x.1.2.2 ∧ x.2.1.1 = (R, T₀) ∧ Link E X M (m.put i n u).runs x.1.2.1 R x.2.1.2 T ∧ Why X (m.put i n u) x.1.2.1 R ∧
      (check → m.tally.Others (tag check u.view) u.req.prog.preparers i → x.1.1.Tight (frame (E := E) X check u.req.prog u.view).rings →
        x.1.2.1.verdict u.view.rid = some (u.view, True) ∨ Dead (m.put i n u).runs u.view.rid) := by
    split_ifs at hx with q
    · obtain ⟨rfl, q⟩ := q
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := closes_next f k e p (pp ▸ lk) (jn rfl) (fun l hl => q l (by simpa [frame] using hl)) hx
      exact ⟨a₁, a₂, pp ▸ a₃, pp ▸ a₄, fun _ _ => pp ▸ a₅⟩
    · obtain rfl := mem_lawWith_pure.1 hx
      exact ⟨id, rfl, lk, k.why.mem f k.link.sane o fun _ _ => id, fun a b => absurd ⟨a, b⟩ q⟩
  obtain ⟨x₁, x₂, x₃, x₄, x₅⟩ := main
  have fr : frame (E := E) X check u.req.prog u.view = frameOf E X (tag check u.view).2.isSome u.req.prog (tag check u.view).1 := by
    cases check <;> rfl
  have other {l n' w} (d : l ≠ i) : (m.put i n { u with phase := .over }).runs l n' = some w ↔ m.runs l n' = some w := by
    simp only [Mem.put]; rw [Plain.put_ne _ _ fun z => d z.1]
  refine .inr ⟨fun q => ?_, T₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · rcases e₄.1 q with q | q | ⟨l, x', q, q'⟩ | q | ⟨rfl, q, q'⟩
    · exact odd q
    · exact x₁ q
    · obtain ⟨-, n', w, b, r, z, -⟩ := k.book.seat _ _ _ q
      exact q' (by rw [z, fr, k.link.req b e r])
    · exact q (k.link.behind e nofun :)
    · refine q' fun l hl => ?_
      obtain ⟨n', w, b, r, z, v⟩ := k.book.course k.link e (q l (by simpa [frame] using hl))
      exact ⟨n', w, (other (mem_erase.1 hl).1).1 b, z, (k.link.view b e (v _ rfl).1 :), fun n'' w' b' r' =>
        (k.link.one f ((other (mem_erase.1 hl).1).2 b') b (r'.trans r.symm)).1⟩
  · rw [st, e₂, e₃]
    dsimp only
    rw [x₂] at sane ⊢
    exact x₃.seen (sane ok) g
  · dsimp only
    rw [seat]
    suffices book : ∀ (y : E.tallies.Entry) (τ : Prop), Book X { m.put i n u with
        tally := Committing.State.put { m.tally with tight := update m.tally.tight (tag check u.view) τ } (tag check u.view) i
          ⟨frame X check u.req.prog u.view, y, salt, none, False, False, False⟩ } from book _ _
    intro y τ
    have fl := k.book.filed e
    let mid : Course G := { u with phase := if check then .failed else .joining }
    have b₁ : Book X ((m.put i n { u with phase := .over }).put i n mid) :=
      k.book.put (onward e ⟨rfl, rfl, fun z => absurd rfl z.1.2, (by rintro (z | z) <;> cases z), nofun⟩)
        ⟨(by cases check <;> rintro (z | z | z) <;> cases z), (by cases check; exacts [fun z => absurd rfl z.1, fun _ => jn rfl]),
          (by cases check <;> rintro (z | z) <;> cases z), (by cases check <;> nofun), fl.noted⟩
    have e₅ : ((m.put i n { u with phase := .over }).put i n mid).runs i n = some mid := Plain.put_self ..
    have b₂ := b₁.seated (j := i) (κ := tag check u.view) (x := ⟨frame X check u.req.prog u.view, y, salt, none, False, False, False⟩)
      (tight := update m.tally.tight (tag check u.view) τ) False.elim ⟨n, mid, e₅, rfl, fr, fun g' z => by
        cases check
        · cases z
        · exact ⟨Option.some.inj z, (lk.tied _ _ _ e').shut (.inl p), ⟨nofun, nofun⟩, nofun⟩⟩ fun l n' w b q z => by
      rwa [update_of_ne fun d => ?_]
      rcases put_cases b with ⟨-, -, y⟩ | ⟨y, b'⟩
      · cases y; revert q; cases check <;> rintro (z | z) <;> cases z
      · have := (k.book.locked _ _ _ b' q).1 i (k.link.req b' e (congrArg Prod.fst d) ▸ (k.link.tied _ _ _ e).mem)
        exact this (d ▸ op.2.1)
    have b₃ := b₂.put (i := i) (n := n) (u' := u) (onward e₅ ⟨rfl, rfl, fun _ => ⟨rfl, by
        cases check
        · exact absurd rfl ‹Past Phase.joining›.1.1
        · rw [p]; exact ⟨⟨nofun, nofun⟩, nofun⟩⟩, (by cases check <;> rintro (z | z) <;> cases z), (by cases check <;> nofun)⟩)
      ⟨fun z => by
        cases check
        · rw [p] at z; rcases z with z | z | z <;> cases z
        · simp [Committing.State.put], fun z => (b₂.filed e₅).joined (by
        cases check
        · rw [p] at z; exact z
        · exact ⟨nofun, nofun⟩), (by rw [p]; cases check <;> rintro (z | z) <;> cases z), (by rw [p]; cases check <;> nofun), fl.noted⟩
    simp only [Mem.put, put, update_idem, update_self] at b₃ ⊢
    exact b₃
  · rw [e₃, st, e₂]
    dsimp only
    rw [x₂]
    refine Why.tighter (m := m.put i n u) ⟨x₄.tight, x₄.verdict, x₄.world, x₄.shown⟩ rfl fun rid g q => ?_
    rw [seat] at q
    by_cases d : (rid, some g) = tag check u.view
    · cases check
      · cases d
      · obtain ⟨rfl, d'⟩ := Prod.mk.inj d
        simp only [Committing.State.put, d, update_self, e₁] at q
        exact .inr ((x₅ rfl q.1 q.2).imp_left fun z => ⟨_, z, (Option.some.inj d').symm⟩)
    · simp only [Committing.State.put, update_of_ne d] at q
      exact .inl q
  · rw [st, e₂]
    dsimp only
    rw [x₂]
    exact .refl _

end RobustTools.Proof.Batch.Turns
