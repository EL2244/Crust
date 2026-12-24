import Sylvanite.Proof.Impl.Tokens.DeskRealAnswer
import Sylvanite.Proof.Impl.Tokens.DeskParts
import Sylvanite.Proof.Impl.Tokens.DeskRounds
import Sylvanite.Proof.Impl.Tokens.VisitsRefine
/-! desk.rs over the store is `coarse` over the clients. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Impl.Tok.Shape
open Visits (reading heads)

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} {l : Limits} {D P : ℕ} {k : Kind}
  {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8} {N : ℕ} {Λ : Keys.Lists} [sylvanite_core.Hasher] [Secrets]
  {w : World Λ K St} {g : Hall Λ} {s : Below K St} {F : Feed Λ} {ok : accept.Config → Prop}

omit [sylvanite_core.Hasher] in
theorem URel.set {wu gu} {u : Ind.User K St} (h : URel D P k I code N wu gu u) {c lead no} (e : wu.cfg = some (c, lead, no)) :
    gu.cfg = some (c, lead) ∧ u.cfg = some (c, lead.val) ∧ u.no = no ∧ ∃ c₀, Born D P k I code c lead no c₀ ∧
      Stock N (completed c) wu.store gu u := by
  obtain ⟨p, -⟩ | ⟨_, _, _, c₀, p, q⟩ := h.2
  · cases p.symm.trans e
  · cases p.symm.trans e; exact ⟨q.1, q.2.1, q.2.2.1, c₀, q.2.2.2⟩

omit [sylvanite_core.Hasher] [Secrets] in
theorem clock {t lead j : ℕ} (h : t < 2 ^ 62) (a : lead < 3001) (b : j ≤ 300) : (reading t lead j).val = t + lead + j ∧
    Ind.Reads 300 t lead (reading t lead j) ∧ (reading t lead j).val < 2 ^ 63 := by
  have := reading_val (t := t) (a := lead) (j := j) (by omega)
  unfold Ind.Reads; omega

variable (k I code) in
/-- The open objects are in states of `Reach`. -/
def Arisen (w : World Λ K St) : Prop := ∀ h t, w.tabs h = some t → Reach k I code t.d

theorem Arisen.set (a : Arisen k I code w) {w' : World Λ K St} {h t} (e : w'.tabs = Function.update w.tabs h (some t))
    (r : Reach k I code t.d) : Arisen k I code w' := fun j u x => by
  rw [e, Function.update_apply] at x
  split at x
  · cases x; exact r
  · exact a j u x

theorem Arisen.enter (a : Arisen k I code w) {h now o} {t : Tab K St} (r : Reach k I code t.d)
    (r' : ∀ x, o = some x → Reach k I code x.2) : Arisen k I code (w.enter P h t now o).2 := by
  rcases o with _ | ⟨io, d⟩
  · exact a.set rfl r
  · rw [enter_some]; exact a.set rfl (r' _ rfl)

theorem Arisen.step (a : Arisen k I code w) (q : Query Λ) {o} (g : (real (M := M) F l D P k ok I code q w).Gives o) :
    Arisen k I code o.2 := by
  rcases q with ⟨n, c, lead⟩ | ⟨n, h, op, site⟩ | ⟨h, f, j⟩ | ⟨h, x⟩ | x | n <;> simp only [real] at g
  · cases g; split <;> exact a
  · cases g; split
    · rename_i e
      obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      exact a.set rfl (.opened e)
    · exact a
  · cases g; split
    · rename_i t c e
      obtain ⟨t', e, e'⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e'
      split
      · exact a.enter (a _ _ e) fun _ y => (a _ _ e).start (Impl.Tok.Engine.val_some.1 y)
      · exact a
    · exact a
  · split at g
    · rename_i t io c e
      obtain ⟨t', e, e'⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, -, e'⟩ := Option.bind_eq_some_iff.1 e'
      obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e'
      split_ifs at g
      · cases g; exact a
      · obtain ⟨y, g', rfl⟩ := Comp.gives_map.1 g
        rw [(a _ _ e).loop] at g'
        refine Arisen.enter ?_ (a _ _ e) fun _ z => work_reach (fun _ v => (a _ _ e).resume v) (z ▸ g')
        exact a
    · cases g; exact a
  all_goals cases g; exact a

theorem real_go (r : Bound D P k I code N w g s) (re : Arisen k I code w) (hN : N < 2 ^ 63) (h x) :
    Bis (Goal (D := D) (P := P) (k := k) (I := I) (code := code) (N + 18)) (real (M := M) F l D P k ok I code (.go h x) w)
      (below l k I code (hall F l D P ok (.go h x) g) s) := by
  have r' := r.more (Nat.le_add_right N 18)
  rcases ht : w.tabs h with _ | t
  · simp only [real, hall, ht, (r.free h ht).1, Option.bind_none]; exact .pure ⟨rfl, r'⟩
  obtain ⟨c, hc, o, dd, i₁, i₂, cf, lead, no, c₀, e, mk, lv⟩ := r.tab h t ht
  rw [o] at e lv
  obtain ⟨e₁, e₂, e₃, c₁, bo, sk⟩ := (r.user _).set e
  obtain rfl : c₀ = c₁ := Option.some.inj (mk.symm.trans bo.made)
  simp only [real, hall, ht, Option.mem_def.1 hc, Option.bind_some, o, e, e₁, Option.map_some]
  by_cases id : c.stage = .idle
  · simp only [i₁ id, Option.bind_none]; rw [if_pos (Or.inl id)]; exact .pure ⟨rfl, r'⟩
  have nd : c.dead = false := Bool.eq_false_iff.2 (mt i₂ id)
  obtain ⟨st, ac⟩ := lv nd
  obtain ⟨io, a, td, ac⟩ := ac id
  simp only [td, Option.bind_some, o, (re h t ht).loop]
  rw [← r.now.1]
  by_cases q : 300 < x.jitter ∨ c.stage = .list ∧ ¬ F.Admits w.now x
  · rw [if_pos (Or.inr q), if_pos (q.imp_right fun y => ⟨by rw [ac.io]; simp only [y.1, ioOf], y.2⟩)]
    exact .pure ⟨rfl, r'⟩
  rw [if_neg (not_or.2 ⟨id, q⟩), if_neg fun y => q (y.imp_right fun y => ⟨by
    have := y.1
    rw [ac.io] at this
    revert this
    cases c.stage <;> first | exact fun _ => rfl | (cases a <;> simp [ioOf]), y.2⟩)]
  have ck := clock r.now.2.2 lead.isLt (j := x.jitter) (by omega)
  exact At'.answer (l := l) ⟨r, ⟨o, dd.trans nd, nd⟩, ⟨e, e₁, e₂, e₃⟩, (r.user _).1, bo, sk, st, ac, ⟨r.now.2.1 ▸ ck.2.1, ck.2.2⟩, hN⟩ x

theorem real_start (r : Bound D P k I code N w g s) (hN : N < 2 ^ 63) (h f j) :
    Bis (Goal (D := D) (P := P) (k := k) (I := I) (code := code) (N + 1)) (real (M := M) F l D P k ok I code (.start h f j) w)
      (below l k I code (hall F l D P ok (.start h f j) g) s) := by
  have le := Nat.le_add_right N 1
  have r' := r.more le
  rcases ht : w.tabs h with _ | t
  · simp only [real, hall, ht, (r.free h ht).1, Option.bind_none]; exact .pure ⟨rfl, r'⟩
  obtain ⟨c, hc, TR⟩ := r.tab h t ht
  obtain ⟨o, dd, i₁, i₂, cf, lead, no, c₀, e, mk, lv⟩ := id TR
  rw [o] at e lv TR
  obtain ⟨e₁, e₂, e₃, c₁, bo, sk⟩ := (r.user _).set e
  obtain rfl : c₀ = c₁ := Option.some.inj (mk.symm.trans bo.made)
  simp only [real, hall, ht, Option.mem_def.1 hc, Option.bind_some, o, e, e₁, Option.map_some]
  rw [← r.now.1]
  by_cases nd : c.dead = false
  swap
  · rw [if_neg fun x => nd (dd.symm.trans x.2.2.2), if_pos fun x => nd x.2.2.2]; exact .pure ⟨rfl, r'⟩
  obtain ⟨st, ac⟩ := lv nd
  have ti : t.todo = none ↔ c.stage = .idle := ⟨fun x => by_contra fun y => (by obtain ⟨_, _, z, -⟩ := ac y; cases x.symm.trans z), i₁⟩
  rw [st.same.op, dd]
  by_cases q : j ≤ 300 ∧ Within l D w.now.1 ∧ (c.stage = .idle ∨ c.op = 0#u8) ∧ c.dead = false
  swap
  · rw [if_pos q, if_neg fun y => q (by rwa [ti] at y)]; exact .pure ⟨rfl, r'⟩
  rw [if_neg (not_not.2 q), if_pos (by rwa [ti])]
  obtain ⟨ck₁, ck₂, ck₃⟩ := clock r.now.2.2 lead.isLt q.1
  generalize reading w.now.1 lead j = now at *
  have ad := admit_spec bo.sound t.d.clerk f now
  simp only [bo.period, st.same.op, st.same.started] at ad
  have pu {t' c' us sh} (e' : t'.owner = c.owner) (a₁ : ∀ j ≠ c.owner, us j = s.1 j) {i} (a₂ : Alone (s.1 c.owner) (us c.owner) (3 * h + i)) (i3 : i < 3)
      (a₃ : Shared.time sh = s.2.time ∧ sh.users = s.2.users) (Tb : TRel k I code (N + 1) (some (cf, lead, no)) (seats (us c.owner) h) t' c') :
      Bound D P k I code (N + 1) { w with tabs := Function.update w.tabs h (some t') } (g.set h c') (us, sh) :=
    r.put le rfl rfl e' (fun j q => ⟨rfl, rfl, a₁ j q⟩) rfl (fun j q => a₂.tabs j (by omega)) ⟨rfl, rfl, a₃.1⟩ ⟨rfl, rfl, a₃.2⟩ r.keys
      (((r.user _).more le).alone a₂) (e ▸ Tb)
  unfold desk.start
  rw [st.kept.2]
  split at ad <;> rename_i z
  · have id : c.stage = .idle := q.2.2.1.resolve_right fun y => by simp [y] at z
    rw [if_pos z, ad]
    simp only [bind_tc_ok, uncurry, Bool.false_eq_true, if_false, Impl.Tok.Engine.val_ok, enter_some, below_pure,
      show news P t.d.client.at t.d.client.at = none by cases t.d.client.at <;> rfl]
    refine .pure ⟨rfl, ?_⟩
    have := pu (t' := { t with todo := none, dead := false }) (c' := c) (sh := s.2) o (fun _ _ => rfl) (i := 0) ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      (by omega) ⟨rfl, rfl⟩ (by rw [← i₁ id, ← nd, ← dd, ← e]; exact TR.more le)
    rwa [show g.set h c = g by simp [Hall.set, ← Option.mem_def.1 hc]] at this
  obtain ⟨sh, hs, ad⟩ := ad
  rw [if_neg z, ad]
  have mf := made_facts k I code mk
  have s3 := st.small.1
  have cur := st.cur
  rw [seats_shelf _ _ s3] at cur
  have sw : (((s.1 c.owner).whole.seats true (3 * h + c.shelf)).mem.shown = t.d.client.memory.shown) := by
    simp only [User.whole]
    rcases y : (s.1 c.owner).tabs true (3 * h + c.shelf) with _ | y' <;> rw [y] at cur
    · exact (cur.2.1 ▸ mf.2.1.1).symm
    · exact congrArg (·.memory.shown) cur
  simp only [bind_tc_ok, uncurry, if_true, below_bind, below_whole, pure_bind, below_send, sw, bind_map_left, below_pure]
  generalize hi : (if c.op = 3#u8 then _ else if c.op = 1#u8 then _ else if t.d.client.memory.shown then c.shelf else _ : ℕ) = i
  have i3 : i < 3 := by
    subst hi; split_ifs with a b d
    · by_contra y; exact z (.inr (.inr ⟨a, fun p => y p.2⟩))
    all_goals omega
  have ba : t.d.client.memory.shown = false ∨ c.op ≠ 0#u8 → Base c₀ t.d.client := fun y => by
    by_cases p : c.op = 0#u8
    · exact (st.fresh.1 p).resolve_left (by simpa [p] using y)
    · exact st.fresh.2 (Bool.eq_false_iff.2 fun y => z (.inl ⟨y, p⟩))
  have un : c.op ≠ 0#u8 → t.d.client.memory.shown = false := fun y => (ba (.inr y)).2.1 ▸ mf.2.1.1
  have mv : i = c.shelf ∨ Base c₀ t.d.client := by
    cases y : t.d.client.memory.shown
    · exact .inr (ba (.inl y))
    · have : c.op = 0#u8 := by_contra fun p => by cases (un p).symm.trans y
      simp [← hi, this, y]
  obtain ⟨x, x₁, x₂, x₃⟩ : ∃ x, (((s.1 c.owner).tabs true (3 * h + i)).map (·.now) <|> made I code k cf (secret cf no)) = some x ∧
      engine.begin x c.op f c.site.deref now = engine.begin t.d.client c.op f c.site.deref now ∧
      ∀ y < 3, y ≠ i → ∀ v ∈ seats (s.1 c.owner) h y, Base c₀ v.now := by
    have ot : ∀ y < 3, y ≠ i → ∀ v ∈ seats (s.1 c.owner) h y, Base c₀ v.now := fun y lt ne v hv => by
      by_cases p : y = c.shelf
      · subst p
        rw [seats_shelf _ _ s3] at hv
        rw [Option.mem_def.1 hv] at cur
        exact (show v.now = _ from cur) ▸ mv.resolve_left ne.symm
      · exact st.others y lt p v hv
    rcases y : (s.1 c.owner).tabs true (3 * h + i) with _ | v
    · refine ⟨c₀, by simp [mk], (Base.begin (mv.elim (fun p => by rw [← p, y] at cur; exact cur) id) ..).symm, ot⟩
    · refine ⟨v.now, rfl, ?_, ot⟩
      by_cases p : i = c.shelf
      · rw [← p, y] at cur; rw [show v.now = _ from cur]
      · rw [(st.others i i3 p v (by rw [seats_shelf _ _ i3]; exact y)).begin, (mv.resolve_left p).begin]
  have sr : Starts l now := by have := q.2.1; have := bo.lead; unfold Starts; unfold Within at *; omega
  simp only [client, e₂, e₃, Option.bind_some, r.now.2.1, ck₂, sr, and_self, if_true, x₁, x₂, pure_bind, st.kept.1]
  have al := enter_alone (s.1 c.owner) (3 * h + i) { now := x } now (engine.begin t.d.client c.op f c.site.deref now)
  have bf := begin_facts t.d.client c.op f c.site.deref now
  rcases hr : val (engine.begin t.d.client c.op f c.site.deref now) with _ | ⟨a, cl⟩
  · simp only [Impl.Tok.Engine.val_bind, hr, Option.bind_none, World.enter]
    have : ((s.1 c.owner).enter true (3 * h + i) { now := x } now
      (engine.begin t.d.client c.op f c.site.deref now)).1.head? = none := by simp [User.enter, hr]
    rw [this]
    exact .pure ⟨rfl, pu o (fun j q => Function.update_of_ne q ..) (by simpa using al) i3 ⟨rfl, rfl⟩ (lost mk o rfl)⟩
  rw [Impl.Tok.Engine.val_some.1 hr] at al bf ⊢
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := bf _ rfl
  dsimp only at b₁ b₂ b₃ b₄ b₅ b₆ b₇
  let c₁ : Clerk := { c with started := true, began := now.val, shelf := i }
  have sm : Same { t.d.clerk with started := true, shelf := sh, began := now } c₁ := ⟨st.same.1, rfl, rfl, st.same.4, st.same.5⟩
  obtain ⟨la, hl, pl⟩ := plan_eq sm a (d := false) (d' := false) (fun _ => rfl) ck₃ ck₃
  have cc : cl.config = completed cf := b₂.trans st.kept.2
  have en : (s.1 c.owner).enter true (3 * h + i) { now := x } now (.ok (a, cl)) = ([Ind.shown a], { s.1 c.owner with
      tabs := put (s.1 c.owner).tabs true (3 * h + i) (some ⟨cl, if ended a then none else some a, now.val, false, []⟩) }) := by
    simp [User.enter, Impl.Tok.Engine.val_ok]
  rw [en] at al ⊢
  have v := st.small.2.2
  have ot : ∀ y < 3, y ≠ i → ∀ v ∈ seats { s.1 c.owner with
      tabs := put (s.1 c.owner).tabs true (3 * h + i) (some ⟨cl, if ended a then none else some a, now.val, false, []⟩) } h y, Base c₀ v.now :=
    fun y lt ne => by rw [seats_shelf _ _ lt, al.tabs _ (by omega), ← seats_shelf _ _ lt]; exact x₃ y lt ne
  have shi : ended a = false → sh.val = i := fun y => by
    rw [hs, ← hi]
    split_ifs with p q u
    · rfl
    · rfl
    · cases y.symm.trans ((b₆ (by_contra fun e => by cases (un e).symm.trans u)).2 u).2
    · rfl
  have nw := news_none (P := P) (a := t.d.client.at) b₅
  simp only [bind_tc_ok, uncurry, st.same.op] at pl ⊢
  simp only [pl, bind_tc_ok, b₄, Bool.false_eq_true, if_false, List.head?_cons, Option.elim_some, Option.bind_some, recs, nums]
  by_cases o3 : c.op = 3#u8
  · obtain rfl := b₇ o3
    simp only [if_pos o3, bind_tc_ok]
    rw [emit_eq I _ (s := .barring) rfl (cc ▸ bo.sound) ck₃ (by have := st.same.5; dsimp only; omega), Impl.Tok.Engine.val_ok, enter_some, nw]
    have se : ∀ kk, seen now (ioOf cl.config kk (.Read 2#u8) .barring) = some (.put 5) := fun kk => by
      simp [ioOf, seen, ← vV_eq, cc, (name_eq bo.sound _ _).2, nameB]
    simp only [se]
    refine .pure ⟨rfl, pu o (fun j q => Function.update_of_ne q ..) (by simpa using al) i3 ⟨rfl, rfl⟩ ?_⟩
    simp only [Function.update_self]
    have tb := (seats_shelf { s.1 c.owner with
      tabs := put (s.1 c.owner).tabs true (3 * h + i) (some ⟨cl, some (.Read 2#u8), now.val, false, []⟩) } h i3).trans (put_self (s.1 c.owner).tabs true (3 * h + i) _)
    refine ⟨o, rfl, nofun, nofun, cf, lead, no, c₀, rfl, mk, fun _ => ⟨⟨⟨rfl, cc⟩, ⟨rfl, rfl, rfl, sm.4, sm.5⟩, ⟨i3, ck₃, v.trans le⟩,
      ot, ?_, (fun y => by cases o3.symm.trans y), nofun⟩, fun _ => ⟨_, .Read 2#u8, rfl, by rw [cc], ⟨rfl, fun _ => rfl⟩, ⟨rfl, hl⟩, b₁, rfl,
      ⟨rfl, fun y => by cases o3.symm.trans y⟩, fun _ => ⟨shi rfl, _, tb, rfl, b₃.symm, nofun⟩, nofun⟩⟩⟩
    exact (congrArg (Option.elim · _ _) tb).mpr rfl
  · simp only [if_neg o3, bind_tc_ok]
    rw [emit_eq I _ (s := (c₁.plan (Ind.shown a) false now.val).stage) rfl (cc ▸ bo.sound) ck₃ (by have := st.same.5; dsimp only; omega),
      Impl.Tok.Engine.val_ok, enter_some, nw]
    let sg := (c₁.plan (Ind.shown a) false now.val).stage
    let kk : desk.Clerk := { t.d.clerk with op := c.op, started := true, shelf := sh, began := now, last := la, stage := stg sg }
    have := settled (N := N + 1) (t := t) (lead := lead) (c := c₁) (d := { t.d with clerk := { t.d.clerk with started := true, shelf := sh, began := now } })
      (dr := false) (h := h) (a := a) (now := now) (io := ioOf cl.config kk a sg)
      (d' := ⟨cl, c.site, kk, if sg = .idle ∨ sg = .pass then .List else a⟩) (u := { s.1 c.owner with
        tabs := put (s.1 c.owner).tabs true (3 * h + i) (some ⟨cl, if ended a then none else some a, now.val, false, []⟩) }) mk bo.sound
      ⟨⟨_, put_self (s.1 c.owner).tabs true (3 * h + i) _, rfl, rfl, rfl, b₃.symm⟩, b₄, b₁, b₂, ⟨st.kept.1.symm, rfl⟩, ⟨rfl, rfl, rfl, sm.4, sm.5⟩, by simp only [b₃]; exact hl, by simp only [b₃]; rfl,
        by simp only [b₃, ← b₂]; rfl, fun p q => by simp only [b₃] at p q; exact if_neg (not_or.2 ⟨p, q⟩)⟩
      st.kept ⟨i3, ck₃, v.trans le⟩ ot rfl (fun y => by
        cases p : t.d.client.memory.shown
        · have bs := ba (.inl p)
          have e := Base.begin bs c.op f c.site.deref now
          obtain ⟨-, -, -, -, -, q, -⟩ := begin_facts c₀ c.op f c.site.deref now _ (e.symm.trans (Impl.Tok.Engine.val_some.1 hr))
          exact (q y).1 mf.2.1
        · exact .inl ((b₆ y).2 p).1) shi (fun _ => b₃.symm) o
    exact .pure ⟨this.1, pu o (fun j q => Function.update_of_ne q ..) (by simpa using al) i3 ⟨rfl, rfl⟩ (by simp only [Function.update_self]; exact this.2)⟩

omit [sylvanite_core.Hasher] in
theorem URel.mem {wu gu} {u : Ind.User K St} (h : URel D P k I code N wu gu u) (nw t) :
    wu.cfg.map (fun c => (c.1, wu.mem P nw t c)) = gu.cfg.map fun c => (c.1, gu.mem P u.whole nw t c) := by
  obtain ⟨p, q, -⟩ | ⟨c, lead, no, c₀, p, q, -, -, b, S⟩ := h.2
  · rw [p, q]; rfl
  have n (r) (x : ℕ) : (val (desk.name (completed c) r ⟨.ofNat 8 (x % 3)⟩)).elim [] vV = nameB (completed c) r ⟨.ofNat 8 (x % 3)⟩ := by
    rw [(name_eq b.sound ..).1, Impl.Tok.Engine.val_ok]; exact (name_eq b.sound ..).2
  have v (x : ℕ) : (⟨.ofNat 8 (x % 3)⟩ : U8).val = x % 3 := Nat.mod_eq_of_lt (by omega)
  have sh (x : ℕ) := (S.shelf ⟨.ofNat 8 (x % 3)⟩ (by rw [v]; omega)).trans (congrArg _ (v x))
  have le : (getBe 8 ((enc gu.lease).drop 8)).elim 0 (·.1) = gu.lease.2 := by
    unfold enc; split
    · simp [*]; rfl
    · rw [List.drop_left' (by simp), ← List.append_nil (be 8 _), (reads_getBe 8).enc S.small.2.1]; rfl
  simp only [p, q, Option.map_some, User.mem, Shelf.mem, n, sh, h.1, User.whole, nameB_zero _ _ (show (0#u8 : U8) ≠ 2#u8 by decide),
    nameB_zero _ _ (show (4#u8 : U8) ≠ 2#u8 by decide), S.lease, le, S.recs 0#u8 (by decide) (by decide)]
  rfl

theorem real_step (r : Bound D P k I code N w g s) (re : Arisen k I code w) (hN : N < 2 ^ 63) (q : Query Λ) :
    Bis (fun o o' => o.1 = o'.1.1 ∧ Bound D P k I code (N + cost q) o.2 o'.1.2 o'.2) (real (M := M) F l D P k ok I code q w)
      (below l k I code (hall F l D P ok q g) s) := by
  rcases q with ⟨n, c, lead⟩ | ⟨n, h, op, site⟩ | ⟨h, f, j⟩ | ⟨h, x⟩ | x | n
  · simp only [real, hall]
    rw [← r.count.1]
    have oe := opened_eq k I code c w.count 0#u8 (.new _)
    obtain ⟨p, q, u₁, u₂, u₃⟩ | ⟨_, _, _, _, p, q, -⟩ := (r.user n).2
    swap
    · rw [if_neg fun y => (by cases p.symm.trans y.1), if_neg fun y => by cases q.symm.trans y.1]; exact .pure ⟨rfl, r⟩
    by_cases z : Fits l D P ok w.count c lead ∧ val (desk.roomy c) = some true
    swap
    · rw [if_neg fun y => z ⟨y.2.1, by_contra fun e => by have := y.2.2; rw [oe, if_neg fun x => e x.1] at this; cases this⟩, if_neg fun y => z y.2]; exact .pure ⟨rfl, r⟩
    rw [if_pos ⟨z.2, by simp⟩] at oe
    rw [if_pos (And.intro q z), below_map, below_send, Functor.map_map]
    have al : Allowed l (fun _ => True) s.2.users c := ⟨r.count.2 ▸ z.1.1, z.1.2.1, trivial⟩
    simp only [client]
    rcases mk : made I code k c (secret c w.count) with _ | c₀
    · rw [if_neg fun y => (by have := y.2.2; rw [oe, mk] at this; cases this), if_neg fun y => by
        obtain ⟨_, y⟩ := Option.isSome_iff_exists.1 y.2.2
        have := (made_facts k I code y).2.2.2.2 (secret c w.count); simp [mk] at this]
      simp only [Function.update_eq_self, map_pure]
      exact .pure ⟨rfl, r⟩
    have mf := made_facts k I code mk
    rw [if_pos ⟨p, z.1, by rw [oe, mk]; rfl⟩, if_pos ⟨u₁, al, mf.2.2.2.2 _⟩, map_pure]
    simp only [Ind.ack, List.head?_cons, Option.isSome_some, if_true, cost, Nat.add_zero]
    refine .pure ⟨rfl, r.now, ⟨rfl, congrArg (· + 1) r.count.2⟩, r.keys, fun m => ?_, fun h e => ⟨(r.free h e).1, fun m y => ?_⟩, fun h t e => ?_⟩
    · by_cases e : m = n
      · subst e
        simp only [Hall.store, Function.update_self]
        exact ⟨rfl, .inr ⟨c, lead, w.count, c₀, rfl, rfl, rfl, r.count.2, ⟨mk, z.2, sound_of mf.2.2.1 mf.2.2.2.1 z.2, mf.2.2.2.1 ▸ z.1.2.2.2.2.2,
          z.1.2.2.2.1⟩, fun y _ _ => (u₂ y).symm, fun y _ => (u₃ _).symm, rfl, ⟨Nat.zero_le _, Nat.two_pow_pos _, fun _ => rfl⟩, rfl⟩⟩
      · simpa [Hall.store, Function.update_of_ne e] using r.user m
    · by_cases e' : m = n
      · subst e'; simpa [seats] using (r.free h e).2 m y
      · simpa [Function.update_of_ne e'] using (r.free h e).2 m y
    · obtain ⟨c', a, b⟩ := r.tab h t e
      have ne : t.owner ≠ n := fun y => by obtain ⟨-, -, -, -, _, _, _, _, z, -⟩ := b; cases (y ▸ p).symm.trans z
      exact ⟨c', a, by simpa [Function.update_of_ne ne] using b⟩
  · simp only [real, hall, below_pure]
    rcases ht : w.tabs h with _ | t
    swap
    · obtain ⟨c, a, -⟩ := r.tab h t ht
      simp only [Option.mem_def.1 a, reduceCtorEq, false_and, if_false]; exact .pure ⟨rfl, r⟩
    obtain ⟨p, q, -⟩ | ⟨c, lead, no, c₀, p, q, -, -, b, -⟩ := (r.user n).2
    · simp only [p, q, Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_and, and_false, if_false]; exact .pure ⟨rfl, r⟩
    simp only [p, q, (r.free h ht).1, Option.bind_some, opened_eq, b.roomy, b.made, Option.isSome_some, true_and, Option.map_some]
    by_cases z : op ∈ [0#u8, 1#u8, 3#u8]
    swap
    · simp only [z, if_false]; exact .pure ⟨rfl, r⟩
    simp only [z, if_true]
    have fr := (r.free h ht).2 n
    have mf := made_facts k I code b.made
    exact .pure ⟨rfl, r.put le_rfl rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ r.keys (r.user n)
      ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, c, lead, no, c₀, p, b.made, fun _ => ⟨⟨⟨rfl, mf.1⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ⟨Nat.zero_lt_succ _, Nat.two_pow_pos _, Nat.zero_le _⟩, (fun x _ _ y e => by cases (fr x).symm.trans e), (by rw [fr]; exact ⟨rfl, rfl, rfl⟩),
        fun _ => .inr ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun x => (x rfl).elim⟩⟩⟩
  · exact real_start r hN h f j
  · exact real_go r re hN h x
  · have pa : w.now.1 ≤ (F.pass x w.now).1 ∧ (F.pass x w.now).1 < 2 ^ 62 := by
      have := r.now.2.2
      rcases x with t | x <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr]
      · split <;> omega
      · omega
    simp only [real, hall, below_map, r.keys.1]
    rw [← r.now.1]
    unfold below
    erw [wrap_call]
    exact .pure ⟨rfl, { r with now := ⟨rfl, by change max s.2.time _ = _; rw [r.now.2.1]; exact max_eq_right pa.1, pa.2⟩, keys := ⟨rfl, r.keys.2⟩ }⟩
  · simp only [real, hall, below_map, below_whole, map_pure, (r.user n).mem, r.now.1, r.keys.2]
    exact .pure ⟨rfl, r⟩

omit [sylvanite_core.Hasher] [Secrets] in
theorem plays : Plays := by
  intro Q R M T K St Sk E α Λ F l D P k ok I code _ _ A m hA hm
  simp only [play, Machine.play, coarse, wrap_map, wrap_wrap, Functor.map_map]
  refine ((Visits.wrap_counted (B := m) (fun N (x : World Λ K St) (y : Hall Λ × Below K St) =>
    Bound D P k I code N x y.1 y.2 ∧ Arisen k I code x)
    (fun q N x y hN r => ?_) hA (N := 0) (by omega) ?_).map (Ψ := Eq) fun _ _ e => e).eq
  · exact ((real_step r.1 r.2 (by omega) q).left fun _ => r.2.step q).map_right fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩
  · exact ⟨⟨⟨rfl, rfl, Nat.two_pow_pos _⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ => ⟨rfl, .inl ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩,
      fun _ _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ e => by cases e⟩, fun _ _ e => by cases e⟩

end Sylvanite.Tok.Desk
