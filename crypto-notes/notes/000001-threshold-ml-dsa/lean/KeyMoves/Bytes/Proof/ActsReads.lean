import KeyMoves.Bytes.Proof.RunKit
import KeyMoves.Bytes.Proof.PlanKeeps
import KeyMoves.Proof.SetupRuns
import KeyMoves.Proof.Through

/-! # Bytes and symbols: the reads of the signer in the ideal world -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}

/-- What a line wrote at Accept lies under the name of its task. -/
theorem accepted_named {D : Design (On T)} {C k st tr su j y} (h : Trace D C k (st :: tr)) (e : st.past.accepted su j = some y) :
    (∃ heard list, su = KeyMoves.suOf D y.K y.kind y.L heard list) ∧ (D.forest y.K y.kind y.L).Fits D y.L y.K y.kind := by
  obtain ⟨p, n, r, list, K, kind, I, was, step, invite, rfl, -, rfl, -⟩ := h.accepted_from e
  have s := (h.fine was.cons).sets (by omega) invite
  obtain ⟨heard, name⟩ := s.name
  exact ⟨⟨heard, list, by rw [name]; rfl⟩, s.fits⟩
namespace Case
variable {X : Case F} {C : Picks (On T)} {k : ℕ → T.V} {S : Term T → Prop} {u v : Store F} {b : Book F} {s s' : State (On T)} {tr : List (State (On T))}
  {m m' : KeyMoves.Named (On T)} {d n j : ℕ}
theorem rel_getD {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} (h : Option.Rel R x y) {a c} (e : R a c) : R (x.getD a) (y.getD c) := by
  cases h
  exacts [‹_›, e]
theorem read_seed [Easy S] {k k' use use' U} (hk : X.Key u.book k k') (e : X.Name u.book d n) (hu : X.Stays u.book (·.use X.G use) use') :
    X.Gives S u (Bytes.value k (.seed d U use)) (X.t (some k', X.G.H (.seed n U use'))) fun _ => True :=
  value_gives (fun b le g => by simp only [Book.word, (e b le g :), (hu b le g :)]) (under_plain hk (by simp [Scene.aim]) (by simp [Scene.paired]))
/-- The seeds that are named for a set-up, and those of its members. -/
theorem reads_seeds (h : X.Base C k u s s' tr) (nm : X.Named u.book m m') (e : X.Name u.book d n) {p a c} (held : (s'.place p).setups n = some c)
    (r : X.Setup u.book j a c) : let x := (m.seeds d).getD (namedSeeds X.G.P F s d a); let y := (m'.seeds n).getD (KeyMoves.namedSeeds X.G.D s' n c)
    X.Seeds u.book n x y ∧ ∀ W ∈ (F.design.forest a.K a.kind a.L).family, X.Key u.book (x W) (y W) := by
  obtain ⟨_, -, acc⟩ := h.trace.setup_held X.G.H_inj (.head _) held
  obtain ⟨⟨heard, list, name⟩, fits⟩ := accepted_named h.trace acc
  have all : X.Seeds u.book n ((m.seeds d).getD (namedSeeds X.G.P F s d a)) ((m'.seeds n).getD (KeyMoves.namedSeeds X.G.D s' n c)) := by
    refine rel_getD (nm.seeds.rel d n e) fun K kind L g l e' W hW => ?_
    simp only [namedSeeds, KeyMoves.namedSeeds, r.K, r.L, Scene.com_bad]
    rcases hd : (rising (a.L \ (bad X.G.P F a.K ∪ W))).head? with _ | i
    · exact stays_zero h.zero.1
    have out : i ∉ W := fun o => (mem_sdiff.1 (mem_rising.1 (List.mem_of_mem_head? hd))).2 (mem_union_right _ o)
    have q := (h.rel.accepted i).rel d n e
    simp only [Option.bind_some]
    generalize s.past.accepted d i = x, ey : s'.past.accepted n i = y at q
    cases q with
    | none => exact stays_zero h.zero.1
    | some q =>
      obtain ⟨⟨g', l', e''⟩, -⟩ := accepted_named h.trace ey
      have := e'.symm.trans e''
      simp only [KeyMoves.suOf, Scene.D_H, X.G.H_inj.eq_iff, Word.su.injEq, Word.rid.injEq, Task.setup.injEq] at this
      obtain ⟨⟨⟨rfl, rfl, rfl⟩, -⟩, -⟩ := this
      exact q.node W (by simpa only [q.K, q.kind, q.L, Scene.com_forest] using hW) out
  refine ⟨all, fun W hW => all _ _ _ heard list name W (fits.2.2.2.2.2.1 W ?_)⟩
  simpa only [r.K, r.kind, r.L, Scene.com_forest] using hW
/-- The cell under a salt. -/
theorem reads_bound (h : X.Base C k u s s' tr) {x y} (e : u.book.Has (.key (.prf x y))) : s.bound.lookup (X.own (.prf x y)) = s'.bound.lookup (.prf x y) := by
  have a := key_of e h.wf.fit
  have := h.rel.bound
  generalize s.bound = l, s'.bound = l' at this
  induction this with
  | nil => rfl
  | @cons z z' l l' q _ ih =>
    obtain ⟨c, _⟩ := z; obtain ⟨c', _⟩ := z'
    obtain ⟨q, rfl⟩ := q
    have : X.own (.prf x y) = c ↔ .prf x y = c' := by
      refine ⟨fun t => Stays.unique a (t ▸ q) h.fine, fun t => ?_⟩
      have := (Stays.iff (φ := fun b => b.key X.G) a q h.fine h.fine.key_inj).2 t
      cases c <;> first | exact congrArg _ this | cases t.trans (Stays.unique q (stays_zero h.zero.1) h.fine)
    simp only [List.lookup_cons, ih, beq_eq_decide, this]
theorem reads_points [Easy S] (hS : ∀ {v}, X.Next S u v → X.Base C k v s s' tr) (hC : PicksOk F X.G.P C) {K G G' row row'} (ok : Admissible X.G.P F K)
    (g : G'.key = G.key) (r : X.Stored u.book row row') :
    X.Gives S u (namedPoints X.G.P C s K G row) (KeyMoves.namedPoints (T := On T) X.G.D (X.G.picks C) s' (X.G.com K) G' row') fun _ => True := .intro fun w f => by
  have h := hS (.refl w f.toGood)
  obtain ⟨_, x⟩ := row; obtain ⟨_, y⟩ := row'
  obtain ⟨-, r⟩ := r
  cases r with
  | none =>
    refine (Gives.pure trivial).eq (funext fun i => ?_)
    have := h.rel.births G.key
    simp only [KeyMoves.namedPoints, Scene.picks_plus, ite_not, g]
    generalize s.births G.key = x, s'.births G.key = y at this
    cases this with
    | none => rfl
    | some q => rw [← q _ le_rfl f]; rfl
  | @some x y r =>
    obtain ⟨_, x⟩ := x; obtain ⟨_, y⟩ := y
    have e := r.2 _ le_rfl f
    let salt (z : ℕ × ℕ) := KeyMoves.saltOf X.G.D (((owner X.G.P F K z.2).map (·.val)).getD 0) y.rid (X.G.com K) z.1
    refine (Gives.mapM (j := fun z => (z, (s'.bound.lookup (salt z)).getD 0)) (fun _ => Up.true) fun v n z _ =>
      (saltOf_gives (Stays.up (fun c l f => congrArg (·.rid) (r.2 c l f)) n.le)).bind fun v' n' q =>
        (Gives.pure trivial).eq (congrArg (fun o : Option _ => (z, o.getD 0)) (reads_bound (hS (n.trans n')) q))).bind fun _ _ _ => (Gives.pure trivial).eq (funext fun i => ?_)
    simp only [KeyMoves.namedPoints, Scene.picks_plus, ite_not, Scene.com_f]
    subst e
    split <;> rename_i hi; swap; · rfl
    refine congrArg (fun z : Cell (On T) => x.offset + z.1) (Rings.through_congr _ (fun l hl => ?_) _)
    have m : (i, l) ∈ (rising (C.plus K)).flatMap fun u => (rising (least (K.f + 1) (x.set \ C.plus K))).map (u, ·) := by
      simpa [mem_rising] using ⟨hi, hl⟩
    obtain ⟨z, lz⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨_, List.mem_map_of_mem (f := fun z => (z, (s'.bound.lookup (salt z)).getD 0)) m, by simp⟩ :
      (List.lookup (i, l) _).isSome)
    obtain ⟨_, -, e⟩ := List.mem_map.1 (mem_of_lookup lz)
    cases e
    rw [lz]
    rcases o : owner X.G.P F K l with _ | q
    · have : K.line l = none := by
        by_contra t
        obtain ⟨z, t⟩ := Option.ne_none_iff_exists'.1 t
        exact (mem_sdiff.1 (least_subset _ _ hl)).2 ((hC.plus K ok).1 (mem_filter.2 ⟨Com.mem_all_of_line t, by simp [t], o⟩))
      simp only [salt, o, Scene.com_line, this]; rfl
    · simp only [salt, o, X.G.owner_iff.1 o]; rfl
end Case
open Case
variable (X : Case F) (C : Picks (On T)) (i : Bool)

theorem read_point (hC : PicksOk F X.G.P C) (p R) : X.ReadOk C (.point p R) := fun k u s s' m m' tr b₀ ev st nm => by
  have e := st.kept.name
  simp only [idealStep, KeyMoves.idealStep, Book.act, val_bind, val_some?, val_pure]
  refine (member_sim st.base.rel).bind fun u₁ ⟨K, j, G⟩ ⟨K', j', G'⟩ _ n₁ ⟨a, c, sits, _, _, g⟩ => ?_
  dsimp only at a c sits g ⊢
  subst a c
  have g : G'.key = G.key := (congrArg (·.key) (g _ le_rfl st.base.fine)).symm
  refine (Sim.need (lookup_rel (st.base.rel.place p).rows st.base.fine e)).bind fun u₂ row row' _ n₂ r => ?_
  have n := n₁.trans n₂
  refine Sim.given (reads_points (fun n' => st.base.next (n.trans n')) hC (X.G.com_admissible.1 (st.base.trace.seat_ok (.head _) sits.seat').2.2.2) g
    (r.up n.le)) fun v n₃ _ => ?_
  have n := n.trans n₃
  have y := rel_getD (nm.points.rel _ _ e) (rfl : KeyMoves.namedPoints (T := On T) X.G.D (X.G.picks C) s' (X.G.com K) G' row' = _)
  exact .pure ⟨by simp only [y, g, Scene.picks_plus]; rfl, rfl, rfl, rfl,
    { nm.up n.fine n.le with points := (nm.up n.fine n.le).points.update n.fine (e.up n.le) (.some y) }⟩
theorem read_piece (_ : PicksOk F X.G.P C) (p d U) : X.ReadOk C (.piece p d U) := fun k u s s' m m' tr b₀ ev st nm => by
  have e := st.kept.name
  simp only [idealStep, KeyMoves.idealStep, Book.act, val_bind, val_some?, val_pure]
  refine (member_sim st.base.rel).bind fun u₁ ⟨K, j, G⟩ ⟨_, _, G'⟩ _ n₁ ⟨_, _, _, _, _, g⟩ => ?_
  have g : G'.key = G.key := (congrArg (·.key) (g _ le_rfl st.base.fine)).symm
  refine (Sim.need ((st.base.rel.place p).works.rel _ _ e)).bind fun u₂ w w' _ n₂ r =>
    (seedAt_sim st.base.rel st.base.fine r.1).bind fun u₃ ⟨a, y⟩ ⟨c, y'⟩ _ n₃ ⟨_, _, _, _, held, q, ey, ef, _⟩ => ?_
  dsimp only at held q ey ef ⊢
  subst ey ef
  have n := (n₁.trans n₂).trans n₃
  obtain ⟨all, keys⟩ := reads_seeds st.base nm r.1 held q
  rw [val_mapM _ _ _ (fun W => (W, (X.t (some ((m'.seeds w'.su).getD (KeyMoves.namedSeeds X.G.D s' w'.su c) W), X.G.H (.seed w'.su W w'.use))).1.1)) fun _ _ => rfl]
  simp only [q.K, q.kind, q.L, Scene.picks_star, Option.bind_some]
  refine Sim.given (Gives.mapM (fun _ => Up.true) fun v n₄ W hW => (read_seed ((keys W (Layout.mem_members.1 (List.mem_filter.1 hW).1).2).up (n.trans n₄).le)
    (r.1.up (n.trans n₄).le) (r.2.1.up (n.trans n₄).le)).map _) fun v n₄ _ => ?_
  have n := n.trans n₄
  have up := nm.up n.fine n.le
  have y (z) := rel_getD (nm.pieces.rel _ _ e) (rfl : z = z)
  exact .pure ⟨by simp only [y, g, r.2.2], rfl, rfl, rfl, up.points, up.seeds.update n.fine (r.1.up n.le) (.some (all.up n.le)),
    up.pieces.update n.fine (e.up n.le) (.some (by simp only [y, r.2.2]))⟩
theorem read_stream (_ : PicksOk F X.G.P C) (p d U x) : X.ReadOk C (.stream p d U x) := fun k u s s' m m' tr b₀ ev st nm => by
  have e := (st.kept.mono (l' := [d]) (by simp [Act.strings])).name
  have hx := (st.kept.mono (l' := x.strings) (by simp [Act.strings])).use
  simp only [idealStep, KeyMoves.idealStep, Book.act, val_bind, val_guard]
  refine (seedAt_sim st.base.rel st.base.fine e).bind fun u₁ ⟨a, y⟩ ⟨c, _⟩ _ n₁ ⟨_, _, _, _, held, q, ey, ef, mem, _⟩ => ?_
  dsimp only at held q ef mem ⊢
  subst ef
  obtain ⟨all, keys⟩ := reads_seeds st.base nm e held q
  refine (Sim.guard (by cases x <;> simp only [Readable, Book.use, q.K, q.kind, q.L, Scene.picks_star])).bind fun u₂ _ _ _ n₂ _ => ?_
  have n := n₁.trans n₂
  have fin {v} {a : Val (On T)} (n₃ : X.Next (X.Calm s' tr) u₂ v) : X.Sim (X.Calm s' tr) v (pure ([a], [], s, { m with seeds := update m.seeds d (some _) }))
      (some ([a], s', { m' with seeds := update m'.seeds (b₀.name X.G d) (some _) }))
      fun v a c => a.1 = c.1 ∧ a.2.1 = ([] : List ℕ) ∧ a.2.2.1 = s ∧ c.2.1 = s' ∧ X.Named v.book a.2.2.2 c.2.2 :=
    let n := n.trans n₃; let up := nm.up n.fine n.le
    .pure ⟨rfl, rfl, rfl, rfl, up.points, up.seeds.update n.fine (e.up n.le) (.some (all.up n.le)), up.pieces⟩
  have seed := read_seed (S := X.Calm s' tr) (U := U) ((keys U mem).up n.le) (e.up n.le) (hx.up n.le)
  cases x
  case other =>
    simp only [Book.use, q.K, q.L, Scene.com_bad]
    split
    · exact Sim.given (ownValue_gives fun b le g => by simp only [Book.word, (e b (n.le.trans le) g :)]; rfl) fun _ n₃ _ => fin n₃
    · exact Sim.given seed fun _ n₃ _ => fin n₃
  all_goals exact Sim.given seed fun _ n₃ _ => fin n₃
theorem read_link (_ : PicksOk F X.G.P C) (p d l n) : X.ReadOk C (.link p d l n) := fun k u s s' m m' tr b₀ ev st nm => by
  have e := st.kept.name
  simp only [idealStep, KeyMoves.idealStep, Book.act, val_bind, val_guard]
  refine (admitted_sim st.base.rel st.base.fine e).bind fun u₁ ⟨a, j, y⟩ ⟨c, y'⟩ _ n₁ ⟨_, _, _, q, ey, _⟩ => ?_
  dsimp only at q ey ⊢
  subst ey
  refine (Sim.guard (by rw [q.L])).bind fun u₂ _ _ _ n₂ g => ?_
  have n' := n₁.trans n₂
  have w : X.Word u₂.book (.link d (min j l) (max j l) (.other n)) (.link (b₀.name X.G d) (min j l) (max j l) (.other n)) := fun b le g => by
    simp only [Book.word, (e b (n'.le.trans le) g :)]; rfl
  simp only [q.K, Scene.com_bad]
  split
  · exact Sim.given (value_gives w (under_plain ((q.pair l g.1).up n'.le) (by simp [Scene.aim]) (by simp [Scene.paired]))) fun _ n₃ _ =>
      .pure ⟨rfl, rfl, rfl, rfl, nm.up n₃.fine (n'.trans n₃).le⟩
  · exact Sim.given (ownValue_gives w) fun _ n₃ _ => .pure ⟨rfl, rfl, rfl, rfl, nm.up n₃.fine (n'.trans n₃).le⟩

end KeyMoves.Bytes
