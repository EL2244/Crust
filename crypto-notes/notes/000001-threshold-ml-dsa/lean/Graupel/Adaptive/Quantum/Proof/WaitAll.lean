import Graupel.Adaptive.Quantum.Proof.WaitPlain
/-! # The hop Waits with claimed coins: openings, and the whole run -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge Wide.Wait
open scoped ENNReal
namespace Claims
variable {E : Evaluator} {ρ : Type} {g g' : (z : Table') → z.Ans} {P : Setting E} {κ : Dealt}
  {m : Memory E} {a : Gate.State} {t : Late} {b : Side E} {s : Box}

/-! ## What lies behind commitments after an opening -/
section
variable {f : Stem × Digest → Stream} {c c' : Seals'} {h : Handle} {st st' : Stem} {d d' : Digest} {v : Stream} {n : Opener}
theorem back_open (apart : Commit.Apart c) (e : c.stage h = .sealed st d) :
    back f (c.openAt h st (d, v) n) st' d' = if st' = st ∧ d' = d then v else back f c st' d' := by
  split_ifs with q
  · rw [q.1, q.2]; exact back_opened (apart.openAt e v n) openAt_on
  by_cases ex : ∃ h y, c.stage h = .opened st' (d', y)
  · obtain ⟨h', y, u⟩ := ex
    rw [back_opened apart u, back_opened (apart.openAt e v n) ((openAt_off (by rintro rfl; exact nomatch e.symm.trans u)).trans u)]
  · rw [back, back, dif_neg ex, dif_neg]
    rintro ⟨h', y, u⟩
    by_cases w : h' = h
    · subst w; cases openAt_on.symm.trans u; exact q ⟨rfl, rfl⟩
    · exact ex ⟨h', y, (openAt_off w).symm.trans u⟩
theorem waits_open : (c.openAt h st (d, v) n).Waits st' d' ↔ ∃ h', h' ≠ h ∧ c.stage h' = .sealed st' d' :=
  ⟨fun ⟨h', u⟩ => have w : h' ≠ h := by rintro rfl; exact nomatch openAt_on.symm.trans u
    ⟨h', w, (openAt_off w).symm.trans u⟩, fun ⟨h', w, u⟩ => ⟨h', (openAt_off w).trans u⟩⟩
end

/-- A piece u is drawn and opened. The points that were foreseen are those of the lists that are ripe now. -/
theorem opened (k : Tied g P κ m a t b s) {m'} (st : Step P m m') {j string y} {h : Handle} (e : m.slot j string = some y)
    (q : handle none y.no = some h) (no : ¬ m.opened h) {c : Seals'} (w : More t.1 c) {u x n}
    (slot : ∀ j t y', m'.slot j t = some y' → ∃ y, m.slot j t = some y) (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (e1 : m'.opened = update m.opened h true) (e2 : m'.opener = update m.opener h (some n)) (e3 : m'.settled = m.settled)
    (e4 : m'.book = m.book) (new : ∀ z ∈ m'.listed, z ∈ m.listed ∨
      (z.1 = y.t ∧ z.2 j = some y.c ∧ ∀ i ∈ z.1.signers, (Up.Stem.coin (P.tid z.1) i, (z.2 i).getD 0) ∈ c.named))
    {L : Option (ByParty Digest)} (e5 : m'.listed = L.elim m.listed fun L => (y.t, L) :: m.listed) (live : ¬ m'.bad)
    {f : Stem × Digest → Stream} (hf : ∀ tid j c, f (.coin tid j, c) = gs g (.coin tid j, c)) {l : List Toss}
    (hl : ∀ p, p ∈ l ↔ s.draws < coins.cap ∧ p ∈ foresee P f m b j string L u ∧ u ∈ (coins.pieces p).take 128) (A : Ahead) :
    Owed g P κ m'.listed m' a (c.openAt h (.coin (P.tid y.t) j) (y.c, (u, x)) n, t.2)
      { b with seals := c.openAt h (.coin (P.tid y.t) j) (y.c, (u, x)) n, coins := A } ⟨s.draws + 1, l, s.claimed, s.bad⟩ := by
  let c' := c.openAt h (.coin (P.tid y.t) j) (y.c, (u, x)) n
  have old (p) (d : Due g P m t.1 p) := (k.caught p d).resolve_right (by simp [k.idle])
  have after (X) (hX : ∀ p ∈ X, ¬ Due g P m t.1 p) := (k.rel.ghost (s := s) (X := X) rfl le_rfl hX).bare (u := u) (x := x) st e q no w slot at'
    e1 e2 e3 e4 new
  have rel : Rel g P κ m' a (c', t.2) (plainOf { b with seals := c', coins := A }) (ghost [] ⟨s.draws + 1, l, s.claimed, s.bad⟩) :=
    (after [] nofun).ghost rfl le_rfl nofun
  have fresh (p) (d : Due g P m' c' p) : (∃ p' ∈ s.claimed, coins.key p' = coins.key p) ∨
      s.draws < coins.cap ∧ u ∈ (coins.pieces p).take 128 := by
    by_cases o : Due g P m t.1 p
    · exact .inl (old p o)
    have := ((after [p] (by simpa using o)).tossed.plain p List.mem_cons_self).resolve_right (· d)
    obtain ⟨cap, p', v, z⟩ := ((Toss.draw_hit ..).1 this).resolve_left nofun
    exact .inr ⟨cap, List.mem_singleton.1 v ▸ z⟩
  have sealed : t.1.stage h = _ := (if_neg no).mp (k.rel.sealing.coin e q)
  have apart := k.rel.sealing.apart
  have seen (p) : p ∈ foresee P f m b j string L u ↔ ∃ z ∈ m'.listed, Ripe P m' c' z ∧ b.kept z = none ∧ p = point P (gs g) c' z := by
    simp only [foresee, e, q, Option.bind_some, Option.map_some, Option.getD_some, ripened, List.mem_map, List.mem_filter,
      decide_eq_true_eq, ← e5, show b.seals = t.1 from k.rel.seals]
    refine exists_congr fun z => ?_
    have ripe : Ripe P { m with listed := m'.listed } (t.1.openAt h (.coin (P.tid y.t) j) (y.c, (u, 0)) 0) z ↔ Ripe P m' c' z := by
      exact and_congr_right' (forall₂_congr fun _ _ => not_congr (waits_open.trans (w.stage ▸ waits_open.symm)))
    have same : (P.tid z.1, z.2, z.1.signers.sort.map fun i => (back f (t.1.openAt h (.coin (P.tid y.t) j) (y.c, (u, 0)) 0)
        (.coin (P.tid z.1) i) ((z.2 i).getD 0)).1) = point P (gs g) c' z := by
      refine congrArg (fun v => (P.tid z.1, z.2, v)) (List.map_congr_left fun i _ => ?_)
      rw [back_open apart sealed, back_open (w.apart apart) (w.stage ▸ sealed), w.back]
      split_ifs; · rfl
      unfold back; split_ifs; exacts [rfl, congrArg _ (hf ..)]
    rw [ripe, same, and_assoc, and_assoc, eq_comm (b := p)]
  have unclaimed {z} (r : z ∈ m'.listed) (none : b.kept z = none) : ¬ ∃ p' ∈ s.claimed, coins.key p' = (P.tid z.1, z.2) := by
    rintro ⟨p', v, e'⟩
    obtain ⟨z', r', d, rfl⟩ := rel.tossed.due p' v
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    have f := rel.good.find live (rel.sealing.kept d).1
    rw [show P.tid z'.1 = P.tid z.1 from e1, show z'.2 = z.2 from e2, rel.good.find live r] at f
    cases f; exact nomatch none.symm.trans d
  refine ⟨rel, k.fine, fun p => (hl p).trans ⟨fun v => (seen p).1 v.2.1, fun v => ?_⟩, fun p d => ?_⟩
  · obtain ⟨z, r, ripe, none, rfl⟩ := id v
    have := (fresh _ (Ripe.due ripe)).resolve_left (unclaimed r none)
    exact ⟨this.1, (seen _).2 v, this.2⟩
  · refine (fresh p d).elim .inl fun v => ?_
    obtain ⟨z, r, p1, p2, full⟩ := d
    cases o : b.kept z with
    | some v' =>
      obtain ⟨p', u', e'⟩ := old (P.tid z.1, z.2, v'.1) ⟨z, (k.rel.sealing.kept o).1, rfl, rfl, (k.rel.sealing.kept o).2⟩
      exact .inl ⟨p', u', e'.trans (Prod.ext p1.symm p2.symm)⟩
    | none => exact .inr ((hl p).2 ⟨v.1, (seen p).2 ⟨z, r, ⟨rel.good.find live r, full.1⟩, o,
        Prod.ext p1 (Prod.ext p2 full.2)⟩, v.2⟩)
theorem sim_move {α β α' β' : Type} {p : Prog _ _ α} {q : Prog _ _ β} {u v t' s'} (h : lawWith (HL g g') p t = .pure (u, t'))
    (h' : lawWith (HS g g') q s = .pure (v, s')) {f : α → Prog _ _ α'} {f' : β → Prog _ _ β'} {Rel}
    (k : Sim Rel (lawWith (HL g g') (f u) t') (lawWith (HS g g') (f' v) s')) :
    Sim Rel (lawWith (HL g g') (p >>= f) t) (lawWith (HS g g') (q >>= f') s) := by
  rw [lawWith_seq, lawWith_seq, h, h', PMF.pure_bind, PMF.pure_bind]; exact k
theorem bare_side {h : Handle} {st c} (e : t.1.stage h = .sealed st c) (kind : t.2 h = none) (sl : b.seals = t.1) (idle : s.pending = [])
    (j string tid) {α β : Type} {f : _ → Prog _ _ α} {f' : _ → Prog _ _ β} {Rel}
    (next : ∀ u x n l, (∀ p, p ∈ l ↔ s.draws < coins.cap ∧ p ∈ b.coins u ∧ u ∈ (coins.pieces p).take 128) →
      Sim Rel (lawWith (HL g g') (f (n, a)) (t.1.openAt h st (c, (u, x)) n, t.2))
        (lawWith (HS g g') (f' (n, { b with seals := t.1.openAt h st (c, (u, x)) n })) ⟨s.draws + 1, l, s.claimed, s.bad⟩)) :
    Sim Rel (lawWith (HL g g') ((sealing P κ).bare h j string tid a >>= f) t) (lawWith (HS g g') ((codeS P κ).bare h j string tid b >>= f') s) := by
  obtain ⟨l, law, hl⟩ := Toss.Steady.at_opens (S := coins) (fun z => g (.coin z)) s b.coins idle
  refine sim_moves (d := (unif Digest).bind fun u => (unif Rounded).bind fun x => (unif Seed).map fun n => (u, x, n))
    (u := fun y => (y.2.2, a)) (t' := fun y => (t.1.openAt h st (c, (y.1, y.2.1)) y.2.2, t.2))
    (v := fun y => (y.2.2, { b with seals := t.1.openAt h st (c, (y.1, y.2.1)) y.2.2 }))
    (r' := fun y => ⟨s.draws + 1, l y.1, s.claimed, s.bad⟩) ?_ ?_ fun y => next _ _ _ _ (hl y.1)
  · refine (opens_left e).trans ?_
    rw [kind, Option.elim_none, Reprogram.unif_prod]; simp only [PMF.bind_bind, PMF.bind_map]; rfl
  · refine (lawWith_seq ..).trans ?_
    erw [lawWith_map, box_call, law]
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
    refine congrArg _ (funext fun u => ((Draws.sample _).seq _ _).trans (congrArg _ (funext fun x => ?_)))
    rw [sl, Commit.opens_sealed e, Functor.map_map]; exact (Draws.sample _).seqMap _ _
variable (g g' P κ) in
/-- After the request x and the step that follows it, no claim is open. -/
def Ready (x : Call E) (u : (ρ × Memory E × Gate.State) × Late) (v : (ρ × Memory E × Side E) × Box) : Prop :=
  Dead u.1.2.1 u.2 ∨ u.1.1 = v.1.1 ∧ u.1.2.1 = v.1.2.1 ∧ ∃ b s, lawWith (HS g g') ((extraS P).after x v.1.2.1 v.1.2.2) v.2 = .pure (b, s) ∧
    Tied g P κ u.1.2.1 u.1.2.2 u.2 b s
attribute [local irreducible] each
theorem serve_ready (k : Tied g P κ m a t b s) (live : ¬ Dead m t) (x : Call E) : ∃ b', lawWith (HS g g') (ahead P x m b) s = .pure (b', s) ∧
    Sim (Ready g g' P κ x) (lawWith (HL g g') ((sealing P κ).serve P x (m, a)) t) (lawWith (HS g g') ((codeS P κ).serve P x (m, b')) s) := by
  obtain ⟨f, gives, hf⟩ := gives_streams g g'
  have fine : ¬ m.bad := fun c => live (.inl c)
  have stay {x : Call E} (A) (v : x.Reply) (e : (extraS P).after x m = claimAll P m m.listed) :
      Sim (Ready g g' P κ x) (.pure ((v, m, a), t)) (.pure ((v, m, { b with coins := A }), s)) :=
    .pure (.inr ⟨rfl, rfl, e ▸ Owed.run fine (Owed.again (b := { b with coins := A }) ⟨k.rel, k.fine, k.pending, k.caught⟩ fine _)⟩)
  by_cases n : Opens x
  swap
  · refine ⟨b, by cases x <;> first | rfl | exact absurd trivial n, (serve_plain k live x n).mono fun u v h => h.imp_right fun h =>
      ⟨h.1, h.2.1, _, _, by cases x <;> first | rfl | exact absurd trivial n, h.2.2⟩⟩
  cases x <;> try exact n.elim
  case reveal j string L =>
    refine ⟨_, gives.giveMap _ s, ?_⟩
    simp only [Code.serve]
    split; swap; · exact stay _ _ rfl
    split; swap; · exact stay _ _ rfl
    rename_i y e _ h q
    split_ifs with c; swap; · exact stay _ _ rfl
    have w := testedAll_more (gOwn g) (.coin (P.tid y.t)) L (fun _ => none) y.t.signers.sort t.1
    refine sim_move (tests_left g g' P κ _ L _ a _ t) (at_ (tests_side g g' P κ _ L _ _ _) s) ?_
    dsimp only
    rw [show b.seals = t.1 from k.rel.seals]
    generalize (testedAll (gOwn g) (.coin (P.tid y.t)) L (fun _ => none) y.t.signers.sort t.1).2 = c' at w ⊢
    have sealed : c'.stage h = .sealed (.coin (P.tid y.t) j) y.c := w.1.stage ▸ (if_neg c.2.2.1).mp (k.rel.sealing.coin e q)
    refine bare_side (t := (c', t.2)) (b := { b with seals := c', coins := foresee P f m b j string (some L) }) sealed
      (k.rel.coin h (handle_eq q).1) rfl k.idle _ _ _ fun u x n l hl => ?_
    have := opened (x := x) k (.reveal n e q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) e q c.2.2.1 w.1 (slot_back e)
      (fun _ _ _ _ d => (at'_slot (y' := { y with L := some L }) e rfl).symm.trans d) rfl rfl rfl rfl (fun z l => (List.mem_cons.1 l).elim
        (fun z => z ▸ .inr ⟨rfl, c.2.2.2.2, fun i l => w.2 i ((mem_sort _).2 l)⟩) .inl) (L := some L) rfl fine hf hl
      (foresee P f m b j string (some L))
    have := Owed.run (g' := g') (by exact fine) this
    exact .pure (.inr ⟨rfl, rfl, this⟩)
  case bare j string =>
    refine ⟨_, gives.giveMap _ s, ?_⟩
    simp only [Code.serve]
    split; swap; · exact stay _ _ rfl
    rename_i y h e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e, h, q, rfl, rfl⟩ := e
    split_ifs with c; swap; · exact stay _ _ rfl
    refine bare_side (b := { b with coins := foresee P f m b j string none }) ((if_neg c.2).mp (k.rel.sealing.coin e q))
      (k.rel.coin h (handle_eq q).1) k.rel.seals k.idle _ _ _ fun u x n l hl => ?_
    have := opened (x := x) k (.bare n e q c.1 c.2) e q c.2 (.refl _) (fun _ _ y h => ⟨y, h⟩) (fun _ _ _ _ => id)
      rfl rfl rfl rfl (fun _ => .inl) (L := none) rfl fine hf hl (foresee P f m b j string none)
    have := Owed.run (g' := g') (by exact fine) this
    exact .pure (.inr ⟨rfl, rfl, this⟩)

/-! ## Whole requests -/
theorem gather_sim : ∀ (l : List Gate.Edge) {a b} (v : Cache), Tied g P κ m a t b s →
    Sim (fun u u' => u.1.2 = u'.1.2 ∧ u.2 = t ∧ u'.2 = s ∧ Tied g P κ m u.1.1 t u'.1.1 s)
      (lawWith (HL g g') (gather (sealing P κ) m l (a, v)) t) (lawWith (HS g g') (gather (codeS P κ) m l (b, v)) s)
  | [], _, _, _, k => .pure ⟨rfl, rfl, rfl, k⟩
  | e :: l, a, b, v, k => by
    simp only [gather]
    split_ifs
    swap; · exact gather_sim l v k
    have right : lawWith (HS g g') ((fun r => (r.2, update v e r.1)) <$> (codeS P κ).value e b) s =
        (fixed g (Gate.lateHost (fun z => call (Table'.gate z)) (.edge e) a)).bind fun r =>
          .pure (({ b with gate := r.2 }, update v e r.1), s) := by
      rw [← show b.gate = a from k.rel.gate]
      exact (congrArg (lawWith _ · s) (Functor.map_map ..)).trans ((d_gate (givesS g g') (.edge e) b.gate).seqMap _ s)
    exact sim_moves ((d_gate (givesL g g') (.edge e) a).seqMap _ t) right fun y =>
      gather_sim l _ (b := { b with gate := y.2 }) ⟨k.rel.regate y.2, k.fine, k.pending, k.caught⟩
variable (g P κ) in
/-- Equal replies, memories and caches with no open claim, or a lost game. -/
def Last (u : (ρ × Memory E × Gate.State × Cache) × Late) (v : (ρ × Memory E × Side E × Cache) × Box) : Prop :=
  Dead u.1.2.1 u.2 ∨ u.1.1 = v.1.1 ∧ u.1.2.1 = v.1.2.1 ∧ u.1.2.2.2 = v.1.2.2.2 ∧ Tied g P κ u.1.2.1 u.1.2.2.1 u.2 v.1.2.2.1 v.2
theorem dead_stays {α : Type} {p : Prog _ (Two Sealed Table'.Ans) α} {mem : α → Memory E} (d : Dead m t) (l : Leaves (fun r => Step P m (mem r)) p) :
    ∀ r ∈ (lawWith (HL g g') p t).support, Dead (mem r.1) r.2 := fun r h =>
  have st := lawWith_leaves l t r h
  d.imp st.flags.1 (.imp st.flags.2 fun c => clash_stays g g' c r h)
theorem step_sim (k : Tied g P κ m a t b s) (live : ¬ Dead m t) (x : Call E) (v : Cache) :
    Sim (Last g P κ) (lawWith (HL g g') (serve P (sealing P κ) extraL x (m, a, v)) t)
      (lawWith (HS g g') (serve P (codeS P κ) (extraS P) x (m, b, v)) s) := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact Judge.map (simJudge (HL g g') (HS g g')) (w := (t, s)) ((agree k live v).oracle P m (fun _ _ _ _ r => r) _ 0 _ rfl)
      (post := fun u u' w => Last g P κ (u, w.1) (u', w.2)) fun _ _ _ e => e.2 ▸ .inr ⟨e.1, rfl, rfl, k⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  obtain ⟨b', ahead, sim⟩ := serve_ready (g' := g') k live x
  unfold message
  rw [lawWith_seq (p := (extraS P).before x m b)]
  erw [ahead]
  rw [PMF.pure_bind, lawWith_seq (p := (codeS P κ).serve P x _)]
  refine Sim.congr (sim.bind ?_) (lawWith_seq _ ((sealing P κ).serve P x (m, a)) _ t) rfl
  rintro ⟨⟨y, m', a'⟩, t'⟩ ⟨⟨_, _, b''⟩, s'⟩ (d | ⟨rfl, rfl, b₂, s₂, e, k'⟩)
  · exact .all fun r h _ _ => .inl (dead_stays (P := P) (mem := (·.2.1)) d (leaves_map _ fun _ => .same) r h)
  dsimp only at e k' ⊢
  rw [lawWith_seq (p := (extraS P).after x m' b''), e, PMF.pure_bind]
  refine Sim.congr (q := _) (q' := _) ?_ (lawWith_map ..) (lawWith_map ..)
  refine .map ?_
  split_ifs
  · exact (gather_sim _ v k').mono fun _ _ h => .inr ⟨rfl, rfl, h.1, h.2.1 ▸ h.2.2.1 ▸ h.2.2.2⟩
  · exact .pure (.inr ⟨rfl, rfl, rfl, k'⟩)
theorem step_leaves {Q σ : Type} {R : Q → Type} (c : Code R E σ) (q : Extra R E σ) (x : Call E) (u) :
    Leaves (fun r => Step P m r.2.1) (serve P c q x (m, u)) := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    exact leaves_map _ fun _ => .same
  rw [serve_message _ _ _ hx]
  exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (serve_step P c x m _) fun _ st =>
    leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => st

/-! ## The two games -/
variable (F : Primitives E) (n N : ℕ) (rel : Bool) (g g')
def boxS : Up.Fix Unit Tossed Bool := .on (V := fun _ : Toss => Digest) (fun z => g (.coin z)) (pure ((), (⟨0, [], [], false⟩ : Box)))
  (Toss.Steady.host coins call none) fun b s => pure (b && @decide (¬ s.bad) (propDecidable _))
/-- The simulation from any related states. -/
theorem from_state (k : Tied g (setting F n N κ) κ m a t b s) (v : Cache) (p) :
    let L := (boxL g).under (committed F n N rel) (gLeft g g'); let L' := (boxS g).under (tossing F n N rel) (gRight g g')
    val L.host L.fin p ((κ, m, a, v), t) ≤ val L'.host L'.fin p ((κ, m, b, v), s) := by
  intro L L'
  have finL (o κ m a v t) : L.fin o ((κ, m, a, v), t) = avg (fixed g (Up.forges κ.1.table Wait.tp o (if rel then m.freed else m.mus))) fun b =>
      PMF.pure ((b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ True)) && !t.1.clash) true := by
    refine (val_map' (d_forges (givesL g g') _ _ _) _ (boxL g).fin t).trans (congrArg (avg _) (funext fun b => ?_))
    show PMF.pure _ true = _; congr!
  have finR (o κ m b v s) : L'.fin o ((κ, m, b, v), s) = avg (fixed g (Up.forges κ.1.table Wait.tp o (if rel then m.freed else m.mus))) fun c =>
      PMF.pure ((c && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ¬ b.seals.clash ∧ ¬ b.pads.bad)) && decide (¬ s.bad)) true := by
    refine (val_map' (d_forges (givesS g g') _ _ _) _ (boxS g).fin s).trans (congrArg (avg _) (funext fun b => ?_))
    show PMF.pure _ true = _; congr!
  refine le_of_eq_of_le (Eq.symm (avg_pure ((), (κ, m, a, v), t) fun y : Unit × L.σ => val L.host L.fin p y.2))
    ((worth_le ⟨L.σ, .pure ((), (κ, m, a, v), t), L.host, L.fin⟩ ⟨L'.σ, .pure ((), (κ, m, b, v), s), L'.host, L'.fin⟩
    (fun u u' => u.1.1 = u'.1.1 ∧ u.1.2.1 = u'.1.2.1 ∧ u.1.2.2.2 = u'.1.2.2.2 ∧
      Tied g (setting F n N u.1.1) u.1.1 u.1.2.1 u.1.2.2.1 u.2 u'.1.2.2.1 u'.2) (fun u => Dead u.1.2.1 u.2) ?_ ?_
      (.pure (.inr ⟨rfl, rfl, rfl, rfl, k⟩)) ?_ ?_ fun _ => p).trans_eq (avg_pure ..))
  · rintro x ⟨⟨κ, m, a⟩, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact dead_stays (g := g) (g' := g') (P := setting F n N κ) (p := (committed F n N rel).host x (κ, m, a)) (mem := (·.2.2.1)) d
      (leaves_bind (step_leaves (P := setting F n N κ) (sealing _ κ) extraL x a) (f := fun r => pure (r.1, κ, r.2)) fun _ => id) u h'
  · rintro o ⟨⟨κ, m, a, v⟩, t⟩ d
    refine (finL ..).trans (le_antisymm ((avg_le_avg fun b _ => pure_le (b' := false) ?_).trans ((avg_const ..).trans_le (by simp))) zero_le)
    rcases d with d | d | d <;> simp_all
  · rintro x ⟨⟨κ, m, a, v⟩, t⟩ ⟨⟨_, _, b, _⟩, s⟩ ⟨rfl, rfl, rfl, k⟩ d
    refine Sim.congr (q := _) (q' := _) ?_ (congrArg (PMF.map _) (lawWith_map ..)) (congrArg (PMF.map _) (lawWith_map ..))
    exact .map (.map ((step_sim k d x v).mono fun _ _ h => h.imp id fun h => ⟨h.1, rfl, h.2⟩))
  · rintro o ⟨⟨κ, m, a, v⟩, t⟩ ⟨⟨_, _, b, _⟩, s⟩ ⟨rfl, rfl, rfl, k⟩ d
    refine (finL ..).trans_le (le_of_le_of_eq (avg_le_avg fun c _ => pure_le fun h => ?_) (finR ..).symm)
    have := k.fine; have e : b.seals = t.1 := k.rel.seals; have e' : b.pads = m.book := k.rel.pads
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', e, e'] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by simp [h.2], h.1.2.2.1⟩, by simpa using this⟩
theorem worth (hn : 1 ≤ n) (B) : ((boxL g).under (committed F n N rel) (gLeft g g')).worth B ≤
    ((boxS g).under (tossing F n N rel) (gRight g g')).worth B := by
  have first : Sim (fun u u' => ∃ κ m a t b s v, u = (u'.1, (κ, m, a, v), t) ∧ u'.2 = ((κ, m, b, v), s) ∧ Tied g (setting F n N κ) κ m a t b s)
      ((boxL g).under (committed F n N rel) (gLeft g g')).first ((boxS g).under (tossing F n N rel) (gRight g g')).first := by
    refine Sim.congr (q := _) (q' := _) ?_ ((PMF.pure_bind ..).trans (congrArg _ ((lawWith_map ..).trans
      (congrArg _ ((d_start (givesL g g')).seq _ _))))) ((PMF.pure_bind ..).trans (congrArg _ ((lawWith_map ..).trans
      (congrArg _ ((d_start (givesS g g')).seq _ _)))))
    refine .map (.map (.draw _ fun κ _ => ?_))
    exact Sim.draw _ fun a _ => .pure ⟨_, _, _, _, _, _, _, rfl, rfl, ⟨rfl, rfl, rfl, good_start hn, sealing_start,
      ⟨nofun, nofun, nofun, nofun, zero_le⟩, nofun, fun _ _ => rfl⟩, rfl, by simp, fun _ ⟨_, l, _⟩ => nomatch l⟩
  refine first _ _ ?_
  rintro _ ⟨i, _⟩ ⟨κ, m, a, t, b, s, v, rfl, rfl, k⟩
  exact from_state g g' F n N rel k v (B i)
def leftPart : Up.Part ((committed F n N rel).comp (Commit.last _)) Wait.law :=
  let W := Wait.leftPart F n N rel; { e := W.e, m := W.m, inj := W.inj, law := W.law }
def rightPart : Up.Part ((tossing F n N rel).comp (Toss.Steady.real coins)) Wait.law :=
  let W := Wait.rightPart F n N rel; { e := W.e, m := W.m, inj := W.inj, law := W.law }
end Claims
theorem waits : Waits := fun E F n N rel B hn _ _ => by
  have : ∀ z : Table' ⊕ Table', Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (Claims.leftPart F n N rel) (Claims.rightPart F n N rel) B B fun G => ?_
  convert Claims.worth (fun z => G (.inl z)) (fun z => G (.inr z)) F n N rel hn B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Falls.Wide.Steady
