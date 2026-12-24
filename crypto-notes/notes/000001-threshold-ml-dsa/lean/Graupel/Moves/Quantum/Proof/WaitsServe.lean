import Graupel.Moves.Quantum.Proof.WaitsPlain
/-! # Across resharing, the hop Waits with claimed coins: openings, and whole requests -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady.Claims
export Graupel.Falls.Wide.Steady.Claims (back_open waits_open)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge Graupel.Reshare.Moves.Wide.Wait
variable {E : Evaluator} {L : Line} {ρ : Type} {g g' : (z : Table' L) → z.Ans} {P : Setting E} {κ : Dealt L} {W : Given L}
  {m : Memory E L} {a : Gate.State} {t : Late} {b : Side E L} {s : Box}

/-- A piece u is drawn and opened. The points that were foreseen are those of the lists that are ripe now. -/
theorem opened (k : Paid g P κ W m a t b s) {m'} (st : Step P m m') {j string y} {h : Handle} (e : m.slot j string = some y)
    (q : handle none y.no = some h) (no : ¬ m.opened h) {c : Seals'} (w : More t.1 c) {u x n}
    (slot : ∀ j t y', m'.slot j t = some y' → ∃ y, m.slot j t = some y) (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u)
    (e1 : m'.opened = update m.opened h true) (e2 : m'.opener = update m.opener h (some n)) (e3 : m'.settled = m.settled)
    (e4 : m'.book = m.book) (new : ∀ z ∈ m'.listed, z ∈ m.listed ∨
      (z.1 = y.t ∧ z.2 j = some y.c ∧ ∀ i ∈ z.1.signers, (Up.Stem.coin (P.tid z.1) i, (z.2 i).getD 0) ∈ c.named))
    {l' : Option (ByParty Digest)} (e5 : m'.listed = l'.elim m.listed fun l' => (y.t, l') :: m.listed) (live : ¬ m'.bad)
    {f : Stem × Digest → Stream} (hf : ∀ tid j c, f (.coin tid j, c) = gs g (.coin tid j, c)) {l : List Toss}
    (hl : ∀ p, p ∈ l ↔ s.draws < coins.cap ∧ p ∈ foresee P f m b j string l' u ∧ u ∈ (coins.pieces p).take 128) (A : Ahead) :
    Owed g P κ m'.listed W m' a (c.openAt h (.coin (P.tid y.t) j) (y.c, (u, x)) n, t.2)
      { b with seals := c.openAt h (.coin (P.tid y.t) j) (y.c, (u, x)) n, coins := A } ⟨s.draws + 1, l, s.claimed, s.bad⟩ := by
  let c' := c.openAt h (.coin (P.tid y.t) j) (y.c, (u, x)) n
  have old (p) (d : Due g P m t.1 p) := (k.caught p d).resolve_right (by simp [k.idle])
  have after (X) (hX : ∀ p ∈ X, ¬ Due g P m t.1 p) := (ghostly k.rel (s := s) (X := X) rfl le_rfl hX).bare (u := u) (x := x) st e q no w slot at'
    e1 e2 e3 e4 new
  have rel : Rel g P κ W m' a (c', t.2) (plainOf { b with seals := c', coins := A }) (ghost [] ⟨s.draws + 1, l, s.claimed, s.bad⟩) :=
    ghostly (after [] nofun) rfl le_rfl nofun
  have fresh (p) (d : Due g P m' c' p) : (∃ p' ∈ s.claimed, coins.key p' = coins.key p) ∨
      s.draws < coins.cap ∧ u ∈ (coins.pieces p).take 128 := by
    by_cases o : Due g P m t.1 p
    · exact .inl (old p o)
    have := ((after [p] (by simpa using o)).tossed.plain p List.mem_cons_self).resolve_right (· d)
    obtain ⟨cap, p', v, z⟩ := ((Toss.draw_hit ..).1 this).resolve_left nofun
    exact .inr ⟨cap, List.mem_singleton.1 v ▸ z⟩
  have sealed : t.1.stage h = _ := (if_neg no).mp (k.rel.sealing.coin e q)
  have apart := k.rel.sealing.apart
  have seen (p) : p ∈ foresee P f m b j string l' u ↔ ∃ z ∈ m'.listed, Ripe P m' c' z ∧ b.kept z = none ∧ p = point P (gs g) c' z := by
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
      unfold Falls.Wide.back; split_ifs; exacts [rfl, congrArg _ (hf ..)]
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
    have := (fresh _ (ripe_due ripe)).resolve_left (unclaimed r none)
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
      Sim Rel (lawWith (HL g g') (f (n, a, W)) (t.1.openAt h st (c, (u, x)) n, t.2))
        (lawWith (HS g g') (f' (n, { b with seals := t.1.openAt h st (c, (u, x)) n })) ⟨s.draws + 1, l, s.claimed, s.bad⟩)) :
    Sim Rel (lawWith (HL g g') ((sealing P κ).bare h j string tid (a, W) >>= f) t)
      (lawWith (HS g g') ((codeS P κ).bare h j string tid b >>= f') s) := by
  obtain ⟨l, law, hl⟩ := Toss.Steady.at_opens (S := coins) (fun z => g (.coin z)) s b.coins idle
  refine sim_moves (d := (unif Digest).bind fun u => (unif Rounded).bind fun x => (unif Seed).map fun n => (u, x, n))
    (u := fun y => (y.2.2, a, W)) (t' := fun y => (t.1.openAt h st (c, (y.1, y.2.1)) y.2.2, t.2))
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
def Ready (x : Call E L) (u : (ρ × Memory E L × Left L) × Late) (v : (ρ × Memory E L × Side E L) × Box) : Prop :=
  Dead u.1.2.1 u.2 ∨ u.1.1 = v.1.1 ∧ u.1.2.1 = v.1.2.1 ∧ ∃ b s, lawWith (HS g g') ((extraS P).after x v.1.2.1 v.1.2.2) v.2 = .pure (b, s) ∧
    Paid g P κ u.1.2.2.2 u.1.2.1 u.1.2.2.1 u.2 b s
attribute [local irreducible] each
theorem serve_ready (k : Paid g P κ W m a t b s) (live : ¬ Dead m t) (x : Call E L) : ∃ b', lawWith (HS g g') (ahead P x m b) s = .pure (b', s) ∧
    Sim (Ready g g' P κ x) (lawWith (HL g g') ((sealing P κ).serve P x (m, a, W)) t) (lawWith (HS g g') ((codeS P κ).serve P x (m, b')) s) := by
  obtain ⟨f, gives, hf⟩ := gives_streams g g'
  have fine : ¬ m.bad := fun c => live (.inl c)
  have stay {x : Call E L} (A) (v : x.Reply) (e : (extraS P).after x m = claimAll P m m.listed) :
      Sim (Ready g g' P κ x) (.pure ((v, m, a, W), t)) (.pure ((v, m, { b with coins := A }), s)) :=
    .pure (.inr ⟨rfl, rfl, e ▸ Owed.run fine (Owed.again (b := { b with coins := A }) ⟨k.rel, k.fine, k.pending, k.caught⟩ fine _)⟩)
  by_cases n : Opens x
  swap
  · refine ⟨b, by cases x <;> first | rfl | exact absurd trivial n, (serve_plain k live x n).mono fun u v h => h.imp_right fun h =>
      ⟨h.1, h.2.1, _, _, by cases x <;> first | rfl | exact absurd trivial n, h.2.2⟩⟩
  cases x <;> try exact n.elim
  case reveal j string l' =>
    refine ⟨_, gives.giveMap _ s, ?_⟩
    simp only [Code.serve]
    split; swap; · exact stay _ _ rfl
    split; swap; · exact stay _ _ rfl
    rename_i y e _ h q
    split_ifs with c; swap; · exact stay _ _ rfl
    have w := testedAll_more (gOwn g) (.coin (P.tid y.t)) l' (fun _ => none) y.t.signers.sort t.1
    refine sim_move (tests_left g g' P κ _ l' _ (a, W) _ t) (at_ (tests_side g g' P κ _ l' _ _ _) s) ?_
    dsimp only
    rw [show b.seals = t.1 from k.rel.seals]
    generalize (testedAll (gOwn g) (.coin (P.tid y.t)) l' (fun _ => none) y.t.signers.sort t.1).2 = c' at w ⊢
    have sealed : c'.stage h = .sealed (.coin (P.tid y.t) j) y.c := w.1.stage ▸ (if_neg c.2.2.1).mp (k.rel.sealing.coin e q)
    refine bare_side (t := (c', t.2)) (b := { b with seals := c', coins := foresee P f m b j string (some l') }) sealed
      (k.rel.coin h (handle_eq q).1) rfl k.idle _ _ _ fun u x n l hl => ?_
    have := opened (x := x) k (.reveal n e q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) e q c.2.2.1 w.1 (slot_back e)
      (fun _ _ _ _ d => (at'_slot (y' := { y with l := some l' }) e rfl).symm.trans d) rfl rfl rfl rfl (fun z l => (List.mem_cons.1 l).elim
        (fun z => z ▸ .inr ⟨rfl, c.2.2.2.2, fun i l => w.2 i ((mem_sort _).2 l)⟩) .inl) (l' := some l') rfl fine hf hl
      (foresee P f m b j string (some l'))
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
      rfl rfl rfl rfl (fun _ => .inl) (l' := none) rfl fine hf hl (foresee P f m b j string none)
    have := Owed.run (g' := g') (by exact fine) this
    exact .pure (.inr ⟨rfl, rfl, this⟩)

/-! ## Whole requests -/
section
variable {Q σ : Type} {R : Q → Type} (c : Code R E L σ) (q : Extra R E L σ) (x : Call E L)
theorem serve_other (h : ¬ looks (.inl x)) (u : σ) : serve P c q x (m, u) =
    q.before x m u >>= fun a => c.serve P x (m, a) >>= fun r => (r.1, r.2.1, ·) <$> q.after x r.2.1 r.2.2 := by
  cases x
  case ora => exact absurd rfl h
  case read y => cases y; exacts [rfl, rfl, absurd rfl h]
  all_goals rfl
/-- What holds of the reply and the memory after each classical step holds after a step of these rules, if it holds of an
unchanged memory at calls that keep the state. -/
theorem serve_leaves {A : x.Reply → Memory E L → Prop} (same : looks (.inl x) → ∀ r, A r m)
    (other : ∀ u, Leaves (fun r => A r.1 r.2.1) (c.serve P x (m, u))) (u : σ) : Leaves (fun r => A r.1 r.2.1) (serve P c q x (m, u)) := by
  by_cases h : looks (.inl x)
  · rcases x with z | ⟨r, _ | _ | _⟩ | _ <;> first | exact leaves_map _ fun _ => same h _ | cases h
  rw [serve_other c q x h]
  exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (other _) fun _ st => leaves_map _ fun _ => st
end
theorem step_sim (k : Paid g P κ W m a t b s) (live : ¬ Dead m t) (x : Call E L) :
    Sim (Next g P κ) (lawWith (HL g g') (serve P (sealing P κ) plainly x (m, a, W)) t)
      (lawWith (HS g g') (serve P (codeS P κ) (extraS P) x (m, b)) s) := by
  have still {α : Type} {p q} (h : Both' (α := α) g g' t s p q) :
      Sim (Next g P κ) (lawWith (HL g g') ((·, m, a, W) <$> p) t) (lawWith (HS g g') ((·, m, b) <$> q) s) :=
    Judge.map (simJudge (HL g g') (HS g g')) (w := (t, s)) (h 0 _ rfl) (post := fun u u' w => Next g P κ (u, w.1) (u', w.2))
      fun _ _ _ e => e.2 ▸ .inr ⟨e.1, rfl, k⟩
  by_cases hx : looks (.inl x)
  · cases x
    case ora z => exact still (both_oracle k live z)
    case read r y =>
      rcases y with _ | _ | ⟨i, string, u, y⟩
      exacts [(nomatch hx), (nomatch hx), still (both_coins ⟨r, i, string, u, y⟩)]
    all_goals cases hx
  rw [serve_other _ _ _ hx, serve_other _ _ _ hx]
  obtain ⟨b', ahead, sim⟩ := serve_ready (g' := g') k live x
  rw [lawWith_seq (p := (extraS P).before x m b)]
  erw [ahead]
  rw [PMF.pure_bind, lawWith_seq (p := (codeS P κ).serve P x _)]
  refine Sim.congr (sim.bind ?_) (lawWith_seq _ ((sealing P κ).serve P x (m, a, W)) _ t) rfl
  rintro ⟨⟨y, m', a'⟩, t'⟩ ⟨⟨_, _, b''⟩, s'⟩ (d | ⟨rfl, rfl, b₂, s₂, e, k'⟩)
  · exact .all fun r h _ _ => .inl (by obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact d)
  dsimp only at e k' ⊢
  rw [lawWith_map (p := (extraS P).after x m' b''), e, PMF.pure_map]
  exact .pure (.inr ⟨rfl, rfl, k'⟩)
end Graupel.Reshare.Moves.Wide.Steady.Claims
