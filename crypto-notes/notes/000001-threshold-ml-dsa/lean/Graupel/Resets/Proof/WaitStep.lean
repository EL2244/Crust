import Graupel.Resets.Proof.WaitInv
/-! # The hop Waits: the steps on commitments, coins and the gate -/
noncomputable section
namespace Graupel.Resets.Wide.Wait
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law handle_eq kind_coin kind_w noDraw_read testedAll_more opened_up)
open Graupel.Falls.Wide.Wait (HL HR rL rR givesL givesR Late Rec TossReply gOwn gs owned box_read box_lot toss_ask toss_draw at_
  opens_left stays_sealAt stays_openAt)
variable {E : Evaluator} {α β ρ : Type} {g g' : (z : Table') → z.Ans} {P : Setting E} {κ : Dealt}

set_option maxRecDepth 8000
theorem d_gate {Q τ : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {r : (z : Table') → Prog Q R z.Ans} (h : ∀ z, Gives H (r z) (g z))
    (x s) : Draws H (Shifted.lateHost (fun z => r (.gate z)) x s) (fixed g (Shifted.lateHost (fun z => call (Table'.gate z)) x s)) := by
  simpa only [via_late, via_call] using Draws.via h (Shifted.lateHost (fun z => call (Table'.gate z)) x s)
variable (g P κ) in
/-- Equal replies and memories with related states, or a lost game. -/
def Post (a : (ρ × Memory E × Gate.State) × Late) (b : (ρ × Memory E × Right E) × Rec) : Prop :=
  a.2.1.clash ∨ a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧ Rel g P κ a.1.2.1 a.1.2.2 a.2 b.1.2.2 b.2
variable (g g' P κ) in
abbrev J (t : Late) (r : Rec) (p : Prog _ (Two Sealed Table'.Ans) (ρ × Memory E × Gate.State))
    (q : Prog _ (Two TossReply Table'.Ans) (ρ × Memory E × Right E)) : Prop :=
  Sim (Post g P κ) (lawWith (HL g g') p t) (lawWith (HR g g') q r)
variable {m : Memory E} {a : Gate.State} {t : Late} {b : Right E} {r : Rec}
theorem done (k : Rel g P κ m a t b r) (v : ρ) : J g g' P κ t r (pure (v, m, a)) (pure (v, m, b)) := .pure (.inr ⟨rfl, rfl, k⟩)
theorem draws {p q} {d : PMF α} (h : Draws (HL g g') p d) (h' : Draws (HR g g') q d) {f f'} (k : ∀ v, J (ρ := ρ) g g' P κ t r (f v) (f' v)) :
    J g g' P κ t r (p >>= f) (q >>= f') := by unfold J; rw [h.seq, h'.seq]; exact .draw _ fun v _ => k v
theorem drawsMap {p q} {d : PMF α} (h : Draws (HL g g') p d) (h' : Draws (HR g g') q d) {f f'}
    (k : ∀ v, J (ρ := ρ) g g' P κ t r (pure (f v)) (pure (f' v))) : J g g' P κ t r (f <$> p) (f' <$> q) := draws h h' k
theorem moves {γ : Type} {p : Prog _ _ α} {q : Prog _ _ β} {d : PMF γ} {u : γ → α} {v : γ → β} {t' : γ → Late} {r' : γ → Rec}
    (h : lawWith (HL g g') p t = d.bind fun x => .pure (u x, t' x)) (h' : lawWith (HR g g') q r = d.bind fun x => .pure (v x, r' x)) {f f'}
    (k : ∀ x, J (ρ := ρ) g g' P κ (t' x) (r' x) (f (u x)) (f' (v x))) : J g g' P κ t r (p >>= f) (q >>= f') := by
  unfold J; rw [lawWith_seq, lawWith_seq, h, h', PMF.bind_bind, PMF.bind_bind]
  exact .draw _ fun x _ => by rw [PMF.pure_bind, PMF.pure_bind]; exact k x
theorem move {p : Prog _ _ α} {q : Prog _ _ β} {u v t' r'} (h : lawWith (HL g g') p t = .pure (u, t')) (h' : lawWith (HR g g') q r = .pure (v, r'))
    {f f'} (k : J (ρ := ρ) g g' P κ t' r' (f u) (f' v)) : J g g' P κ t r (p >>= f) (q >>= f') := by
  unfold J; rw [lawWith_seq, lawWith_seq, h, h', PMF.pure_bind, PMF.pure_bind]; exact k
theorem nest {p : Prog _ _ α} {q : Prog _ _ β} {α' β' : Type} {f : α → Prog _ _ α'} {f' : β → Prog _ _ β'} {k k'}
    (h : J (ρ := ρ) g g' P κ t r (p >>= fun x => f x >>= k) (q >>= fun x => f' x >>= k')) : J g g' P κ t r ((p >>= f) >>= k) ((q >>= f') >>= k') := by
  rwa [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
theorem coin_step (k : Rel g P κ m a t b r) (tid L pieces) {f f'} (next : ∀ b' r', Rel g P κ m a t b' r' →
      J (ρ := ρ) g g' P κ t r' (f (g (.coin (tid, L, pieces)), a)) (f' (g (.coin (tid, L, pieces)), b'))) :
    J g g' P κ t r ((sealing P κ).coin m tid L pieces a >>= f) ((codeR P κ).coin m tid L pieces b >>= f') := by
  have d := gives_due (P := P) (fun z => givesR g g' (.own (.inr z))) b.seals m b.kept tid L pieces
  have w := k.tossed.ask k.sealing k.good tid L pieces
  have l := at_ ((givesL g g' (.coin (tid, L, pieces))).map (·, a)) t
  have ask (due) (u : Digest × Unit → Digest × Right E) : lawWith (HR g g') (u <$> (·, ()) <$> call (Sum.inl (Toss.Call.ask (tid, L, pieces) due))) r =
      .pure (u (g (.coin (tid, L, pieces)), ()), r.ask (tid, L, pieces) due) := by
    rw [lawWith_map, lawWith_map, toss_ask, PMF.pure_map, PMF.pure_map]
  rw [k.seals] at d
  split at w <;> rename_i e <;> rw [e, ← k.seals] at d
  · exact move l ((d.give _ r).trans (ask false _)) (next _ _ { k with tossed := w })
  · subst w; exact move l (d.give _ r) (next _ _ k)
  · refine move l ((d.give _ r).trans (ask true _)) (next _ _ ?_)
    exact ⟨k.seals, k.gate, k.pads, k.good, w.2, w.1, k.hidden, k.coin⟩
theorem gate_step (k : b.gate = a) (x : Shifted.Call) (u : x.Reply × Gate.State → α) (v : x.Reply × Gate.State → β) {f f'}
    (next : ∀ y, J (ρ := ρ) g g' P κ t r (f (u y)) (f' (v y))) : J g g' P κ t r ((u <$> Shifted.lateHost (fun z => table (.gate z)) x a) >>= f)
      ((v <$> Shifted.lateHost (fun z => table (.gate z)) x b.gate) >>= f') :=
  moves ((d_gate (givesL g g') x a).seqMap u t) (k ▸ (d_gate (givesR g g') x b.gate).seqMap v r) next
theorem ora_step (k : Rel g P κ m a t b r) (z : Oracle) : J g g' P κ t r ((fun y => (y.1, m, y.2)) <$> (sealing P κ).oracle m a z)
    ((fun y => (y.1, m, y.2)) <$> (codeR P κ).oracle m b z) := by
  have one (z : Table') : J g g' P κ t r ((fun y => (y.1, m, y.2)) <$> (·, a) <$> rL g z) ((fun y => (y.1, m, y.2)) <$> (·, b) <$> rR g z) :=
    move (at_ ((givesL g g' z).map _) t) (at_ ((givesR g g' z).map _) r) (done k _)
  have read (st o) (f : Digest × Digest × Rounded → z.Ans) : J g g' P κ t r
      ((fun y => (y.1, m, y.2)) <$> (fun y => (f y, a)) <$> (sealing P κ).commit st o a)
      ((fun y => (y.1, m, y.2)) <$> (fun y => (f y, b)) <$> (codeR P κ).commit st o b) := by
    have d := owned g g' (noDraw_read b.seals st o)
    rw [Commit.read_via] at d
    exact nest (move (box_read g g' t st o) (at_ d r) (k.seals ▸ done k _))
  rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨d, i, key, n⟩ | _ | _
  any_goals exact one (.top _)
  · exact read _ _ fun y => (y.1, y.2.1)
  · exact coin_step k _ _ _ fun _ _ k' => done k' _
  · exact read _ _ fun y => (y.1, y.2.2)
  · exact nest (gate_step k.gate (.ask d i key n) _ _ fun _ => done k _)

/-! ## Commitments -/
theorem opens_right {h : Handle} {st c} (e : b.seals.stage h = .sealed st c) (x) (u : Option Seed × Seals' → α) :
    lawWith (HR g g') (u <$> b.seals.opens h x) r = (unif Seed).bind fun n => .pure (u (some n, b.seals.openAt h st (c, x) n), r) := by
  rw [Commit.opens_sealed e, Functor.map_map]; exact (Draws.sample _).seqMap _ r
/-- A commitment to a piece of the coin is opened. -/
theorem bare_step {h : Handle} {st c} (e : t.1.stage h = .sealed st c) (kind : t.2 h = none) (sl : b.seals = t.1) (x tid) {f f'}
    (next : ∀ u x n, J (ρ := ρ) g g' P κ (t.1.openAt h st (c, (u, x)) n, t.2) (r.draw u) (f (n, a))
      (f' (n, { b with seals := t.1.openAt h st (c, (u, x)) n }))) :
    J g g' P κ t r ((sealing P κ).bare h x tid a >>= f) ((codeR P κ).bare h x tid b >>= f') := by
  refine moves (d := (unif Digest).bind fun u => (unif Rounded).bind fun x => (unif Seed).map fun n => (u, x, n))
    (u := fun y => (y.2.2, a)) (t' := fun y => (t.1.openAt h st (c, (y.1, y.2.1)) y.2.2, t.2))
    (v := fun y => (y.2.2, { b with seals := t.1.openAt h st (c, (y.1, y.2.1)) y.2.2 })) (r' := fun y => r.draw y.1) ?_ ?_ fun y => next _ _ _
  · refine (opens_left e).trans ?_
    rw [kind, Option.elim_none, Reprogram.unif_prod]; simp only [PMF.bind_bind, PMF.bind_map]; rfl
  · refine (lawWith_seq ..).trans ?_
    erw [lawWith_map, toss_draw]
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
    refine congrArg _ (funext fun u => ((Draws.sample _).seq _ _).trans (congrArg _ (funext fun x => ?_)))
    exact (opens_right (sl ▸ e) _ _).trans (by rw [sl]; rfl)
theorem tests_step (k : Rel g P κ m a t b r) (stem L o l) {f f'} (next : let y := testedAll (gOwn g) stem L o l t.1
      Rel g P κ m a (y.2, t.2) { b with seals := y.2 } r → J (ρ := ρ) g g' P κ (y.2, t.2) r (f (y.1, a)) (f' (y.1, { b with seals := y.2 }))) :
    J g g' P κ t r ((sealing P κ).tests stem L o l a >>= f) ((codeR P κ).tests stem L o l b >>= f') :=
  move (tests_left g g' P κ stem L o a l t) (at_ (tests_right g g' P κ stem L o l b) r)
    (k.seals ▸ next (k.more (testedAll_more _ stem L o l t.1).1))
theorem lot_step (k : Rel g P κ m a t b r) {x : Start} {h : Handle} (st : ∀ c, Step P m { m with
      starts := m.starts + 1, slot := update m.slot x (some ⟨m.starts, c⟩), tasks := x.task :: m.tasks })
    (q : handle none m.starts = some h) (e : m.slot x = none) {f f'}
    (next : ∀ c, let s' := t.1.sealAt h (.coin (P.tid x.task) x.party) c
      (¬ s'.clash → Rel g P κ { m with starts := m.starts + 1, slot := update m.slot x (some ⟨m.starts, c⟩), tasks := x.task :: m.tasks } a
        (s', update t.2 h none) { b with seals := s' } r) →
      J (ρ := ρ) g g' P κ (s', update t.2 h none) r (f (c, a)) (f' (c, { b with seals := s' }))) :
    J g g' P κ t r ((sealing P κ).lot h x (P.tid x.task) a >>= f) ((codeR P κ).lot h x (P.tid x.task) b >>= f') := by
  have new := (k.sealing.new h (k.good.coin_new q)).1
  refine moves (d := unif Digest) ((lawWith_map ..).trans ?_) ((lawWith_map ..).trans ?_) fun c => next c fun n => ?_
  · rw [box_lot g g' new (kind_coin q _ _), PMF.map_bind]; exact congrArg _ (funext fun c => by simp [PMF.pure_map])
  · rw [k.seals, Commit.lot_new new (kind_coin q _ _), (Draws.sample _).seq, PMF.map_bind]
    exact congrArg _ (funext fun c => by
      rw [(Draws.sample _).seq]; exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..))
  · refine ⟨rfl, k.gate, k.pads, k.good.step (st c), k.sealing.lot k.good q e n,
      k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => stays_sealAt k.sealing.apart new n) fun _ => id, fun d => ?_, fun h' d => ?_⟩
    · dsimp only; rw [update_of_ne (at'_kind d q)]; exact k.hidden d
    · dsimp only; rw [update_apply]; split_ifs; exacts [rfl, k.coin _ d]
theorem fix_step (k : Rel g P κ m a t b r) {j B} {n : Attempt} {s c₀} {h : Handle} (no : m.fixed (j, B, n) = none) (e1 : m.bound (j, B) = some s)
    (e3 : B.blocks[n.val / 7]? = some c₀) (e4 : handle (some n.position) (s.2 + n / 7) = some h) {f f'}
    (next : ∀ c (x : Stream), let s' := t.1.sealAt h (.w (B.rid P) n j) c
      let t' : Late := (s', update t.2 h (some (x - wOf g P κ ⟨j, s.1, B, n, c₀⟩))); let b' := { b with seals := s', body := update b.body h x }
      (¬ s'.clash → Rel g P κ { m with fixed := update m.fixed (j, B, n) (some (c₀, c, x.2)) } a t' b' r) →
      J (ρ := ρ) g g' P κ t' r (f ((c, x.2), a)) (f' ((c, x.2), b'))) :
    J g g' P κ t r ((sealing P κ).fix h ⟨j, s.1, B, n, c₀⟩ a >>= f) ((codeR P κ).fix h ⟨j, s.1, B, n, c₀⟩ b >>= f') := by
  have fresh := k.good.fix_new no e1 e3 e4
  have new := k.sealing.new h fresh
  have veil : Gives (HL g g') (veiled P κ ⟨j, s.1, B, n, c₀⟩) (wOf g P κ ⟨j, s.1, B, n, c₀⟩).2 :=
    (nonce_left g g' P κ _).then' ((pad_left g g' P _ _).map _)
  refine moves (d := (unif Digest).bind fun c => (unif Stream).map (c, ·)) ((veil.give _ t).trans ((lawWith_map ..).trans ?_))
    ((lawWith_map ..).trans ?_) fun c => next c.1 c.2 fun cl => ?_
  · rw [box_lot g g' new.1 (kind_w e4 _ _)]; simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, Option.isSome_some, if_true]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.pure_map ..))
  · rw [k.seals, Commit.lot_new new.1 (kind_w e4 _ _), (Draws.sample _).seq]
    simp only [(Draws.sample _).seq, lawWith_pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, if_true]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.pure_map ..))
  · have st := Step.fix (P := P) (c.1, c.2.2) no e1 e3 e4
    refine ⟨rfl, k.gate, k.pads, k.good.step st, k.sealing.fix (c := (c.1, c.2.2)) k.good no e1 e3 e4 cl,
      k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => stays_sealAt k.sealing.apart new.1 cl) fun _ => id, fun {j' B' n' u} d => ?_, fun h' d => ?_⟩
    · obtain ⟨s', f', h', d1, d2, d3⟩ := Memory.at'_eq.1 d
      rcases upd_cases d2 with ⟨q, -⟩ | ⟨-, d2⟩
      · cases q
        cases (Memory.at'_eq.2 ⟨s, (c₀, c.1, c.2.2), h, (k.good.grows st).bound _ _ e1, update_self (j, B, n) _ m.fixed, e4, rfl⟩).symm.trans d
        simp [new.2]
      · have d := (Memory.at'_eq (m := m)).2 ⟨s', f', h', d1, d2, d3⟩
        have ne : u.2.1 ≠ h := fun q => fresh (.inr ⟨_, _, _, _, d, q⟩)
        dsimp only; rw [update_of_ne ne, update_of_ne ne]; exact k.hidden d
    · dsimp only; rw [update_of_ne fun q : h' = h => nomatch (q ▸ d : h.1 = none).symm.trans (handle_eq e4).1]; exact k.coin _ d
theorem settle_step (k : Rel g P κ m a t b r) {W : Content E} {n} (st : Step P m { m with
      settled := update m.settled (W.toFixed, n) (some W), count := m.count + 1
      book := m.book.all (Falls.Wide.Input.name P) P.among (.w W.toFixed n), mus := W.μ :: m.mus })
    (no : m.settled (W.toFixed, n) = none) : ∃ b', lawWith (HR g g') ((codeR P κ).settle m W n b) r = .pure (b', r) ∧ Rel g P κ { m with
      settled := update m.settled (W.toFixed, n) (some W), count := m.count + 1
      book := m.book.all (Falls.Wide.Input.name P) P.among (.w W.toFixed n), mus := W.μ :: m.mus } a t b' r := by
  have worth (j) : Gives (HR g g') ((m.at' j W.toFixed n).elim (pure 0) fun u => Common.image P.T.A <$> u.1.nonce P read (κ.share j))
      ((m.at' j W.toFixed n).elim 0 fun u => Common.image P.T.A (nonceOf g P κ u.1)) := by
    cases e : m.at' j W.toFixed n with
    | none => exact .pure _
    | some u => have := nonce_right g g' P κ u.1; rw [(at'_data e).1] at this; exact this.map _
  let v (h : Handle) (j : Party) : Stream := b.body h - (0, round14 ((if j ∈ P.honest W.t.signers then
    (m.at' j W.toFixed n).elim 0 fun u => Common.image P.T.A (nonceOf g P κ u.1) else 0) + ((if j ∈ (b.pads.touch (Falls.Wide.Input.name P) P.among
      (.w W.toFixed n)).honest P.among (.w W.toFixed n) then innerOf g P (.w W.toFixed n) j else 0) + P.toward (.w W.toFixed n) j).1))
  refine ⟨{ b with pads := b.pads.all (Falls.Wide.Input.name P) P.among (.w W.toFixed n), stream := restream m W.toFixed n _ v b.stream },
    ((all_right g g' P _ _).give _ r).trans ((Draws.each fun j => Draws.ite (fun _ => worth j) (.pure 0)).give _ r), k.seals, k.gate,
    k.pads ▸ rfl, k.good.step st, k.sealing.settle k.good no, k.tossed.of (fun _ => id) fun _ => id, fun {j B n' u} d => ?_, k.coin⟩
  replace d : m.at' j B n' = some u := d
  refine ⟨(k.hidden d).1, fun x e => ?_⟩
  have e : restream m W.toFixed n _ v b.stream u.2.1 = some x := e
  rw [restream_at k.good d] at e; split_ifs at e with q
  · obtain ⟨rfl, rfl, l⟩ := q
    have hon : j ∈ (b.pads.touch (Falls.Wide.Input.name P) P.among (.w W.toFixed n')).honest P.among (.w W.toFixed n') := by
      rw [k.pads, Book.honest, Book.touch_out, k.good.pads.marked, k.good.pads.out, empty_inter, ite_self, sdiff_empty]; exact l
    obtain ⟨a1, a2, a3, -⟩ := at'_data d
    rw [← Option.some.inj e]; dsimp only [v]
    rw [if_pos l, if_pos hon, show m.at' j W.toFixed n' = some u from d, wOf, a1, a2, a3]; rfl
  · exact (k.hidden d).2 x e
theorem unseal_step (k : Rel g P κ m a t b r) {j} {W : Content E} {n u c} {h : Handle} (e : m.at' j W.toFixed n = some (u, h, c))
    (no : ¬ m.opened h) (why : m.settled (W.toFixed, n) = some W) {f f'} (next : ∀ o s', Rel g P κ (m.opens h o) a (s', t.2) { b with seals := s' } r →
      J (ρ := ρ) g g' P κ (s', t.2) r (f (o, a)) (f' (o, { b with seals := s' }))) :
    J g g' P κ t r ((sealing P κ).unseal h u a >>= f) ((codeR P κ).unseal h u b >>= f') := by
  have w := k.sealing.w e
  rw [if_neg no] at w
  have hid := k.hidden e
  dsimp only at w hid
  obtain ⟨x, s⟩ := Option.isSome_iff_exists.1 (w.1.2 (Option.isSome_of_mem why))
  have val : (b.stream h).getD 0 = b.body h - wOf g P κ u := by rw [s, ← hid.2 x s]; rfl
  refine moves (d := unif Seed) (v := fun o => (o, { b with
    seals := t.1.openAt h (.w (W.toFixed.rid P) n j) (c, b.body h - wOf g P κ u) o })) (r' := fun _ => r) ((opens_left w.2.1).trans (by rw [hid.1]; exact PMF.pure_bind ..))
    ((opens_right (k.seals ▸ w.2.1) _ _).trans (by rw [k.seals, val]; rfl)) fun o => ?_
  have st := Step.unseal (P := P) o e no why (w.2.2 ▸ nofun)
  exact next o _ ⟨rfl, k.gate, k.pads, k.good.step st, k.sealing.opens (k.good.grows st) w.2.1 (.inr ⟨_, _, _, _, e, rfl⟩)
    rfl (fun _ _ _ _ => id) rfl rfl rfl hid.2 no k.sealing.named,
    k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => stays_openAt k.sealing.apart w.2.1 nofun) (fun _ => opened_up), k.hidden, k.coin⟩
end Graupel.Resets.Wide.Wait
