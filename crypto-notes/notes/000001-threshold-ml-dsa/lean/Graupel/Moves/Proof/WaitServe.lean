import Graupel.Moves.Proof.WaitStep
/-! # Across resharing, the hop Waits: all requests -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Wait
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide (amongOf_sort)
variable {E : Evaluator} {L : Line} {α β ρ : Type} {g g' : (z : Table' L) → z.Ans} {P : Setting E} {κ : Dealt L}
  {V : Given L} {m : Memory E L} {a : Gate.State} {t : Late} {b : Right E L} {r : Rec}

attribute [local irreducible] each
set_option maxRecDepth 8000
theorem nest {p : Prog _ _ α} {q : Prog _ _ β} {α' β' : Type} {f : α → Prog _ _ α'} {f' : β → Prog _ _ β'} {k k'}
    (h : J (ρ := ρ) g g' P κ t r (p >>= fun x => f x >>= k) (q >>= fun x => f' x >>= k')) : J g g' P κ t r ((p >>= f) >>= k) ((q >>= f') >>= k') := by
  rwa [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
theorem Rel.calm' (k : Rel g P κ V m a t b r) {m'} (st : Step P m m') (slot : ∀ j t y', m'.slot j t = some y' → ∃ y, m.slot j t = some y)
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u) (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener)
    (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed) (e5 : m'.book = m.book) : Rel g P κ V m' a t b r := by
  have := k.calm (a' := a) st slot at' e1 e2 e3 e4; rw [e5, ← k.pads] at this; rw [← k.gate] at this ⊢; exact this
theorem at'_new (G : Slots P m) {j s y k B n} (e : m.slot j s = none) : (m.setSlot j s y).at' k B n = m.at' k B n := by
  simp only [Memory.at', Memory.setSlot_slot]
  refine Option.bind_congr fun s' d => ?_
  obtain ⟨⟨z, d, -⟩, -⟩ := G.bound d
  rw [if_neg fun q => by simp [q.1, q.2, e] at d]; rfl
theorem slot_back {j s y y'} (e : m.slot j s = some y) (k s' z) (h : (m.setSlot j s y').slot k s' = some z) : ∃ y, m.slot k s' = some y :=
  (slot_cases h).elim (fun c => ⟨y, c.1 ▸ c.2.1 ▸ e⟩) fun c => ⟨z, c.2⟩
theorem tests_step (k : Rel g P κ V m a t b r) (stem l' o l) {f f'} (next : let y := testedAll (gOwn g) stem l' o l t.1
      Rel g P κ V m a (y.2, t.2) { b with seals := y.2 } r → J (ρ := ρ) g g' P κ (y.2, t.2) r (f (y.1, a, V)) (f' (y.1, { b with seals := y.2 }))) :
    J g g' P κ t r ((sealing P κ).tests stem l' o l (a, V) >>= f) ((codeR P κ).tests stem l' o l b >>= f') :=
  move (tests_left g g' P κ stem l' o (a, V) l t) (at_ (tests_right g g' P κ stem l' o l b) r)
    (k.seals ▸ next (k.more (testedAll_more _ stem l' o l t.1).1))
theorem lot_step (k : Rel g P κ V m a t b r) {j s x} {h : Handle} (q : handle none m.next = some h) (fr : m.Free x.c j) (e : m.slot j s = none)
    (h1 : j ∈ x.signers) (h2 : L.t x.c ≤ #x.signers) (h3 : m.next + x.extra < caps.blocks) (h4 : m.held (x.c, j) = some x.name) {f f'}
    (next : ∀ c, (¬ (t.1.sealAt h (.coin (P.tid x) j) c).clash → Rel g P κ V { m.setSlot j s ⟨x, m.next, c, none, none⟩ with
        next := m.next + x.extra + 1, tasks := x :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ x ∧ P.tid t' = P.tid x) } a
        (t.1.sealAt h (.coin (P.tid x) j) c, update t.2 h none) { b with seals := t.1.sealAt h (.coin (P.tid x) j) c } r) →
      J (ρ := ρ) g g' P κ (t.1.sealAt h (.coin (P.tid x) j) c, update t.2 h none) r (f (c, a, V))
        (f' (c, { b with seals := t.1.sealAt h (.coin (P.tid x) j) c }))) :
    J g g' P κ t r ((sealing P κ).lot h (x.c, j) s (P.tid x) (a, V) >>= f) ((codeR P κ).lot h (x.c, j) s (P.tid x) b >>= f') := by
  have new := (k.sealing.new h (k.good.coin_new q)).1
  refine moves (d := unif Digest) ((lawWith_map ..).trans ?_) ((lawWith_map ..).trans ?_) fun c => next c fun n => ?_
  · rw [box_lot g g' new (kind_coin q _ _), PMF.map_bind]; exact congrArg _ (funext fun c => by simp [PMF.pure_map])
  · rw [k.seals, Commit.lot_new new (kind_coin q _ _), (Draws.sample _).seq, PMF.map_bind]
    exact congrArg _ (funext fun c => by
      rw [(Draws.sample _).seq]; exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..))
  · refine ⟨rfl, k.gate, k.pads, k.good.step (.coin c q fr e h1 h2 h3 h4), k.sealing.lot k.good q e n,
      k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => stays_sealAt k.sealing.apart new n) fun _ => id, fun d => ?_, fun h' d => ?_⟩
    · have d := (at'_new k.good.slots e).symm.trans d
      dsimp only; rw [update_of_ne (at'_kind d q)]; exact k.hidden d
    · dsimp only; rw [update_apply]; split_ifs; exacts [rfl, k.coin _ d]
theorem fix_step (k : Rel g P κ V m a t b r) {j B n s y c₀} {h : Handle} (e1 : m.bound j B = some s) (e2 : m.slot j s = some y)
    (e3 : B.blocks[n.val / 7]? = some c₀) (e4 : handle (some (Attempt.position n)) (y.no + n / 7) = some h) (fr : m.Free B.t.c j)
    (no : (m.tries j B n).fixed = none) {f f'} (next : ∀ c (x : Stream), let s' := t.1.sealAt h (.w (B.rid P) n j) c
      let t' : Late := (s', update t.2 h (some (x - wOf g P κ V ⟨j, s, B, n, c₀⟩))); let b' := { b with seals := s', body := update b.body h x }
      (¬ s'.clash → Rel g P κ V (m.put j B n { m.tries j B n with fixed := some (c₀, c) }) a t' b' r) →
      J (ρ := ρ) g g' P κ t' r (f ((c, x.2), a, V)) (f' ((c, x.2), b'))) :
    J g g' P κ t r ((sealing P κ).fix h ⟨j, s, B, n, c₀⟩ (a, V) >>= f) ((codeR P κ).fix h ⟨j, s, B, n, c₀⟩ b >>= f') := by
  have fresh := k.good.fix_new e1 e2 e3 e4 fr no
  have new := k.sealing.new h fresh
  refine moves (d := (unif Digest).bind fun c => (unif Stream).map (c, ·))
    (((nonce_left g g' P κ _).give _ t).trans (((pad_left g g' P _ _ _).give _ t).trans ((lawWith_map ..).trans ?_)))
    ((lawWith_map ..).trans ?_) fun c => next c.1 c.2 fun cl => ?_
  · rw [box_lot g g' new.1 (kind_w e4 _ _)]; simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, Option.isSome_some, if_true]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.pure_map ..))
  · rw [k.seals, Commit.lot_new new.1 (kind_w e4 _ _), (Draws.sample _).seq]
    simp only [(Draws.sample _).seq, lawWith_pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, if_true]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.pure_map ..))
  · have st := Step.fix (P := P) c.1 e1 e2 e3 e4 fr no
    refine ⟨rfl, k.gate, k.pads, k.good.step st, k.sealing.fix k.good e1 e2 e3 e4 fr no cl,
      k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => stays_sealAt k.sealing.apart new.1 cl) fun _ => id, fun {j' B' n' u} d => ?_, fun h' d => ?_⟩
    · obtain ⟨s', y', f', h', d1, d2, d3, d4⟩ := Memory.at'_eq.1 d
      rw [Memory.put_tries] at d3; split_ifs at d3 with q
      · obtain ⟨rfl, rfl, rfl⟩ := q
        cases (Memory.at'_eq.2 ⟨s, y, (c₀, c.1), h, (k.good.grows st).bound _ _ _ e1, e2, by simp [Memory.put_tries], e4, rfl⟩).symm.trans d
        simp [new.2]
      · have d := (Memory.at'_eq (m := m)).2 ⟨s', y', f', h', d1, d2, d3, d4⟩
        have ne : u.2.1 ≠ h := fun q => fresh (.inr ⟨_, _, _, _, d, q⟩)
        dsimp only; rw [update_of_ne ne, update_of_ne ne]; exact k.hidden d
    · dsimp only; rw [update_of_ne fun q : h' = h => nomatch (q ▸ d : h.1 = none).symm.trans (handle_eq e4).1]; exact k.coin _ d
theorem settle_step (k : Rel g P κ V m a t b r) {W : Content E L} {n} (st : Step P m { m with
      settled := update m.settled W.toFixed (update (m.settled W.toFixed) n (some (W.t.signers \ (m.book W.t.c).marked)))
      count := m.count + 1, book := m.booked W.t.c (·.all (Input.name P) Input.set (.w W.toFixed n)), mus := W.μ :: m.mus })
    (no : m.settled W.toFixed n = none) : ∃ b', lawWith (HR g g') ((codeR P κ).settle m W n b) r = .pure (b', r) ∧ Rel g P κ V { m with
      settled := update m.settled W.toFixed (update (m.settled W.toFixed) n (some (W.t.signers \ (m.book W.t.c).marked)))
      count := m.count + 1, book := m.booked W.t.c (·.all (Input.name P) Input.set (.w W.toFixed n)), mus := W.μ :: m.mus } a t b' r := by
  have worth (j) : Gives (HR g g') (m.worth P (fun z => table (.place z)) (fun z => table (.top z)) (κ.2 (W.t.c, j)) (.w W.toFixed n) j)
      ((m.at' j W.toFixed n).elim 0 fun u => (Common.image P.T.A (nonceOf g P κ u.1), 0)) := by
    show Gives _ (Option.elim (m.at' j W.toFixed n) _ _) _
    cases e : m.at' j W.toFixed n with
    | none => exact .pure _
    | some u => have := nonce_right g g' P κ u.1; rw [(at'_data e).1, (at'_data e).2.1] at this; exact this.map _
  let v (h : Handle) (j : Party) : Stream := b.body h - (0, round14 ((if j ∈ W.t.signers \ (m.book W.t.c).marked then
    (m.at' j W.toFixed n).elim 0 fun u => (Common.image P.T.A (nonceOf g P κ u.1), 0) else 0) + if j ∈ ((m.book W.t.c).touch (Input.name P) Input.set
      (.w W.toFixed n)).honest Input.set (.w W.toFixed n) then padOf g P V W.t.c (.w W.toFixed n) j else 0).1)
  refine ⟨{ b with
      pads := (m.booked W.t.c (·.all (Input.name P) Input.set (.w W.toFixed n)), V), stream := restream m W.toFixed n _ v b.stream },
    ((k.pads ▸ all_right g g' P V _ m.book _).give _ r).trans ((Draws.each fun j => Draws.ite (fun _ => worth j) (.pure 0)).give _ r), k.seals, k.gate,
    rfl, k.good.step st, k.sealing.settle k.good no, k.tossed.of (fun _ => id) fun _ => id, fun {j B n' u} d o => ?_, k.coin⟩
  replace d : m.at' j B n' = some u := d
  refine ⟨(k.hidden d o).1, fun x e => ?_⟩
  have e : restream m W.toFixed n _ v b.stream u.2.1 = some x := e
  rw [restream_at k.good d] at e; split_ifs at e with q
  · obtain ⟨rfl, rfl, l⟩ := q
    have out : Input.w W.toFixed n' ∉ (m.book W.t.c).seen := fun q => by simpa [no] using k.good.pads.fresh _ _ _ q
    have hon : j ∈ ((m.book W.t.c).touch (Input.name P) Input.set (.w W.toFixed n')).honest Input.set (.w W.toFixed n') := by
      rw [Book.honest, Book.touch_out, if_pos ⟨rfl, out⟩, sdiff_inter_self_right]; exact l
    obtain ⟨a1, a2, a3, -⟩ := at'_data d
    rw [← Option.some.inj e]; dsimp only [v]
    rw [if_pos l, if_pos hon, show m.at' j W.toFixed n' = some u from d, wOf, a1, a2, a3]; rfl
  · exact (k.hidden d o).2 x e
theorem unseal_step (k : Rel g P κ V m a t b r) {j B n u c} {h : Handle} (e : m.at' j B n = some (u, h, c)) (no : ¬ m.opened h)
    (why : j ∈ (m.settled B n).getD ∅ ∨ m.falling = some (B.t.c, j)) {f f'} (next : ∀ o s' b', b'.gate = a → (∀ a', Rel g P κ V
      { m.opens h o with book := if j ∈ (m.settled B n).getD ∅ then m.book else m.reads P j B n } a' (s', t.2) { b' with gate := a' } r) →
      J (ρ := ρ) g g' P κ (s', t.2) r (f (o, a, V)) (f' (o, b'))) :
    J g g' P κ t r ((sealing P κ).unseal h u (a, V) >>= f) ((codeR P κ).unseal h u b >>= f') := by
  have w := k.sealing.w e
  rw [if_neg no] at w
  have hid := k.hidden e no
  obtain ⟨a1, a2, a3, a4, -⟩ := at'_data e
  dsimp only at w hid a1 a2 a3 a4
  let bk := if j ∈ (m.settled B n).getD ∅ then m.book else m.reads P j B n
  have val : Gives (HR g g') ((b.stream h).elim (do
      let y ← u.nonce P (fun z => table (.place z)) (κ.2 (u.B.t.c, u.j))
      let v ← edges P (padR P) u.B.t.c (.w, ⟨u.B.rid P, u.a, 0⟩) u.j (u.B.t.signers.erase u.j).sort b.pads
      pure (b.body h - (0, round14 (Common.image P.T.A y + v.1.1)), v.2)) fun x => pure (x, b.pads)) (b.body h - wOf g P κ V u, bk, V) := by
    cases s : b.stream h with
    | some x => rw [← hid.2 x s, show bk = m.book from if_pos (w.1.1 (by rw [s]; rfl)), ← k.pads]; exact .pure _
    | none =>
      refine (nonce_right g g' P κ u).then' ((k.pads ▸ edges_right g g' P V _ _ _ _ m.book).then' ?_)
      rw [show bk = m.reads P j B n from if_neg fun q => by simpa [s] using w.1.2 q, ← amongOf_sort (cellOf g V _) _
        (by rw [a1, a2]; exact (k.good.slots.signer a4).1), a1, a2, a3, wOf, a1, a2, a3]
      exact .pure _
  refine moves (d := unif Seed) ((opens_left w.2.1).trans (by rw [hid.1]; exact PMF.pure_bind ..))
    ((val.give _ r).trans (opens_right (k.seals ▸ w.2.1) _ _)) fun o => ?_
  have st := Step.unseal (P := P) o e no why (w.2.2 ▸ nofun)
  rw [k.seals]
  exact next o _ _ k.gate fun a' => ⟨rfl, rfl, rfl, k.good.step st, k.sealing.opens (k.good.grows st) w.2.1 (.inr ⟨_, _, _, _, e, rfl⟩)
    (fun _ _ y h => ⟨y, h⟩) (fun _ _ _ _ => id) rfl rfl rfl hid.2 no k.sealing.named,
    k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => stays_openAt k.sealing.apart w.2.1 nofun) (fun _ => opened_up),
    fun d n => k.hidden d fun o => n (opened_up o), k.coin⟩
theorem note_same (m : Memory E L) (B n H μ l') : (sealing P κ).note m B n H μ l' = (codeR P κ).note m B n H μ l' := rfl
theorem serve_sim (k : Rel g P κ V m a t b r) (live : ¬ Dead m t) (x : Call E L) :
    J g g' P κ t r ((sealing P κ).serve P x (m, a, V)) ((codeR P κ).serve P x (m, b)) := by
  have end' {ρ : Type} {m' a' t' b' r'} (v : ρ) (h : ¬ t'.1.clash → Rel g P κ V m' a' t' b' r') :
      J g g' P κ t' r' (pure (v, m', a', V)) (pure (v, m', b')) := by
    by_cases c : t'.1.clash; exacts [.pure (.inl (.inr (.inr c))), done (h c) v]
  cases x
  case ora z => exact ora_step k live z
  case read c x => exact shown_step k c x
  case give c x v => exact given_step k c x v
  all_goals simp only [Code.serve]
  case coin =>
    split; swap; · exact done k _
    split_ifs with c; swap; · exact done k _
    exact lot_step k ‹_› c.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 c.2.1 fun _ h => end' _ h
  case reveal j s l' =>
    split; swap; · exact done k _
    split; swap; · exact done k _
    rename_i y e _ h q
    split_ifs with c; swap; · exact done k _
    refine tests_step k _ _ _ _ fun k' => bare_step ((if_neg c.2.2.1).mp (k'.sealing.coin e q)) (k.coin h (handle_eq q).1) rfl _ _ _
      fun u x n => done (k.bare (.reveal n e q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) e q c.2.2.1 (testedAll_more ..).1 (slot_back e)
        (fun _ _ _ _ d => (at'_slot (y' := { y with l := some l' }) e rfl).symm.trans d) rfl rfl rfl rfl fun z l => ?_) _
    rcases List.mem_cons.1 l with rfl | l
    exacts [.inr ⟨rfl, c.2.2.2.2, fun i l => (testedAll_more ..).2 i ((mem_sort _).2 l)⟩, .inl l]
  case toss j s o =>
    split; swap; · exact done k _
    rename_i e
    split_ifs with c; swap; · exact done k _
    refine tests_step k _ _ _ _ fun k' => ?_
    dsimp only; split_ifs; swap; · exact done k' _
    refine coin_step k' (fun d => live (d.imp id (.imp id fun d => (testedAll_more ..).1.clash ▸ d))) _ _ _ fun b' r' k'' => ?_
    refine draws (d_streams (givesL g g') _ _) (d_streams (givesR g g') _ _) fun α => done ?_ _
    exact k''.calm' (.toss _ _ e c (List.length_ofFn ..)) (slot_back e) (fun _ _ _ _ d => (at'_slot e (by rfl)).symm.trans d) rfl rfl rfl rfl rfl
  case bind j s =>
    refine done ?_ _
    cases e : (m.slot j s).bind (·.B) with
    | none => exact k
    | some B =>
      simp only [Option.elim]; split_ifs with c; swap; · exact k
      have st := Step.bind e c.1 c.2.1 c.2.2
      refine k.calm' st (fun _ _ y h => ⟨y, h⟩) (fun k' B' n u h => ?_) rfl rfl rfl rfl rfl
      obtain ⟨s', y, f', h', e1, e2, e3, e4⟩ := Memory.at'_eq.1 h
      obtain ⟨s'', d⟩ := Option.isSome_iff_exists.1 (k.good.chain.fixed e3).1
      exact Memory.at'_eq.2 ⟨s', y, f', h', d.trans (((k.good.grows st).bound _ _ _ d).symm.trans e1), e2, e3, e4⟩
  case fix =>
    split; swap; · exact done k _
    rename_i u e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨s, e1, y, e2, c₀, e3, h, e4, rfl⟩ := e
    split_ifs with c; swap; · exact done k _
    exact fix_step k e1 e2 e3 e4 c.1 c.2 fun _ _ h => end' _ h
  case ask =>
    split_ifs with c; swap; · exact done k _
    exact drawsMap (d_digest (givesL g g') _ _) (d_digest (givesR g g') _ _) fun μ =>
      done (k.still (.ask _ μ c.1 c.2.1 c.2.2) rfl (fun _ _ _ => at'_many fun _ => rfl) rfl rfl rfl rfl rfl) _
  case settle =>
    split_ifs with c; swap; · exact done k _
    obtain ⟨b', e, k'⟩ := settle_step (g' := g') k (.settle c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2) c.2.1
    exact move rfl e (done k' _)
  case bare j s =>
    split; swap; · exact done k _
    rename_i y h e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨y, e, h, q, rfl, rfl⟩ := e
    split_ifs with c; swap; · exact done k _
    exact bare_step ((if_neg c.2).mp (k.sealing.coin e q)) (k.coin h (handle_eq q).1) k.seals _ _ _ fun u x n =>
      done (k.bare (.bare n e q c.1 c.2) e q c.2 (.refl _) (fun _ _ y h => ⟨y, h⟩) (fun _ _ _ _ => id) rfl rfl rfl rfl fun _ => .inl) _
  case «unseal» j B n =>
    split; swap; · exact done k _
    rename_i u h c e
    by_cases w : ¬ m.opened h ∧ (j ∈ (m.settled B n).getD ∅ ∨ m.falling = some (B.t.c, j))
    swap; · rw [if_neg w, if_neg w]; exact done k _
    rw [if_pos w, if_pos w, show m.opener h = none from ((if_neg w.1).mp (k.sealing.w e).2).2]
    refine unseal_step k e w.1 w.2 fun o s' b' q k' => ?_
    cases (m.tries j B n).asked with
    | none => exact done (q ▸ k' _) _
    | some v => exact gate_step q (.free ..) _ _ (Functor.map_map ..) fun y => done (k' y.2) _
  case emit =>
    split; swap; · exact done k _
    split_ifs with c; swap; · exact done k _
    exact gate_step k.gate (.send _ _ _ _ 0) _ _ rfl fun y => done ((k.still (.emit c.1 c.2.1 c.2.2) rfl (fun _ _ _ => at'_many fun _ => rfl) rfl rfl rfl rfl rfl).regate y.2) _
  case steer j B n o =>
    split; swap; · exact done k _
    rename_i u h own W msg e e'
    split_ifs with c; swap; · exact done k _
    refine tests_step k _ _ _ _ fun k' => ?_
    dsimp only; split_ifs with all; swap; · exact done k' _
    obtain ⟨-, -, -, ⟨u', d, q⟩, -⟩ := k.good.chain.asked e'
    cases e.symm.trans d
    have q : (W.x n).2 j = some own := q
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (all j (k.good.slots.signer (at'_data e).2.2.2.1).1)
    have op := k.sealing.own e (by simpa only [q, Option.getD_some] using (testedAll_some k.sealing.apart hx).1)
    obtain ⟨v, ev⟩ := Option.isSome_iff_exists.1 (k.good.seals.opened _ op)
    have same : update m.opener h (some v) = m.opener := update_eq_self_iff.2 ev.symm
    dsimp only at ev
    rw [ev]
    refine move rfl rfl ?_
    dsimp only; rw [same]
    split_ifs; swap; · exact done k' _
    refine drawsMap (d_steer (givesL g g') _ _ _) (d_steer (givesR g g') _ _ _) fun p => done ?_ _
    have st := Step.steer (P := P) v o p e c.1 (fun _ w => Option.some.inj (ev.symm.trans w)) c.2.1 c.2.2
    rw [same] at st
    exact k'.calm' st (fun _ _ y h => ⟨y, h⟩) (fun _ _ _ _ d => (at'_put (by rfl)).symm.trans d) rfl rfl rfl rfl rfl
  case tell j B n =>
    split; swap; · exact done k _
    rename_i y e
    split_ifs with c; swap; · exact done k _
    obtain ⟨rfl, rfl, -, w, -⟩ := k.good.chain.live e
    refine moves (((d_value (givesL g g') y _).seq _ t).trans (congrArg _ (funext fun v => (pad_left g g' P _ _ _).giveMap _ t)))
      (((d_value (givesR g g') y _).seq _ r).trans (congrArg _ (funext fun v => (k.pads ▸ pad_right g g' P V _ m.book _ _).giveMap _ r)))
      fun v => ?_
    rw [show (y.onValue P).batch = y.B from w]
    exact done (k.booked (.tell e c.1 c.2) rfl (fun _ _ _ => at'_put (m := m) (y := { m.tries y.j y.B n with told := true }) rfl) rfl rfl rfl rfl) _
  case close j B n v' =>
    split; swap; · exact done k _
    rename_i y l' e e'
    by_cases c : m.Free B.t.c j ∧ (m.tries j B n).told ∧ (m.tries j B n).closed = none
    swap; · rw [if_neg c, if_neg c]; exact done k _
    rw [if_pos c, if_pos c]
    obtain ⟨rfl, rfl, -, w, -⟩ := k.good.chain.live e
    have rel (f) (l : m.freed ⊆ f) := k.booked (.close f e e' c.1 c.2.1 c.2.2 l) rfl
      (fun _ _ _ => at'_put (m := m) (y := { m.tries y.j y.B n with closed := some (v', l') }) rfl) rfl rfl rfl rfl
    refine nest (draws (d_response (givesL g g') y _ _ _) (d_response (givesR g g') y _ _ _) fun z =>
      nest (move (at_ (pad_left g g' P _ _ _) t) (at_ (k.pads ▸ pad_right g g' P V _ m.book _ _) r) (nest (draws (d_lock (givesL g g') y _ _ _)
        (d_lock (givesR g g') y _ _ _) fun f => nest (move (at_ (pad_left g g' P _ _ _) t) (at_ (pad_right g g' P _ _ _ _ _) r) ?_)))))
    show J g g' P κ t r (pure (_, ite .., _)) (pure (_, ite .., _))
    dsimp only
    rw [show (y.onResponse P v').batch = y.B from w, show (y.onLock P v' l').batch = y.B from w, update_idem, update_self, ← note_same]
    split_ifs
    · obtain ⟨f, l, q⟩ := note_eq (sealing P κ) { m.put y.j y.B n { m.tries y.j y.B n with closed := some (v', l') } with
        book := update m.book y.B.t.c (((m.book y.B.t.c).send (Input.name P) Input.set (y.onResponse P v') y.j).send (Input.name P)
          Input.set (y.onLock P v' l') y.j) } y.B n _ y.W.μ l'
      rw [q]; exact done (rel f l) _
    · exact done (rel _ (List.Subset.refl _)) _
  case mark i =>
    split_ifs with c; swap; · exact done k _
    exact move rfl (at_ ((k.pads ▸ run_right g g' P V _ m.book (x := .mark i.2) (.pure _)).map _) r)
      (done (k.booked (.mark c.1 c.2) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl) _)
  case sync j B n u =>
    split; swap; · exact done k _
    rename_i c i x e e'
    split; swap; · exact done k _
    rename_i w
    have q : x.batch.t.c = c := by rw [(k.good.chain.input e').1, w.1]
    have rel (f) (l : m.freed ⊆ f) := k.booked (.sync f e w.2.1 w.2.2.1 w.2.2.2.1 l) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl
    refine move rfl (at_ ((k.pads ▸ run_right g g' P V _ m.book (x := .drop x i) (.pure _)).map _) r) ?_
    rw [q]
    cases x
    case lock =>
      show J g g' P κ t r (pure (_, ite .., _)) (pure (_, ite .., _))
      rw [← note_same]
      split_ifs
      · obtain ⟨f, l, q⟩ := note_eq (sealing P κ) { m with book := m.booked c (·.drop Input.set _ i) } B n _ _ _
        rw [q]; exact done (rel f l) _
      · exact done (rel _ (List.Subset.refl _)) _
    all_goals exact done (rel _ (List.Subset.refl _)) _
  case finish =>
    refine done ?_ _
    split_ifs with c; swap; · exact k
    cases e : m.falling with
    | none => rwa [show { m with falling := none } = m by rw [← e]]
    | some i => exact k.still (.finish e (c i e).1 (c i e).2) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl
end Graupel.Reshare.Moves.Wide.Wait
