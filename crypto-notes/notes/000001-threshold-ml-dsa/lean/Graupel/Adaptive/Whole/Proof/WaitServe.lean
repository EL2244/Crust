import Graupel.Adaptive.Whole.Proof.WaitStep
/-! # The hop Waits: all requests -/
noncomputable section
namespace Graupel.Falls.Wide.Wait
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} {α β ρ : Type} {g g' : (z : Table') → z.Ans} {P : Setting E} {κ : Dealt}
  {m : Memory E} {a : Gate.State} {t : Late} {b : Right E} {r : Rec}

attribute [local irreducible] each
set_option maxRecDepth 8000
theorem nest {p : Prog _ _ α} {q : Prog _ _ β} {α' β' : Type} {f : α → Prog _ _ α'} {f' : β → Prog _ _ β'} {k k'}
    (h : J (ρ := ρ) g g' P κ t r (p >>= fun x => f x >>= k) (q >>= fun x => f' x >>= k')) : J g g' P κ t r ((p >>= f) >>= k) ((q >>= f') >>= k') := by
  rwa [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
theorem Rel.calm' (k : Rel g P κ m a t b r) {m'} (st : Step P m m') (slot : ∀ j t y', m'.slot j t = some y' → ∃ y, m.slot j t = some y)
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u) (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener)
    (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed) (e5 : m'.book = m.book) : Rel g P κ m' a t b r := by
  have := k.calm (a' := a) st slot at' e1 e2 e3 e4; rw [e5, ← k.pads] at this; rw [← k.gate] at this ⊢; exact this
theorem at'_new (G : Slots P m) {j s y k B n} (e : m.slot j s = none) : (m.setSlot j s y).at' k B n = m.at' k B n := by
  simp only [Memory.at', Memory.setSlot_slot]
  refine Option.bind_congr fun s' d => ?_
  obtain ⟨⟨z, d, -⟩, -⟩ := G.bound d
  rw [if_neg fun q => by simp [q.1, q.2, e] at d]; rfl
theorem slot_back {j s y y'} (e : m.slot j s = some y) (k s' z) (h : (m.setSlot j s y').slot k s' = some z) : ∃ y, m.slot k s' = some y :=
  (slot_cases h).elim (fun c => ⟨y, c.1 ▸ c.2.1 ▸ e⟩) fun c => ⟨z, c.2⟩
theorem tests_step (k : Rel g P κ m a t b r) (stem L o l) {f f'} (next : let y := testedAll (gOwn g) stem L o l t.1
      Rel g P κ m a (y.2, t.2) { b with seals := y.2 } r → J (ρ := ρ) g g' P κ (y.2, t.2) r (f (y.1, a)) (f' (y.1, { b with seals := y.2 }))) :
    J g g' P κ t r ((sealing P κ).tests stem L o l a >>= f) ((codeR P κ).tests stem L o l b >>= f') :=
  move (tests_left g g' P κ stem L o a l t) (at_ (tests_right g g' P κ stem L o l b) r)
    (k.seals ▸ next (k.more (testedAll_more _ stem L o l t.1).1))
theorem lot_step (k : Rel g P κ m a t b r) {j s x} {h : Handle} (q : handle none m.next = some h) (fr : m.Free j) (e : m.slot j s = none)
    (h1 : j ∈ x.signers) (h2 : P.n ≤ #x.signers) (h3 : m.next + x.extra < caps.blocks) {f f'}
    (next : ∀ c, (¬ (t.1.sealAt h (.coin (P.tid x) j) c).clash → Rel g P κ { m.setSlot j s ⟨x, m.next, c, none, none⟩ with
        next := m.next + x.extra + 1, tasks := x :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ x ∧ P.tid t' = P.tid x) } a
        (t.1.sealAt h (.coin (P.tid x) j) c, update t.2 h none) { b with seals := t.1.sealAt h (.coin (P.tid x) j) c } r) →
      J (ρ := ρ) g g' P κ (t.1.sealAt h (.coin (P.tid x) j) c, update t.2 h none) r (f (c, a)) (f' (c, { b with seals := t.1.sealAt h (.coin (P.tid x) j) c }))) :
    J g g' P κ t r ((sealing P κ).lot h j s (P.tid x) a >>= f) ((codeR P κ).lot h j s (P.tid x) b >>= f') := by
  have new := (k.sealing.new h (k.good.coin_new q)).1
  refine moves (d := unif Digest) ((lawWith_map ..).trans ?_) ((lawWith_map ..).trans ?_) fun c => next c fun n => ?_
  · rw [box_lot g g' new (kind_coin q _ _), PMF.map_bind]; exact congrArg _ (funext fun c => by simp [PMF.pure_map])
  · rw [k.seals, Commit.lot_new new (kind_coin q _ _), (Draws.sample _).seq, PMF.map_bind]
    exact congrArg _ (funext fun c => by
      rw [(Draws.sample _).seq]; exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..))
  · refine ⟨rfl, k.gate, k.pads, k.good.step (.coin c q fr e h1 h2 h3), k.sealing.lot k.good q e n,
      k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => stays_sealAt k.sealing.apart new n) fun _ => id, fun d => ?_, fun h' d => ?_⟩
    · have d := (at'_new k.good.slots e).symm.trans d
      dsimp only; rw [update_of_ne (at'_kind d q)]; exact k.hidden d
    · dsimp only; rw [update_apply]; split_ifs; exacts [rfl, k.coin _ d]
theorem fix_step (k : Rel g P κ m a t b r) {j B n s y c₀} {h : Handle} (e1 : m.bound j B = some s) (e2 : m.slot j s = some y)
    (e3 : B.blocks[n.val / 7]? = some c₀) (e4 : handle (some (Attempt.position n)) (y.no + n / 7) = some h) (fr : m.Free j)
    (no : (m.tries j B n).fixed = none) {f f'} (next : ∀ c (x : Stream), let s' := t.1.sealAt h (.w (B.rid P) n j) c
      let t' : Late := (s', update t.2 h (some (x - wOf g P κ ⟨j, s, B, n, c₀⟩))); let b' := { b with seals := s', body := update b.body h x }
      (¬ s'.clash → Rel g P κ (m.put j B n { m.tries j B n with fixed := some (c₀, c) }) a t' b' r) →
      J (ρ := ρ) g g' P κ t' r (f ((c, x.2), a)) (f' ((c, x.2), b'))) :
    J g g' P κ t r ((sealing P κ).fix h ⟨j, s, B, n, c₀⟩ a >>= f) ((codeR P κ).fix h ⟨j, s, B, n, c₀⟩ b >>= f') := by
  have fresh := k.good.fix_new e1 e2 e3 e4 fr no
  have new := k.sealing.new h fresh
  refine moves (d := (unif Digest).bind fun c => (unif Stream).map (c, ·))
    (((nonce_left g g' P κ _).give _ t).trans (((pad_left g g' P _ _).give _ t).trans ((lawWith_map ..).trans ?_)))
    ((lawWith_map ..).trans ?_) fun c => next c.1 c.2 fun cl => ?_
  · rw [box_lot g g' new.1 (kind_w e4 _ _)]; simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.bind_map, Option.isSome_some, if_true]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.pure_map ..))
  · rw [k.seals, Commit.lot_new new.1 (kind_w e4 _ _), (Draws.sample _).seq]
    simp only [(Draws.sample _).seq, lawWith_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.bind_map, if_true]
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
theorem settle_step (k : Rel g P κ m a t b r) {W : Content E} {n} (st : Step P m { m with
      settled := update m.settled W.toFixed (update (m.settled W.toFixed) n (some (W.t.signers \ m.book.marked)))
      count := m.count + 1, book := m.book.all (Input.name P) Input.set (.w W.toFixed n), mus := W.μ :: m.mus })
    (no : m.settled W.toFixed n = none) : ∃ b', lawWith (HR g g') ((codeR P κ).settle m W n b) r = .pure (b', r) ∧ Rel g P κ { m with
      settled := update m.settled W.toFixed (update (m.settled W.toFixed) n (some (W.t.signers \ m.book.marked)))
      count := m.count + 1, book := m.book.all (Input.name P) Input.set (.w W.toFixed n), mus := W.μ :: m.mus } a t b' r := by
  have worth (j) : Gives (HR g g') (m.worth P (fun z => table (.place z)) (fun z => table (.top z)) (κ.2 j) (.w W.toFixed n) j)
      ((m.at' j W.toFixed n).elim 0 fun u => (Common.image P.T.A (nonceOf g P κ u.1), 0)) := by
    show Gives _ (Option.elim (m.at' j W.toFixed n) _ _) _
    cases e : m.at' j W.toFixed n with
    | none => exact .pure _
    | some u => have := nonce_right g g' P κ u.1; rw [(at'_data e).1] at this; exact this.map _
  let v (h : Handle) (j : Party) : Stream := b.body h - (0, round14 ((if j ∈ W.t.signers \ m.book.marked then
    (m.at' j W.toFixed n).elim 0 fun u => (Common.image P.T.A (nonceOf g P κ u.1), 0) else 0) + if j ∈ (b.pads.touch (Input.name P) Input.set
      (.w W.toFixed n)).honest Input.set (.w W.toFixed n) then padOf g P (.w W.toFixed n) j else 0).1)
  refine ⟨{ b with pads := b.pads.all (Input.name P) Input.set (.w W.toFixed n), stream := restream m W.toFixed n _ v b.stream },
    ((all_right g g' P _ _).give _ r).trans ((Draws.each fun j => Draws.ite (fun _ => worth j) (.pure 0)).give _ r), k.seals, k.gate,
    k.pads ▸ rfl, k.good.step st, k.sealing.settle k.good no, k.tossed.of (fun _ => id) fun _ => id, fun {j B n' u} d => ?_, k.coin⟩
  replace d : m.at' j B n' = some u := d
  refine ⟨(k.hidden d).1, fun x e => ?_⟩
  have e : restream m W.toFixed n _ v b.stream u.2.1 = some x := e
  rw [restream_at k.good d] at e; split_ifs at e with q
  · obtain ⟨rfl, rfl, l⟩ := q
    have out : Input.w W.toFixed n' ∉ m.book.seen := fun q => by simpa [no] using k.good.pads.fresh _ _ q
    have hon : j ∈ (b.pads.touch (Input.name P) Input.set (.w W.toFixed n')).honest Input.set (.w W.toFixed n') := by
      rw [k.pads, Book.honest, Book.touch_out, if_pos ⟨rfl, out⟩, sdiff_inter_self_right]; exact l
    obtain ⟨a1, a2, a3, -⟩ := at'_data d
    rw [← Option.some.inj e]; dsimp only [v]
    rw [if_pos l, if_pos hon, show m.at' j W.toFixed n' = some u from d, wOf, a1, a2, a3]; rfl
  · exact (k.hidden d).2 x e
theorem unseal_step (k : Rel g P κ m a t b r) {j B n u c} {h : Handle} (e : m.at' j B n = some (u, h, c)) (no : ¬ m.opened h)
    (why : j ∈ (m.settled B n).getD ∅ ∨ m.falling = some j) {f f'} (next : ∀ o s' b', b'.gate = a → (∀ a', Rel g P κ
      { m.opens h o with book := if j ∈ (m.settled B n).getD ∅ then m.book else m.reads P j B n } a' (s', t.2) { b' with gate := a' } r) →
      J (ρ := ρ) g g' P κ (s', t.2) r (f (o, a)) (f' (o, b'))) :
    J g g' P κ t r ((sealing P κ).unseal h u a >>= f) ((codeR P κ).unseal h u b >>= f') := by
  have w := k.sealing.w e
  rw [if_neg no] at w
  have hid := k.hidden e
  obtain ⟨a1, a2, a3, a4, -⟩ := at'_data e
  dsimp only at w hid a1 a2 a3 a4
  let bk := if j ∈ (m.settled B n).getD ∅ then m.book else m.reads P j B n
  have val : Gives (HR g g') ((b.stream h).elim (do
      let y ← u.nonce P (fun z => table (.place z)) (κ.2 u.j)
      let v ← edges P (padR P) (.w, ⟨u.B.rid P, u.a, 0⟩) u.j (u.B.t.signers.erase u.j).sort b.pads
      pure (b.body h - (0, round14 (Common.image P.T.A y + v.1.1)), v.2)) fun x => pure (x, b.pads)) (b.body h - wOf g P κ u, bk) := by
    cases s : b.stream h with
    | some x => rw [← hid.2 x s, show bk = b.pads from (if_pos (w.1.1 (by rw [s]; rfl))).trans k.pads.symm]; exact .pure _
    | none =>
      refine (nonce_right g g' P κ u).then' ((edges_right g g' P _ _ _ _).then' ?_)
      rw [show bk = m.reads P j B n from if_neg fun q => by simpa [s] using w.1.2 q, ← amongOf_sort (fun z => g (.pad z)) _
        (by rw [a1, a2]; exact (k.good.slots.signer a4).1), k.pads, a1, a2, a3, wOf, a1, a2, a3]
      exact .pure _
  refine moves (d := unif Seed) ((opens_left w.2.1).trans (by rw [hid.1]; exact PMF.pure_bind ..))
    ((val.give _ r).trans (opens_right (k.seals ▸ w.2.1) _ _)) fun o => ?_
  have st := Step.unseal (P := P) o e no why (w.2.2 ▸ nofun)
  rw [k.seals]
  exact next o _ _ k.gate fun a' => ⟨rfl, rfl, rfl, k.good.step st, k.sealing.opens (k.good.grows st) w.2.1 (.inr ⟨_, _, _, _, e, rfl⟩)
    (fun _ _ y h => ⟨y, h⟩) (fun _ _ _ _ => id) rfl rfl rfl hid.2 no k.sealing.named,
    k.tossed.of (fun _ d => d.back rfl fun _ _ _ _ _ => stays_openAt k.sealing.apart w.2.1 nofun) (fun _ => opened_up), k.hidden, k.coin⟩
theorem note_same (m : Memory E) (B n H μ l') : (sealing P κ).note m B n H μ l' = (codeR P κ).note m B n H μ l' := rfl
theorem serve_sim (k : Rel g P κ m a t b r) (live : ¬ Dead m t) (x : Call E) :
    J g g' P κ t r ((sealing P κ).serve P x (m, a)) ((codeR P κ).serve P x (m, b)) := by
  have end' {ρ : Type} {m' a' t' b' r'} (v : ρ) (h : ¬ t'.1.clash → Rel g P κ m' a' t' b' r') :
      J g g' P κ t' r' (pure (v, m', a')) (pure (v, m', b')) := by
    by_cases c : t'.1.clash; exacts [.pure (.inl (.inr (.inr c))), done (h c) v]
  have calm {m'} (st : Step P m m') (e0 : m'.slot = m.slot) (at' : ∀ j B a, m'.at' j B a = m.at' j B a) (e1 : m'.opened = m.opened)
      (e2 : m'.opener = m.opener) (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed) (e5 : m'.book = m.book) : Rel g P κ m' a t b r := by
    have := k.same st e0 at' e1 e2 e3 e4 a; rw [e5, ← k.pads] at this; rw [← k.gate] at this ⊢; exact this
  cases x
  case ora z => exact ora_step k live z
  all_goals simp only [Code.serve]
  case coin =>
    split; swap; · exact done k _
    split_ifs with c; swap; · exact done k _
    exact lot_step k ‹_› c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 fun _ h => end' _ h
  case reveal j s L =>
    split; swap; · exact done k _
    split; swap; · exact done k _
    rename_i y e _ h q
    split_ifs with c; swap; · exact done k _
    refine tests_step k _ _ _ _ fun k' => bare_step ((if_neg c.2.2.1).mp (k'.sealing.coin e q)) (k.coin h (handle_eq q).1) rfl _ _ _
      fun u x n => done (k.bare (.reveal n e q c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) e q c.2.2.1 (testedAll_more ..).1 (slot_back e)
        (fun _ _ _ _ d => (at'_slot (y' := { y with L := some L }) e rfl).symm.trans d) rfl rfl rfl rfl fun z l => ?_) _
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
      done (calm (.ask _ μ c.1 c.2.1 c.2.2) rfl (fun _ _ _ => at'_many fun _ => rfl) rfl rfl rfl rfl rfl) _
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
    by_cases w : ¬ m.opened h ∧ (j ∈ (m.settled B n).getD ∅ ∨ m.falling = some j)
    swap; · rw [if_neg w, if_neg w]; exact done k _
    rw [if_pos w, if_pos w, show m.opener h = none from ((if_neg w.1).mp (k.sealing.w e).2).2]
    refine unseal_step k e w.1 w.2 fun o s' b' q k' => ?_
    cases (m.tries j B n).asked with
    | none => exact done (q ▸ k' _) _
    | some v => exact gate_step q (.free ..) _ _ fun y => done (k' y.2) _
  case emit =>
    split; swap; · exact done k _
    split_ifs with c; swap; · exact done k _
    exact moves ((d_gate (givesL g g') (.send _ _ _ _ 0) a) t) (((d_gate (givesR g g') (.send _ _ _ _ 0) b.gate).seqMap _ r).trans (by rw [k.gate])) fun y =>
      done ((calm (.emit c.1 c.2.1 c.2.2) rfl (fun _ _ _ => at'_many fun _ => rfl) rfl rfl rfl rfl rfl).regate y.2) _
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
    have := k.same (.tell e c.1 c.2) rfl (fun _ _ _ => at'_put (m := m) (y := { m.tries j B n with told := true }) rfl) rfl rfl rfl rfl a
    refine moves (((d_value (givesL g g') y _).seq _ t).trans (congrArg _ (funext fun v => (pad_left g g' P _ _).giveMap _ t)))
      (((d_value (givesR g g') y _).seq _ r).trans (congrArg _ (funext fun v => (pad_right g g' P _ _ _).giveMap _ r))) fun v => done ?_ _
    rw [← k.gate] at this ⊢; rw [k.pads, (k.good.chain.live e).1]; exact this
  case close j B n v' =>
    split; swap; · exact done k _
    rename_i y l' e e'
    by_cases c : m.Free j ∧ (m.tries j B n).told ∧ (m.tries j B n).closed = none
    swap; · rw [if_neg c, if_neg c]; exact done k _
    rw [if_pos c, if_pos c]
    have rel (f) (l : m.freed ⊆ f) := k.same (.close f e e' c.1 c.2.1 c.2.2 l) rfl
      (fun _ _ _ => at'_put (m := m) (y := { m.tries j B n with closed := some (v', l') }) rfl) rfl rfl rfl rfl a
    refine nest (draws (d_response (givesL g g') y _ _ _) (d_response (givesR g g') y _ _ _) fun z =>
      nest (move (at_ (pad_left g g' P _ _) t) (at_ (pad_right g g' P _ _ _) r) (nest (draws (d_lock (givesL g g') y _ _ _)
        (d_lock (givesR g g') y _ _ _) fun f => nest (move (at_ (pad_left g g' P _ _) t) (at_ (pad_right g g' P _ _ _) r) ?_)))))
    show J g g' P κ t r (pure (_, ite .., _)) (pure (_, ite .., _))
    dsimp only
    rw [k.pads, (k.good.chain.live e).1, ← note_same]
    split_ifs
    · obtain ⟨f, l, q⟩ := note_eq (sealing P κ) { m.put j B n { m.tries j B n with closed := some (v', l') } with
        book := (m.book.send (Input.name P) Input.set (y.onResponse P v') j).send (Input.name P) Input.set (y.onLock P v' l') j } B n _ y.W.μ l'
      rw [q]; exact done (k.gate ▸ rel f l) _
    · exact done (k.gate ▸ rel _ (List.Subset.refl _)) _
  case mark =>
    split_ifs with c; swap; · exact done k _
    have := k.same (.mark c.1 c.2) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl a
    rw [← k.gate, ← k.pads] at this; exact done (k.gate ▸ k.pads ▸ this) _
  case sync j B n u =>
    split; swap; · exact done k _
    rename_i i x e _
    split; swap; · exact done k _
    rename_i c
    have rel (f) (l : m.freed ⊆ f) : Rel g P κ { m with book := m.book.drop Input.set x i, freed := f } a t
        { b with pads := b.pads.drop Input.set x i } r := by
      have := k.same (.sync f e c.1 c.2.1 c.2.2.1 l) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl a
      rw [← k.gate] at this ⊢; rw [k.pads]; exact this
    cases x
    case lock =>
      show J g g' P κ t r (pure (_, ite .., _)) (pure (_, ite .., _))
      rw [← note_same]
      split_ifs
      · obtain ⟨f, l, q⟩ := note_eq (sealing P κ) { m with book := m.book.drop Input.set _ i } B n _ _ _
        rw [q]; exact done (rel f l) _
      · exact done (rel _ (List.Subset.refl _)) _
    all_goals exact done (rel _ (List.Subset.refl _)) _
  case finish =>
    split; swap; · exact done k _
    rename_i i e
    split_ifs with c; swap; · exact done k _
    have d {Q τ : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {r : (z : Table') → Prog Q R z.Ans} (h : ∀ z, Gives H (r z) (g z)) :=
      Draws.via h (each 128 fun j => (m.keys (min i j, max i j)).elim (sample (unif Key)) pure)
    have dl := d (givesL g g'); have dr := d (givesR g g')
    simp only [via_each, via_elim, via_sample, Common.via_pure] at dl dr
    unfold J
    erw [dl.seqMap, dr.seqMap]
    refine .draw _ fun K l => done (g' := g') (calm (.finish K e c.1 c.2 ?_) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl) _
    refine fixed_leaves g (leaves_each (q := fun j v => ∀ k ∈ m.keys (min i j, max i j), v = k) fun j => ?_) K l
    cases m.keys (min i j, max i j)
    · exact fun _ _ h => nomatch h
    · rintro _ ⟨⟩; rfl
end Graupel.Falls.Wide.Wait
