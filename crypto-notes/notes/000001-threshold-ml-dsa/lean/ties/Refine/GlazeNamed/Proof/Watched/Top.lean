import Refine.GlazeNamed.Proof.Watched.Steps
import Refine.GlazeNamed.Proof.Watched.Count
import Refine.GlazeNamed.Proof.Carried.StartLive
/-! # The notes follow the host -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {α : Type} {K : Calls Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {i : Party Y.ρ} {a : Seat Y} {s : Hosted Y} {w : Watch Y}

/-- A step that keeps the pool at a refusal. -/
theorem kept_step {σ σ' : Signer} {p y} (hp : p ∈ σ.pool) {x : Pool → Run (Bytes × Pool)} (e : (σ.onPool fun p => Run.keep p (x p)) = some (y, σ')) :
    (∃ e, y = .error e ∧ σ'.pool = some p) ∨ ∃ out p', y = .ok out ∧ (x p).run = some (.ok (out, p')) ∧ σ'.pool = some p' := by
  rw [Signer.onPool, hp] at e
  simp only [Run.keep] at e
  rcases hx : (x p).run with _ | e' | ⟨o, q⟩ <;> rw [hx] at e <;> cases e
  exacts [.inl ⟨_, rfl, rfl⟩, .inr ⟨_, _, rfl, rfl, rfl⟩]

/-- A request on a live pool: after a refusal the shadow stands, and after a reply watched gives the next one. -/
theorem seen {t c} (hg : Y.Drawn g) (sim : Sim K.toFuns g pub dealt s t c) (hi : HasSigner i a) {x : Request}
    (hx : ¬ (x matches .start _)) {p} (hp : p ∈ (s.signers i a).pool) {b} (sh : Shadows b p) {B} (eB : B = a.order 0 (s.file i a)) {seed f y σ'}
    (e : (s.signers i a).step (programsFor (K.X g B) (dealt i) i a.1 B f) (Y.numbers (K.X g B) (dealt i).1 B) (keyFor (K.X g B) (dealt i) i a.1 B)
      (x.call seed) = some (y, σ')) :
    ∃ b', Yields g (y.toOption.elim (pure b) fun _ => watched pub.1 a.1 B b x) b' ∧ ∀ p' ∈ σ'.pool, Shadows b' p' := by
  obtain ⟨id, B', hd, r, mm, L, -, -, -, big, eo⟩ := sim.living hi hp
  obtain rfl : B = unsized B' := eB.trans eo
  have R := K.reads g (unsized B') hg
  have card : a.1.card = (Y.Δ.row B'.row).T' := hi.card.trans (by rw [show a.row = B'.row from congrArg Order.row eo])
  rw [← (sim.keys i).1]
  have plain {u : Pool → Run (Bytes × Pool)} (e : ((s.signers i a).onPool fun p => Run.keep p (u p)) = some (y, σ')) {v : Above₅ Y Pool}
      (h : ∀ out p', (u p).run = some (.ok (out, p')) → ∃ b', Yields g v b' ∧ Shadows b' p') :
      ∃ b', Yields g (y.toOption.elim (pure b) fun _ => v) b' ∧ ∀ p' ∈ σ'.pool, Shadows b' p' := by
    rcases kept_step hp e with ⟨_, rfl, z⟩ | ⟨o, q, rfl, u, z⟩ <;> rw [z]
    · exact ⟨b, rfl, by rintro _ ⟨⟩; exact sh⟩
    · obtain ⟨b', y, z⟩ := h o q u
      exact ⟨b', y, by rintro _ ⟨⟩; exact z⟩
  have still {v : Above₅ Y Pool} (hv : v = pure b) (h : ∀ p' ∈ σ'.pool, Shadows b p') :
      ∃ b', Yields g (y.toOption.elim (pure b) fun _ => v) b' ∧ ∀ p' ∈ σ'.pool, Shadows b' p' := ⟨b, by rw [hv]; cases y <;> rfl, h⟩
  cases x
  case start => exact (hx rfl).elim
  case retire n =>
    refine plain e fun o q u => ⟨b, rfl, ?_⟩
    rw [run_lift, Pool.retire, need] at u
    split at u <;> cases u
    exact (sh.drop _ any_used).wipe ..
  case echo m => exact plain e fun o q u => seen_echo _ sh (Option.some.inj u)
  case toss m => exact plain e fun o q u => seen_toss R L sh u
  case link m =>
    refine plain e fun o q u => ⟨b, rfl, ?_⟩
    replace u := Option.some.inj u
    unfold Pool.openLinks at u
    split at u
    swap; · cases u
    rename_i tt l
    obtain ⟨_, -, u⟩ := ex_bind.1 u
    cases u
    exact { sh with lines := nofun, link := by rintro _ ⟨⟩; exact sh.link tt (by rw [l]; rfl) }
  case check m =>
    refine plain e fun o q u => ⟨b, rfl, ?_⟩
    obtain ⟨tt, _, _, _, hl, -, -, -, rfl⟩ := check_told u
    exact { sh with lines := nofun, link := by rintro _ ⟨⟩; exact sh.link _ (by rw [hl]; rfl) }
  case settle m =>
    refine plain e fun o q u => ⟨b, rfl, ?_⟩
    replace u := Option.some.inj u
    unfold Pool.settle at u
    split at u
    swap; · cases u
    rename_i l
    obtain ⟨_, -, u⟩ := ex_bind.1 u
    obtain ⟨_, -, u⟩ := ex_bind.1 u
    cases u
    exact { sh with lines := nofun, link := by rintro _ ⟨⟩; exact sh.link _ (by rw [l]; rfl) }
  case ready m =>
    refine still rfl fun p' hp' => ?_
    simp only [Request.call, Signer.step, Signer.ready, Option.mem_def.1 hp, Option.some.injEq] at e
    split at e
    · cases e; obtain rfl := Option.mem_unique hp hp'; exact sh
    rename_i tt sum eo
    split at e <;> cases e <;> cases hp'
    rename_i z
    obtain ⟨_, l, -⟩ := opened_told (z ▸ eo)
    exact { sh with lines := nofun, link := nofun, toss := by rintro _ ⟨⟩; exact sh.link _ (by rw [l]; rfl) }
  case commit m =>
    refine plain e fun o q u => ⟨b, rfl, ?_⟩
    obtain ⟨-, -, _, -, drawn, _, cm, -, -, -, rfl⟩ := History.commit_inv u
    exact sh.drop _ fun x => by cases x <;> trivial
  case reveal m M => exact plain e fun o q u => seen_reveal R L card sh (Option.some.inj u)
  case score m => exact plain e fun o q u => seen_score R L big sh u
  case prove m =>
    simp only [Request.call, Signer.step, Signer.onPool, Option.mem_def.1 hp, Pool.prove] at e
    rcases ec : p.called (Y.numbers (K.X g (unsized B')) (dealt i).1 (unsized B')) m with u | ⟨n, k, sent, drawn, bd⟩ <;> rw [ec] at e
    · cases e; exact ⟨b, rfl, by rintro _ ⟨⟩; exact sh⟩
    obtain ⟨d, bd', same, sb⟩ := called_same sh (Γ' := Y.sizes (unsized B')) rfl ec
    obtain ⟨⟨y', p'⟩, e2, u⟩ := Option.map_eq_some_iff.1 e
    cases u
    rcases History.keep_inv e2 with ⟨x, rfl, rfl⟩ | ⟨out, rfl, run⟩
    · exact ⟨b, rfl, by rintro _ ⟨⟩; exact (sh.drop _ any_used).wipe ..⟩
    · obtain ⟨⟨o, l⟩, -, u⟩ := History.run_bind.1 run
      cases History.run_pure.1 u
      exact ⟨_, .of_eq (by rw [same]), by rintro _ ⟨⟩; exact (sh.wipe _ n).put n (x := .proved [] 0 bd' k sent) ⟨sb, rfl, rfl⟩⟩
  case answer m =>
    refine still rfl fun p' hp' => ?_
    simp only [Request.call, Signer.step, Signer.onPool, Option.mem_def.1 hp, Pool.answer] at e
    obtain ⟨⟨y', q⟩, e2, u⟩ := Option.map_eq_some_iff.1 e
    cases u
    cases hp'
    (repeat' split at e2) <;> first | (cases e2; exact sh) | skip
    obtain ⟨_, -, u⟩ := Option.map_eq_some_iff.1 e2
    cases u
    exact sh.drop _ any_used

theorem tail_support {S : Flow → Option α} {v} (h : v ∈ (overTail S).support) : v = none ∨ ∃ f, S f = v := by
  by_cases c : HasSum (fun v => flows {f | S f = v}) 1
  · rw [show overTail S = (⟨_, c⟩ : PMF _) from dif_pos c] at h
    refine .inr (by_contra fun n => h ?_)
    show flows _ = 0
    rw [show {f | S f = v} = ∅ from Set.eq_empty_of_forall_notMem fun f e => n ⟨f, e⟩, measure_empty]
  · rw [show overTail S = .pure none from dif_neg c] at h
    exact .inl ((PMF.mem_support_pure_iff _ _).1 h)
/-- The host after a call: nothing that the notes follow has changed, or the signer took a step. -/
theorem runs_support {x seed B σ s r} (h : r ∈ (runs K.toFuns g dealt i a x seed B σ s).support) :
    (r.1 = none ∧ r.2.signers = s.signers ∧ r.2.file = s.file ∧ r.2.files = s.files) ∨
    ∃ f y σ', σ.step (programsFor (K.X g B) (dealt i) i a.1 B f) (Y.numbers (K.X g B) (dealt i).1 B) (keyFor (K.X g B) (dealt i) i a.1 B)
      (x.call (str seed)) = some (y, σ') ∧ r.1 = y.toOption ∧ r.2.signers = update s.signers i (update (s.signers i) a σ') ∧ r.2.files = s.files ∧
      r.2.file = if (∃ m, x = .start m) ∧ y.toOption.isSome then update s.file i (update (s.file i) a B.file) else s.file := by
  unfold runs at h
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rcases v with _ | ⟨y, σ'⟩
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  refine .inr ((?_ : ∃ f, _).imp fun f e => ⟨y, σ', e, rfl, rfl, rfl, by cases x <;> cases y <;> simp [Except.toOption]⟩)
  split_ifs at hv
  · exact (tail_support hv).resolve_left nofun
  · exact ⟨_, ((PMF.mem_support_pure_iff _ _).1 hv).symm⟩
theorem Watches.same {s' : Hosted Y} (h : Watches w s) (e1 : s'.signers = s.signers) (e2 : s'.file = s.file) (e3 : s'.files = s.files) : Watches w s' :=
  ⟨e1 ▸ h.pools, e2 ▸ h.file, e3 ▸ h.files⟩
theorem pools_put {s' : Hosted Y} {w' : Watch Y} (h : Watches w s) {σ} (e : s'.signers = update s.signers i (update (s.signers i) a σ)) {o}
    (e' : w'.pool = update w.pool i (update (w.pool i) a o)) (r : ∀ p ∈ σ.pool, ∃ x ∈ o, Shadows x p) :
    ∀ j a', HasSigner j a' → ∀ p ∈ (s'.signers j a').pool, ∃ x ∈ w'.pool j a', Shadows x p := fun j a' hj => by
  rw [e, e']
  by_cases c : j = i
  · subst c
    by_cases d : a' = a
    · subst d; simpa using r
    · simpa [d] using h.pools j a' hj
  · simpa [c] using h.pools j a' hj
theorem noting_none (k x) : noting k (.inr (.send i a x)) none w = pure w := by cases x <;> rfl

theorem watch_later {t c} (hg : Y.Drawn g) (sim : Sim K.toFuns g pub dealt s t c) (ws : Watches w s) (hi : HasSigner i a) {x : Request}
    (hx : ¬ (x matches .start _)) {seed l r}
    (h : r ∈ (runs K.toFuns g dealt i a x seed (a.order 0 (s.file i a)) (s.signers i a) { s with approved := l }).support) :
    ∃ w', Yields g (noting pub.1 (.inr (.send i a x)) r.1 w) w' ∧ Watches w' r.2 := by
  rcases runs_support h with ⟨e, e1, e2, e3⟩ | ⟨f, y, σ', e, e0, e1, e3, e2⟩
  · exact ⟨w, by rw [e, noting_none]; rfl, ws.same e1 e2 e3⟩
  rw [if_neg fun ⟨⟨_, n⟩, _⟩ => hx (by rw [n])] at e2
  rw [e0]
  rcases ep : (s.signers i a).pool with _ | p
  · obtain ⟨rfl, rfl⟩ : y = .error .coordinator ∧ σ' = s.signers i a := by
      cases x <;> first | exact (hx rfl).elim | skip
      all_goals
        simp only [Request.call, Signer.step, Signer.onPool, Signer.ready, ep, Option.some.injEq, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.symm⟩
    exact ⟨w, (noting_none pub.1 x).symm ▸ Yields.pure w, ws.same (by rw [e1]; simp) e2 e3⟩
  obtain ⟨b, eb, sh⟩ := ws.pools i a hi p ep
  obtain ⟨b', y1, y2⟩ := seen hg sim hi hx ep sh rfl e
  refine ⟨w.put i a b', ?_, pools_put ws e1 rfl fun q hq => ⟨b', rfl, y2 q hq⟩, e2 ▸ ws.file, e3 ▸ ws.files⟩
  cases y with
  | error _ =>
    obtain rfl : b = b' := y1
    rw [show w.put i a b = w by rw [Watch.put, ← Option.mem_def.1 eb, update_eq_self, update_eq_self]]
    exact (noting_none pub.1 x).symm ▸ Yields.pure w
  | ok out =>
    have : noting pub.1 (.inr (.send i a x)) (some out) w = (w.pool i a).elim (pure w) fun p => w.put i a <$> watched pub.1 a.1 (w.order i a) p x := by
      cases x <;> first | exact (hx rfl).elim | rfl
    rw [show (Except.ok out : Except Abort Bytes).toOption = some out from rfl, this, Option.mem_def.1 eb, Option.elim_some, ws.order hi]
    exact y1.map rfl

theorem watch_start {t c} (hk : Keys dealt) (sim : Sim K.toFuns g pub dealt s t c) (ws : Watches w s) (hi : HasSigner i a) {m r}
    (h : r ∈ (host K.toFuns g dealt (.inr (.send i a (.start m))) s).support) :
    ∃ w', Yields g (noting pub.1 (.inr (.send i a (.start m))) r.1 w) w' ∧ Watches w' r.2 := by
  have idle {r : Option Bytes × Hosted Y} (e : r.1 = none) (e1 : r.2.signers = s.signers) (e2 : r.2.file = s.file) (e3 : r.2.files = s.files) :
      ∃ w', Yields g (noting pub.1 (.inr (.send i a (.start m))) r.1 w) w' ∧ Watches w' r.2 := ⟨w, by rw [e]; rfl, ws.same e1 e2 e3⟩
  have kept {r : Option Bytes × Hosted Y} {σ} (e : r.1 = none) (e1 : r.2.signers = update s.signers i (update (s.signers i) a σ))
      (e2 : r.2.file = s.file) (e3 : r.2.files = s.files) (e4 : σ.pool = (s.signers i a).pool) :
      ∃ w', Yields g (noting pub.1 (.inr (.send i a (.start m))) r.1 w) w' ∧ Watches w' r.2 :=
    ⟨w, by rw [e]; rfl, pools_put ws e1 (o := w.pool i a) (by simp) (e4 ▸ ws.pools i a hi), e2 ▸ ws.file, e3 ▸ ws.files⟩
  rw [host, if_neg (not_not.2 hi)] at h
  obtain ⟨seed, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  dsimp only at h
  rcases eo : opening₁ a.1 m with _ | ⟨id, n⟩ <;> rw [eo] at h <;> dsimp only at h
  · rcases runs_support h with ⟨e, e1, e2, e3⟩ | ⟨f, y, σ', e, e0, e1, e3, e2⟩
    · exact idle e e1 e2 e3
    obtain ⟨_, u⟩ := admit_none (sim.signers i a hi).1 m (str seed)
    cases e.symm.trans u
    exact kept e0 e1 (e2.trans (if_neg fun n => by cases n.2)) e3 rfl
  split at h
  swap; · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact idle rfl rfl rfl rfl
  split at h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact idle rfl rfl rfl rfl
  rename_i file ef
  obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  rcases runs_support h with ⟨e, e1, e2, e3⟩ | ⟨f, y, σ', e, e0, e1, e3, e2⟩
  · exact idle e e1 e2 e3
  rw [Request.call, Signer.step, Signer.start] at e
  split at e
  · cases e; exact kept e0 e1 (e2.trans (if_neg fun n => by cases n.2)) e3 rfl
  rename_i id' set blocks coins ad
  rcases History.keep_inv e with ⟨_, rfl, rfl⟩ | ⟨out, rfl, run⟩
  · exact kept e0 e1 (e2.trans (if_neg fun n => by cases n.2)) e3 rfl
  obtain ⟨p, mk, u⟩ := History.run_bind.1 run
  cases History.run_pure.1 u
  obtain ⟨p1, p2, p3, -, p5, p6, p7, p8⟩ := History.make_inv mk
  obtain ⟨-, -, -, -, -, -, es, -, -, held, eh, h1, -, h3, h4, -⟩ := admit_ok ad
  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 eh
  have K0 : 0 < (a.order n file).K := (rows_K (hk.rows _)).1
  obtain rfl : n = blocks := by
    rw [← h3] at h4
    exact Nat.eq_of_mul_eq_mul_right K0 (((List.length_map _).trans List.length_range).symm.trans h4)
  rw [if_pos ⟨⟨_, rfl⟩, rfl⟩] at e2
  rw [e0]
  refine ⟨_, Yields.of_eq (congrArg (Option.elim · w _) eo), pools_put ws e1 rfl ?_, fun j a' hj => ?_, e3 ▸ ws.files⟩
  · rintro _ ⟨⟩
    refine ⟨_, rfl, ⟨h1.trans p1.symm, es.symm.trans p2.symm, ?_, p3.symm⟩, by rw [p5]; nofun, by rw [p5]; nofun, by rw [p8]; nofun, by rw [p6], fun k => ?_⟩
    · rw [p7, es]; rfl
    · rw [p6]
      show SameBlock (List.replicate n Block.fresh)[k]! _
      by_cases l : k < n
      · rw [getElem!_pos _ _ (by simpa)]; simp [SameBlock]
      · rw [getElem!_neg _ _ (by simpa using l)]; trivial
  · have : (a.2.bind (w.files i)).getD [] = file := by
      rw [ws.files i hi.1]
      revert ef
      cases a.2 <;> intro ef
      · exact Option.some.inj ef
      · exact congrArg (·.getD []) ef
    rw [e2]
    dsimp only [Option.elim_some]
    rw [this]
    by_cases c : j = i
    · subst c
      by_cases d : a' = a
      · subst d; simp [Seat.order]
      · simpa [d] using ws.file j a' hj
    · simpa [c] using ws.file j a' hj

theorem not_start {x : Request} : (¬ ∃ m, x = .start m) → ¬ (x matches .start _) := fun h => by
  cases x <;> first | exact (h ⟨_, rfl⟩).elim | exact Bool.false_ne_true
/-- After each move the notes follow the host. -/
theorem watch_move (h : Handles fun _ => True) (hg : Y.Drawn g) (hk : Keys dealt) (y : Y.Point ⊕ Move Y) (s : Hosted Y) (w : Watch Y)
    (m : Mirrored K.toFuns g pub dealt s) (ws : Watches w s) : ∀ r ∈ (host K g dealt y s).support,
    ∃ w', Yields g (noting pub.1 y r.1 w) w' ∧ Mirrored K.toFuns g pub dealt r.2 ∧ Watches w' r.2 := by
  intro r hr
  suffices ∃ w', Yields g (noting pub.1 y r.1 w) w' ∧ Watches w' r.2 from
    this.imp fun w' u => ⟨u.1, (coupled_all K g pub dealt h hg hk y).keeps m hr, u.2⟩
  obtain ⟨t, c, sim⟩ := m
  rcases y with z | ⟨i, a, x⟩ | ⟨i, n, file, kept⟩ | ⟨c, x⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨w, rfl, ws⟩
  · by_cases hi : HasSigner i a
    swap
    · rw [host, if_pos hi] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨w, (noting_none pub.1 x).symm ▸ Yields.pure w, ws⟩
    by_cases hs : ∃ m, x = .start m
    · obtain ⟨m, rfl⟩ := hs
      exact watch_start hk sim ws hi hr
    have hx := not_start hs
    rw [host, if_neg (not_not.2 hi)] at hr
    obtain ⟨seed, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have go {l} := watch_later (seed := seed) (l := l) (r := r) hg sim ws hi hx
    cases x <;> first | exact (hx rfl).elim | exact go hr | skip
    dsimp only at hr
    split at hr
    · exact go hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨w, rfl, ws⟩
  · rw [host] at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨w, rfl, ws⟩
    obtain ⟨sn, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    cases sn
    · exact ⟨w, rfl, ws⟩
    refine ⟨_, rfl, ws.pools, ws.file, fun j hj => ?_⟩
    by_cases e : j = i
    · subst e; simp [ws.files j hj]
    · simpa [e] using ws.files j hj
  · rw [host] at hr
    split at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨w, rfl, ws.same rfl rfl rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨w, rfl, ws⟩

end Refine.Glaze.Play
