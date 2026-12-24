import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeRoundToss
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersStep
/-! # A message to a running helper -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω ω₁ : Table c.p lock} {k k' : Notes c} {T : Tab c} {C : Cells c} {t t' : Trace c} {e : Entry c} {n : ℕ}
  {B B' : Back c} {τ : Bool} {b : Bytes}

theorem Joined.same (J : Joined D k T C e) {y' own} (r : y'.rid = e.y.rid) (v : y'.view = e.y.view) (d : y'.dg = e.y.dg) :
    Joined D k T C { e with y := y', own := own } :=
  ⟨r ▸ J.rid, by simpa only [r, v, d] using J.dg, by simpa only [r, v] using J.links, fun U x h => J.coins U x (v ▸ h), J.cells⟩
theorem Joined.snoc (J : Joined D k T C e) {y' own i} (r : y'.rid = e.y.rid) (v : y'.view = e.y.view ++ [i])
    (d : y'.dg = (broadcast i).elim e.y.dg fun b => ofFn (D.O.digest (label "common") [e.y.dg, b]))
    (l : ∀ b ∈ broadcast i, (label "common", [e.y.dg, b]) ∈ k.seen.map (·.1))
    (co : ∀ r, i = .coin r → ∃ tag f, (skel c e.t).run e.y.view = .coin tag f ∧ T (.coin (.inl (e.rid, Input.hashed e.y.view), tag)) = some r) :
    Joined D k T C { e with y := y', own := own } := by
  have cut {U j} (h : U ++ [j] <+: e.y.view ++ [i]) : U ++ [j] <+: e.y.view ∨ (U = e.y.view ∧ j = i) :=
    (List.prefix_concat_iff.1 h).symm.imp_right fun q => by simpa using List.append_inj' q rfl
  refine ⟨r ▸ J.rid, ?_, fun U j h x hx => ?_, fun U x h => ?_, J.cells⟩
  · show y'.dg = dgOf D y'.rid y'.view
    rw [d, r, v, J.dg, dgOf, dgOf, List.filterMap_append, List.foldl_append]
    cases hb : broadcast i <;> simp [hb]
  · change U ++ [j] <+: y'.view at h
    show (label "common", [dgOf D y'.rid U, x]) ∈ _
    rw [r]
    rcases cut (v ▸ h) with h | ⟨rfl, rfl⟩
    exacts [J.links U j h x hx, J.dg ▸ l x hx]
  · change U ++ [.coin x] <+: y'.view at h
    rcases cut (v ▸ h) with h | ⟨rfl, q⟩
    exacts [J.coins U x h, co x q.symm]
theorem Joined.grew (J : Joined D k T C e) {y' wide} (r : y'.rid = e.y.rid) (h : Grew e.y y' wide (ofFn (D.O.digest (label "common") [e.y.dg, b])) b)
    (l : wide = true → (label "common", [e.y.dg, b]) ∈ k.seen.map (·.1)) : Joined D k T C { e with y := y' } := by
  rcases h with ⟨-, d, _, v, rfl | rfl | rfl⟩ | ⟨w, d, i, v, hb⟩
  · exact J.snoc r v d nofun nofun
  · exact (J.snoc (y' := e.y.after [.echoed]) (own := e.own) rfl rfl rfl nofun nofun).snoc (i := .taken) (own := e.own) r
      (v.trans (by simp [Helper.after])) d nofun nofun
  · exact J.snoc r v d nofun nofun
  · exact J.snoc r v (by rw [hb]; exact d) (fun x hx => by rw [hb] at hx; cases hx; exact l w) fun x q => by rw [q] at hb; cases hb
theorem round_probe {hq} (hk : k.procs n = some e) (run : e.y.stage = .running) (hb : GyreHelped.Small b) {t₁}
    (g : Go D.u τ (probes D.zero k (.inl ⟨.round n b, hq⟩)) t () t₁) (nb : ¬ t₁.bad) (nt : ¬ t₁.twice) : Unforged D k e b := by
  intro f v tg a h1 h2 h3 q
  simp only [probes, hk, run, hb, and_self, if_true, h1] at g
  generalize hx : readDelivery _ b = R at g
  obtain rfl : R = some (v, tg) := by rw [← hx, ← h2]; cases f <;> rfl
  generalize hy : List.find? _ (List.finRange c.M) = R at g
  obtain rfl : R = some a := by rw [← hy, ← h3, round_lack]
  dsimp only at g
  unfold Go probe at g
  split_ifs at g
  · cases g; exact nt trivial
  · obtain ⟨u, _, g1, g2⟩ := go_bind.1 g
    obtain ⟨rfl, -⟩ := go_use.1 g1
    obtain rfl := go_flag.1 g2
    exact nb (.inr q)
/-- The input of the coin that the request names. -/
theorem round_where {hq} (hk : k.procs n = some e) {y₁ : Helper c.g} {tag f}
    (h : Grew e.y y₁ (round_wide (e.blank blank D.zero)) (ofFn (D.O.digest (label "common") [e.y.dg, b])) b)
    (hs : (skel c e.t).run y₁.view = .coin tag f) {z a a'}
    (g : Go D.u τ ((whereOf D.zero k (.inl ⟨.round n b, hq⟩)).coinIn (Input.hashed y₁.view) tag) a z a') : z = coinInput y₁ tag := by
  have e1 : (whereOf D.zero k (.inl ⟨.round n b, hq⟩)).coinIn (Input.hashed y₁.view) tag =
      (if round_wide (e.blank blank D.zero) then digAt (label "common", [e.y.dg, b]) else pure e.y.dg) >>= fun d =>
        pure (coinInput { e.y with dg := d, view := e.y.view ++ (Input.hashed y₁.view).getLast?.toList } tag) := by
    simp only [whereOf, hk]
    generalize e.blank blank D.zero = K
    cases K <;> rfl
  rw [e1] at g
  obtain ⟨d, _, g1, g2⟩ := go_bind.1 g
  obtain ⟨rfl, -⟩ := go_pure.1 g2
  have last {i} (v : y₁.view = e.y.view ++ [i]) (hi : ∀ r, i ≠ .coin r) : e.y.view ++ (Input.hashed y₁.view).getLast?.toList = y₁.view := by
    rw [v, hashed_append, show Input.hashed [i] = [i] by cases i <;> first | rfl | exact absurd rfl (hi _)]; simp
  have same (hd : d = y₁.dg) (hv : e.y.view ++ (Input.hashed y₁.view).getLast?.toList = y₁.view) :
      coinInput { e.y with dg := d, view := e.y.view ++ (Input.hashed y₁.view).getLast?.toList } tag = coinInput y₁ tag := by
    rw [hd, hv]; cases tag <;> rfl
  rcases h with ⟨w, hd, l, v, hl⟩ | ⟨w, hd, i, v, hb⟩ <;> rw [w] at g1
  · obtain ⟨rfl, -⟩ := go_pure.1 g1
    have ends : y₁.view.getLast? ≠ some .taken := by
      rcases query_shape (query_skel c e.t) hs with ⟨-, _, _, q⟩ | ⟨-, _, _, _, _, q, -⟩ <;> rw [q] <;> simp
    rcases hl with rfl | rfl | rfl
    · exact absurd (by rw [v]; simp) ends
    · exact absurd (by rw [v]; simp) ends
    · exact same hd.symm (last v fun _ => nofun)
  · obtain ⟨_, g3, rfl⟩ := go_map.1 g1
    obtain ⟨rfl, -⟩ := go_use.1 g3
    exact same hd.symm (last v fun x q => by rw [q] at hb; cases hb)
attribute [local irreducible] Helper.node Proc.signAt in
theorem round_tossed {pk s} (u : Up (D.cor e) D.zero ω₁ n pk s e) (F : Feeds D ω₁ e) {y'}
    (h : (y' = e.y ∧ ∀ tag f, (skel c e.t).run e.y.view ≠ .coin tag f) ∨
      ∃ tag f, (skel c e.t).run e.y.view = .coin tag f ∧ y' = e.y.after [.coin (e.y.coin D.O tag)]) : e.y.toss D.O (partOf D.key pk e) = y' := by
  have sk := node_skel D.O e (key := D.key) (GyreHelped.expand pk.1) e.y
  unfold Helper.toss
  rcases h with ⟨rfl, no⟩ | ⟨tag, f, hs, rfl⟩
  · split
    · rename_i tag f hn
      exact absurd (sk.symm.trans (by rw [hn]; rfl)) (no _ _)
    · rfl
  · obtain ⟨_, hn, -⟩ := Plan.map_eq_coin (sk.trans hs)
    rw [hn]
theorem round_stop {g : Geometry} {α : Type} {O} {w : Part g α} {y : Helper g} {a} (run : y.stage = .running)
    (h : ((y.hear O w b).bind fun y' => (y'.toss O w).speak O w) = .error a) : y.round O w b = (.error a, { y with stage := .failed }) := by
  unfold Helper.round; rw [run]; dsimp only; rw [h]
theorem round_go {g : Geometry} {α : Type} {O} {w : Part g α} {y y' : Helper g} {v} (run : y.stage = .running)
    (h : ((y.hear O w b).bind fun y' => (y'.toss O w).speak O w) = .ok (v, y')) : y.round O w b = (.ok v, y') := by
  unfold Helper.round; rw [run]; dsimp only; rw [h]
attribute [local irreducible] Helper.node Proc.signAt Helper.hear Helper.toss Helper.speak Helper.round in
/-- **A message to a running helper.** -/
theorem round_running [Wide] {hq v} (M : Mirror D ω k t B) (hk : k.procs n = some e) (run : e.y.stage = .running) (hb : GyreHelped.Small b)
    (g : Go D.u τ (step ω D.zero (.inl ⟨.round n b, hq⟩) (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) : Mirror D ω k' t' B' ∧
    (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B → host D.key D.g ω (.inl ⟨.round n b, hq⟩) st = pure y →
      y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
  have N := num_step M g nb
  have gr : Grows t t' := steady_grows.step _ _ _ _ _ _ _ g
  obtain ⟨t₁, t₂, gp, gs, g2, -⟩ := go_step g
  set w := whereOf D.zero k (.inl ⟨.round n b, hq⟩)
  have W : Steady.Places D.u τ Grows w := steady_grows.whereOf _ _ _
  have g1 : Grows t₁ t' := (steady_grows.served _ _ _ _ _ _ _ _ gs).trans g2
  have un (nt : ¬ t'.twice) : Unforged D k e b := round_probe hk run hb gp (fun q => nb (g1.bad q)) fun q => nt (g1.twice q)
  change Go D.u τ (serveT (serve ω w) (shim D.zero (.inl ⟨.round n b, hq⟩) k) B) t₁ ((v, k'), B') t₂ at gs
  simp only [shim, toParty, hk, hb, not_true, if_false, if_true, round, run] at gs
  obtain ⟨⟨r₁, k₁⟩, B₁, t₃, h1, gs⟩ := serves_bind.1 gs
  obtain ⟨T1, C1, -, S1, hk₁, heard⟩ := round_hear M.solid h1
  -- the entry under each later table
  have now (C') (le : B.C.Le C') : ∃ o, helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o ∧
      Up (D.cor e) D.zero (tableOf ω C') n (o.rho, o.t) B.s e ∧ Joined D k B.T B.C e ∧
      Listened D (tableOf ω C') n (o.rho, o.t) B.s B₁.s k e b r₁ := by
    have G := M.good C' le
    obtain ⟨m, o, p1, p2, p3, -, -, p5, p6, -⟩ := G.procs.ok n e hk
    obtain ⟨lv, J⟩ := p5 (.inl run)
    obtain rfl := lv.eq p3
    have u : Up (D.cor e) D.zero (tableOf ω C') n (o.rho, o.t) B.s e := ⟨G.reach, p1, lv.deals⟩
    exact ⟨o, p2, u, J, heard C' _ le u G.procs.echoes lv.own (p6.2 run)⟩
  have one {C' o o'} (h : helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o)
      (h' : helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o') : o = o' := Option.some.inj (h.symm.trans h')
  obtain ⟨o₀, ho₀, u₀, J, L₀⟩ := now _ (.refl _)
  have hj := (counted_of u₀.reach u₀.proc).1
  have same : k₁.toBook = k.toBook ∧ k₁.taken = k.taken ∧ k₁.helpers = k.helpers ∧ k₁.nonces = k.nonces := by
    rw [hk₁]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have finish {ns y' own L} (hC : B'.C = B.C) (no : ∀ x, (∀ y tag, x ≠ .coin (.inl y, tag)) → B'.T x = B.T x)
      (bk : Rounded k k' n { e with ns := ns, y := y', own := own } L)
      (model : ∀ C' o, B.C.Le C' → helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o →
        Went D (tableOf ω C') k' B'.T B'.C n (o.rho, o.t) B.s B'.s e { e with ns := ns, y := y', own := own } L)
      (code : τ = true → D.Sound → ¬ t'.twice → Feeds D (tableOf ω B.C) e → CoinsOk D k B.T →
        e.y.round D.O (partOf D.key (o₀.rho, o₀.t) e) b = (v, y') ∧ CoinsOk D k B'.T) :
      Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B →
        host D.key D.g ω (.inl ⟨.round n b, hq⟩) st = pure y → y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    have := round_finish (hq := hq) (v := v) (P := τ = true ∧ D.Sound ∧ ¬ t'.twice) M hk hb ⟨N.numbered, N.solid, N.noted, N.counts, N.seen, N.stable⟩
      gr N.back.1 no N.back.2.1 (fun ρ tk u a b h => let ⟨r, q⟩ := M.cells ρ tk u a b (hC ▸ h); ⟨r, q.mono N.stable⟩) bk
      (fun C' o le => model C' o (hC ▸ le)) fun ⟨p1, p2, p3⟩ st X o ho => by
        rw [hC] at ho ⊢
        obtain rfl := one ho₀ ho
        obtain ⟨q1, q2⟩ := code p1 p2 p3 (round_feeds p2 M X.cells J (.refl _) hj) X.coins
        exact ⟨q1, q2.frame N.stable (.refl _) fun _ _ => rfl, X.cells.frame N.stable⟩
    exact ⟨this.1, fun p1 p2 p3 => this.2 ⟨p1, p2, p3⟩⟩
  have failed {a} (e1 : (Except.error a, { k₁ with procs := update k₁.procs n (some { e with y := { e.y with stage := .failed } }) }) = (v, k'))
      (hC : B'.C = B.C) (no : ∀ x, (∀ y tag, x ≠ .coin (.inl y, tag)) → B'.T x = B.T x) (mv : Moved n B.s B'.s [])
      (code : τ = true → D.Sound → ¬ t'.twice → Feeds D (tableOf ω B.C) e → CoinsOk D k B.T →
        ((e.y.hear D.O (partOf D.key (o₀.rho, o₀.t) e) b).bind fun y' => (y'.toss D.O (partOf D.key (o₀.rho, o₀.t) e)).speak D.O
          (partOf D.key (o₀.rho, o₀.t) e)) = .error a ∧ CoinsOk D k B'.T) :
      Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B →
        host D.key D.g ω (.inl ⟨.round n b, hq⟩) st = pure y → y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e1
    obtain ⟨s1, s2, s3, s4⟩ := same
    exact finish (ns := e.ns) (y' := { e.y with stage := .failed }) (own := e.own) (L := []) hC no
      (by rw [← e2]; exact ⟨by rw [← s1], by rw [← s1]; rfl, by rw [← s1, ← s2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, s3, s4⟩)
      (fun C' o le ho => ⟨N.back.2.2, mv, by simp [run], by simp, by simp⟩)
      fun p1 p2 p3 F X => ⟨round_stop run (code p1 p2 p3 F X).1, (code p1 p2 p3 F X).2⟩
  rcases r₁ with a | e₁
  · obtain ⟨e1, rfl, -⟩ := serves_pure.1 gs
    refine failed e1 C1 (fun _ _ => by rw [T1]) (by rw [L₀.1]; exact .refl u₀.proc) fun _ S nt F X => ⟨?_, T1 ▸ X⟩
    rw [L₀.2 S F (un nt)]; rfl
  obtain ⟨y₁, rfl, f1, f2, u₁, m₁, grew, spec₁⟩ := L₀
  obtain ⟨x, B₂, t₄, h2, gs⟩ := serves_bind.1 gs
  have c1 : D.cor { e with y := y₁ } = D.cor e := round_cor ⟨rfl, rfl, f1⟩
  obtain ⟨C2, -, S2, y₂, hx, tossed, up₂⟩ := round_toss W S1 (c1 ▸ C1 ▸ u₁) h2
  obtain ⟨r, B₃, t₅, h3, gs⟩ := serves_bind.1 gs
  obtain ⟨T3, C3, -, -, told⟩ := round_speak S2 h3
  rw [hx] at told up₂
  have hB : B₃ = B' ∧ k'.seen = k₁.seen := by
    rcases r with a | ⟨_, _, _⟩ <;> obtain ⟨q, rfl, -⟩ := serves_pure.1 gs <;> exact ⟨rfl, by rw [← (Prod.mk.inj q).2]⟩
  obtain ⟨rfl, sn⟩ := hB
  have hC : B₃.C = B.C := C3.trans (C2.trans C1)
  have f3 : y₂.rid = y₁.rid ∧ y₂.stage = y₁.stage := by rcases tossed with ⟨rfl, -⟩ | ⟨_, _, _, _, -, rfl, -⟩ <;> exact ⟨rfl, rfl⟩
  have c2 : D.cor { e with y := y₂ } = D.cor e := round_cor ⟨rfl, rfl, f3.1.trans f1⟩
  have no (z) (hz : ∀ y tag, z ≠ .coin (.inl y, tag)) : B₃.T z = B.T z := by
    rw [T3, ← T1]
    rcases tossed with ⟨-, q, -⟩ | ⟨_, _, _, _, -, -, q⟩
    · rw [q]
    · rcases go_cached.1 q with ⟨_, -, -, q, -⟩ | ⟨-, _, -, -, q⟩ <;> rw [q]
      exact update_of_ne (hz _ _) _ _
  have J₁ : Joined D k' B₃.T B₃.C { e with y := y₁ } := (J.frame N.stable N.back.1 N.back.2.1).grew f1 grew fun q => by
    rw [sn, hk₁, if_pos q]; exact List.mem_cons_self
  have J₂ : Joined D k' B₃.T B₃.C { e with y := y₂ } := by
    rcases tossed with ⟨rfl, -⟩ | ⟨tag, f, r, _, hs, rfl, q⟩
    · exact J₁
    · refine J₁.snoc (own := e.own) rfl rfl rfl nofun fun r' q' => ⟨tag, f, hs, ?_⟩
      cases q'
      obtain ⟨-, z, hz, rfl⟩ := cached_le q
      exact T3 ▸ hz
  have coin (p : τ = true) (F : Feeds D (tableOf ω B.C) e) (X : CoinsOk D k B.T) :
      y₁.toss D.O (partOf D.key (o₀.rho, o₀.t) e) = y₂ ∧ CoinsOk D k B₃.T := by
    have F₁ : Feeds D (tableOf ω B.C) { e with y := y₁ } := F.of ⟨rfl, rfl, rfl, rfl, f1⟩
    rcases tossed with ⟨rfl, q, none⟩ | ⟨tag, f, r, _, hs, rfl, q⟩
    · exact ⟨round_tossed (c1 ▸ u₁) F₁ (.inl ⟨rfl, none⟩), by rw [T3, q, T1]; exact X⟩
    · subst p
      have J' : Joined D { k with seen := k₁.seen } B.T B.C { e with y := y₁ } := by
        refine Joined.grew ⟨?_, J.dg, fun U i h z hz => ?_, J.coins, J.cells⟩ f1 grew fun q => by rw [hk₁, if_pos q]; exact List.mem_cons_self
        · obtain ⟨a, b, p1, p2, p3, p4, p5, p6⟩ := J.rid
          exact ⟨a, b, p1, p2, p3, p4, p5, by rw [hk₁]; split_ifs; exacts [List.mem_cons_of_mem _ p6, p6]⟩
        · have := J.links U i h z hz
          rw [hk₁]; split_ifs; exacts [List.mem_cons_of_mem _ this, this]
      obtain ⟨p1, p2⟩ := query_point (D := D) (T := B.T) (ρ := e.rid) (rid := e.y.rid) (query_skel c e.t) (y := y₁) hs (f1 ▸ J'.dg)
        fun U r tg f' hU hf => by
          obtain ⟨tg', _, hf', hT⟩ := J'.coins U r ⟨[.echoed], by rw [← hU]; simp⟩
          rwa [← (Plan.coin.inj (hf.symm.trans hf')).1] at hT
      rw [T1] at q
      obtain ⟨val, X'⟩ := round_coin q (fun z a a' h => (round_where hk grew hs h).trans p1) J.rid (fun _ h => h.unique M J.rid) p2 X
      refine ⟨round_tossed (c1 ▸ u₁) F₁ (.inr ⟨tag, f, hs, ?_⟩), T3 ▸ X'⟩
      rw [coin_eq, p1, val]; rfl
  have later (C') (le : B.C.Le C') (o) (ho : helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o) :
      Moved n B.s B₂.s [] ∧ Told D (tableOf ω C') n (o.rho, o.t) B₂.s B₃.s { e with y := y₂ } r := by
    obtain ⟨o', ho', -, -, y', q, -, -, u, m, -⟩ := now C' le
    obtain rfl := one ho ho'
    obtain rfl : y₁ = y' := congrArg Entry.y q
    obtain ⟨u', m'⟩ := up₂ C' _ (C1 ▸ le) (c1 ▸ u)
    exact ⟨m.trans m', told C' _ (C2 ▸ C1 ▸ le) (c2 ▸ c1 ▸ u')⟩
  obtain ⟨m₂, told₀⟩ := later _ (.refl _) o₀ ho₀
  have F₂ (F : Feeds D (tableOf ω B.C) e) : Feeds D (tableOf ω B.C) { e with y := y₂ } := F.of ⟨rfl, rfl, rfl, rfl, f3.1.trans f1⟩
  rcases r with a | ⟨out, e₃, made⟩
  · refine failed (serves_pure.1 gs).1 hC no (told₀.1 ▸ m₂) fun p S _ F X => ⟨?_, (coin p F X).2⟩
    rw [spec₁ S F]
    exact (congrArg (Helper.speak D.O _) (coin p F X).1).trans (told₀.2 S (F₂ F))
  obtain ⟨y₃, own, rfl, g3, g4, g5, -, -, -, -, -, spec₃⟩ := told₀
  obtain ⟨rfl, e2⟩ := Prod.mk.inj (serves_pure.1 gs).1
  obtain ⟨s1, s2, s3, s4⟩ := same
  have c3 : D.cor { e with y := y₃, own := own } = D.cor { e with y := y₂ } := round_cor ⟨rfl, rfl, g3⟩
  have J₃ : Joined D k' B₃.T B₃.C { e with y := y₃, own := own } :=
    g5.elim (fun q => J₂.same g3 q g4) fun q => J₂.snoc g3 q g4 nofun nofun
  refine finish (ns := e.ns) (y' := y₃) (own := own) (L := if made then [(e.j, e.rid, y₃.view)] else []) hC no
    (by rw [← e2]; exact ⟨by rw [← s1], by rw [← s1]; cases made <;> rfl, by rw [← s1, ← s2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, s3, s4⟩)
    (fun C' o le ho => ?_) fun p S _ F X => ⟨round_go run ?_, (coin p F X).2⟩
  · obtain ⟨m, y', own', q, -, -, -, k1, k2, k3, k4, k5, -⟩ := later C' le o ho
    obtain rfl : y₃ = y' := congrArg Entry.y q
    obtain rfl : own = own' := congrArg Entry.own q
    have st : y₃.stage = .running ∨ y₃.stage = .passed := k1.imp (·.trans (f3.2.trans (f2.trans run))) (·.1)
    refine ⟨N.back.2.2, by have := m.trans k3; cases made <;> exact this, by simp [run], fun q => by rcases st with st | st <;> simp [st] at q,
      fun _ _ => ⟨c3 ▸ k2, c3 ▸ k4, fun p => ?_, fun _ p => ?_, J₃⟩⟩
    · rcases k1 with k1 | k1
      · cases (f3.2.trans (f2.trans run)).symm.trans (k1.symm.trans p)
      · exact c3 ▸ k1.2
    · obtain rfl := k5 (c3 ▸ p)
      obtain ⟨_, q⟩ := k3
      rw [q]; exact List.mem_cons_self
  · rw [spec₁ S F]
    exact (congrArg (Helper.speak D.O _) (coin p F X).1).trans (spec₃ S (F₂ F))
end Refine.GyreHelpedBatch.Play.Hashed
