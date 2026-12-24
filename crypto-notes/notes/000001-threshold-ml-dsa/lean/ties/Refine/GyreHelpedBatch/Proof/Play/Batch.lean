import Refine.GyreHelpedBatch.Proof.Play.BatchRound
import Refine.GyreHelpedBatch.Main.Engine
import Refine.GyreHelpedBatch.Main.Circuit
import Refine.GyreHelped.Proof.Exists
/-! # The steps of a batch: a message to a helper, and its start -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {ω : Table c.p lock} {n : ℕ} {g : F11} {T : Tab c} {s s' : Rec c} {e : Entry c} {k : Book c} {x : Code c} {b : Bytes}
theorem callO_nonce (e' : Entry c) (f : e'.j = e.j ∧ e'.r = e.r ∧ e'.t = e.t ∧ e'.given = e.given) (coin spoil A) :
    (e.part key A).nonce (callO O key ω n e' coin spoil) = ofFn (nonceAt n e.given.2) := by
  obtain ⟨j, r, t, ns, y, ow, sp, sd⟩ := e'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := f
  refine congrArg ofFn (?_ : Oracles.digest _ _ _ = _)
  rw [callO, (batch_macs _ _).1, withCoin, foldl_digest]
  exact if_pos rfl
theorem callO_batch (e' : Entry c) (coin spoil) : (callO O key ω n e' coin spoil).digest (label "batch") = O.digest (label "batch") := by
  rw [callO, (batch_macs _ _).1, withCoin, foldl_digest]; exact setDigest_ne _ _ _ (by dsimp only; decide)
/-- The two cases of a result. -/
def cased {ε α β : Type} (z : Except ε α) (f : ε → β) (g : α → β) : β := match z with | .error a => f a | .ok p => g p

theorem speak_nil {g : Geometry} {α : Type} {O₁ O₂ : Oracles} {w : Part g α} {y : Helper g} {a} (hv : y.view = [])
    (h : y.speak O₁ w = .error a) : y.speak O₂ w = .error a := by
  have e : y.node O₂ w = y.node O₁ w := by simp only [node_eq, Helper.held, hv, takesIn, List.filter_nil, List.length_nil, Nat.not_lt_zero, if_false]
  unfold Helper.speak at h ⊢
  rw [e]
  generalize y.node O₁ w = K at h ⊢
  cases K with
  | deal _ _ _ =>
    by_cases big : 2 ^ 28 < y.pairs
    · exact (if_pos big).trans ((if_pos big).symm.trans h)
    · cases (if_neg big).symm.trans h
  | «show» _ _ => cases h
  | echo _ => cases h
  | list _ _ => cases h
  | pass _ => cases h
  | _ => exact h

theorem step_round [Wide] (O : Oracles) (key : Keys c) (n : ℕ) (b : Bytes) : Step O key (.round n b) := by
  intro ω T k s x g v h k' s' G d
  have rc := d.reach G.reach
  simp only [shim, toParty] at d
  rcases hk : k.procs n with _ | e <;> rw [hk] at d
  · obtain ⟨e1, rfl⟩ := did_pure.1 d
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using e1
    exact .inl ⟨rfl, G⟩
  dsimp only at d
  split_ifs at d with hb
  swap
  · obtain ⟨e1, rfl⟩ := did_pure.1 d
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using e1
    exact .inl ⟨rfl, G⟩
  obtain ⟨m, o, h1, h2, h3, h4, h5, h6, -⟩ := G.procs.ok n e hk
  have hj : e.j ∉ c.Ch := by
    obtain ⟨j, e1, e2, -⟩ := G.reach.basic.batches n _ h1
    exact Sum.inl.inj (h3.1.symm.trans e1) ▸ e2
  -- a refusal
  have stop {a coin spoil} (hc : ∀ z ∈ coin, z.1.1 ≠ label "deal") (np : e.y.stage ≠ .passed) (mv : Moved n s s' [])
      (spec : (e.y.round (callO O key ω n e coin spoil) (partOf key (o.rho, o.t) e) b).1 = .error a)
      (e1 : ((.error a, .helper n e coin spoil, { k with procs := update k.procs n (some { e with y := { e.y with stage := .failed } }) }) :
        Except Abort Bytes × Hint c × Book c) = (v, h, k')) : Follows' O key ω T x g (.round n b) v h k' s' := by
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using e1
    refine round_close (L := []) (ns := e.ns) (own := e.own) G hk hb h2 rc mv (has_callO _ _ _) nofun (callO_nonce _ ⟨rfl, rfl, rfl, rfl⟩ ..)
      (fun _ => callO_serves hj hc _) (by simp) ?_ (fun p => absurd p np) (by simp) (by simp)
    rcases round_cases (callO O key ω n e coin spoil) (partOf key (o.rho, o.t) e) e.y b with ⟨a', e2⟩ | ⟨p, -⟩ | ⟨-, e2⟩ | ⟨-, _, _, -, e2⟩ |
      ⟨-, _, _, _, -, -, e2⟩
    · rw [e2] at spec ⊢; exact Prod.ext spec rfl
    · exact absurd p np
    all_goals rw [e2] at spec; cases spec
  -- a reply
  have send {s₁ ns y₁ coin r} (hc : ∀ z ∈ coin, z.1.1 ≠ label "deal") (run : y₁.stage = .running) (np : e.y.stage ≠ .passed)
      (same : e.y.stage = .running → ns = e.ns ∧ y₁.rid = e.y.rid) (u : Up O key ω n (o.rho, o.t) s₁ { e with ns := ns, y := y₁ })
      (mv : Moved n s s₁ []) (d1 : Did g ω T (speak O key n { e with ns := ns, y := y₁ }) s₁ r s')
      (spec : ∀ e', e'.j = e.j ∧ e'.r = e.r ∧ e'.t = e.t ∧ e'.given = e.given → (e.y.stage = .running → e'.ns = e.ns ∧ e'.y.rid = e.y.rid) → ∀ z,
        y₁.speak (callO O key ω n e' coin []) (partOf key (o.rho, o.t) e) = z → e.y.round (callO O key ω n e' coin [])
          (partOf key (o.rho, o.t) e) b = cased z (fun a => (.error a, { e.y with stage := .failed })) fun p => (.ok p.1, p.2))
      (cap : e.y.stage ≠ .running → y₁.view = [])
      (e1 : cased r (fun a => ((.error a, .helper n e coin [], { k with procs := update k.procs n (some { e with y := { e.y with stage := .failed } }) }) :
          Except Abort Bytes × Hint c × Book c)) (fun p => (.ok p.1, .helper n p.2.1 coin [], { k with
            procs := update k.procs n (some p.2.1), echoes := if p.2.2 then (e.j, p.2.1.rid, p.2.1.y.view) :: k.echoes else k.echoes })) =
        (v, h, k')) : Follows' O key ω T x g (.round n b) v h k' s' := by
    have sp := speak_spec u d1
    rcases r with a | ⟨w, e'', made⟩
    · obtain ⟨rfl, sp⟩ := sp
      refine stop hc np mv ?_ e1
      by_cases st : e.y.stage = .running
      · obtain ⟨rfl, f⟩ := same st
        rw [spec e ⟨rfl, rfl, rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) _ (sp _ ((callO_serves hj hc []).of ⟨rfl, rfl, rfl, rfl, f⟩))]; rfl
      · rw [spec e ⟨rfl, rfl, rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) _ (speak_nil (cap st) (sp _ (callO_serves (e := { e with ns := ns, y := y₁ }) hj hc [])))]; rfl
    · obtain ⟨y', own, rfl, f1, f2, u', mv', f3, f6, sp⟩ := sp
      obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [cased, Prod.mk.injEq] using e1
      have sv := callO_serves (O := O) (key := key) (ω := ω) (n := n) (e := { e with ns := ns, y := y', own := own }) hj hc []
      have := round_close (L := if made then [(e.j, (⟨e.r, e.t, ns⟩ : Rid c.p), y'.view)] else []) (ns := ns) (y' := y') (own := own) (v := .ok w)
        G hk hb h2 rc (by have := mv.trans mv'; cases made <;> exact this) (has_callO (g := g) (T := T) (e := { e with ns := ns, y := y', own := own }) none coin []) nofun
        (callO_nonce _ ⟨rfl, rfl, rfl, rfl⟩ ..) (fun st => ?_) (fun _ => sv) ?_ (fun p => absurd p np) (fun st => ?_) fun _ _ => ⟨u', f3, fun p => ?_, fun p => ?_⟩
      · cases made <;> exact this
      · obtain ⟨f4, f5⟩ := same (st.resolve_right np)
        exact sv.of ⟨rfl, rfl, rfl, f4.symm, (f1.trans f5).symm⟩
      · rw [spec { e with ns := ns, y := y', own := own } ⟨rfl, rfl, rfl, rfl⟩ (fun st => ⟨(same st).1, f1.trans (same st).2⟩) _
          (sp _ (sv.of ⟨rfl, rfl, rfl, rfl, f1.symm⟩) (callO_short _))]; rfl
      · rcases f2 with f2 | f2
        · rw [show y'.stage = .running from f2.trans run] at st; simp at st
        · rw [f2.1] at st; simp at st
      · rcases f2 with f2 | f2
        · rw [show y'.stage = .running from f2.trans run] at p; cases p
        · exact f2.2
      · obtain rfl := f6 p
        obtain ⟨_, rfl⟩ := mv'
        exact List.mem_cons_self
  unfold round at d
  dsimp only at d
  have nn (coin spoil) := callO_nonce (O := O) (key := key) (ω := ω) (n := n) (e := e) e ⟨rfl, rfl, rfl, rfl⟩ coin spoil (GyreHelped.expand o.rho)
  have ended (st : e.y.stage = .passed ∨ e.y.stage = .failed) (d : Did g ω T (pure (.error .Step, .helper n e none [], k)) s (v, h, k') s') :
      Follows' O key ω T x g (.round n b) v h k' s' := by
    obtain ⟨e1, rfl⟩ := did_pure.1 d
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using e1
    have := round_close (L := []) (ns := e.ns) (y' := e.y) (own := e.own) (v := .error .Step) G hk hb h2 rc (.refl h1)
      (has_callO (g := g) (T := T) none none []) nofun (nn _ _) (fun _ => callO_serves hj (by simp) _) (fun _ => callO_serves hj (by simp) _)
      (by unfold Helper.round; rcases st with st | st <;> rw [st]) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (by rcases st with st | st <;> simp [st]) (by rcases st with st | st <;> simp [st])
    rwa [show update k.procs n (some e) = k.procs by rw [← hk, update_eq_self]] at this
  cases st : e.y.stage <;> rw [st] at d <;> dsimp only at d
  · obtain ⟨e1, rfl⟩ := did_pure.1 d
    split_ifs at e1 with hb'
    · obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e1
      refine round_close (L := []) (ns := e.ns) (own := e.own) G hk hb h2 rc (.refl h1) (has_callO _ _ _) nofun (nn _ _) (by simp [st]) (by simp)
        ?_ (by simp [st]) (fun _ => ⟨rfl, .inl st, by rw [(h4 (.inl st)).2.1]⟩) (by simp)
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_pos (show b = (partOf key (o.rho, o.t) e).task from hb'), nn]
    · refine stop (by simp) (by simp [st]) (.refl h1) ?_ e1
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_neg (show ¬ b = (partOf key (o.rho, o.t) e).task from hb')]
  · split_ifs at d with l1 l2
    · obtain ⟨e1, rfl⟩ := did_pure.1 d
      refine stop (by simp) (by simp [st]) (.refl h1) ?_ e1
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_pos l1]
    · obtain ⟨e1, rfl⟩ := did_pure.1 d
      refine stop (by simp) (by simp [st]) (.refl h1) ?_ e1
      unfold Helper.round
      rw [st]
      dsimp only
      rw [if_neg l1, nn, if_pos (show (b.drop (64 * (partOf key (o.rho, o.t) e).me)).take 64 ≠ _ from l2)]
    obtain ⟨_, s₁, d1, d2⟩ := did_bind.1 d
    obtain ⟨r, s₂, d3, d4⟩ := did_bind.1 d2
    obtain ⟨f1, f2, lt⟩ := h4 (.inr st)
    have es : s₁ = { s with batches := s.batches.set n { m with nonces := some fun a => listed e.given.2 ((b.drop (64 * a)).take 64) } } := by
      have := did_move.1 d1
      change Under T (pure _) _ at this
      rw [under_pure, h1] at this
      dsimp only at this
      rw [if_pos ⟨by rw [f1]; rfl, e.j, h3.1, by rw [not_not.1 l2, listed_own lt]⟩] at this
      exact (congrArg Prod.snd this).symm
    have s2 : s₂ = s' := by rcases r with a | ⟨_, _, _⟩ <;> exact (did_pure.1 d4).2
    subst s2
    refine send (coin := none) (by simp) rfl (by simp [st]) (by simp [st]) ⟨(d1.reach G.reach).1, ?_, by rw [f2]; rfl⟩ ⟨_, es⟩ d3
      (fun e' f _ z hz => ?_) (fun _ => by rw [f2]; rfl) (by rcases r with a | ⟨_, _, _⟩ <;> exact (did_pure.1 d4).1)
    · rw [es, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1, f1, f2]; rfl
    · unfold Helper.round
      rw [st]
      dsimp only
      rw [if_neg l1, callO_nonce e' f, if_neg (show ¬ (b.drop (64 * (partOf key (o.rho, o.t) e).me)).take 64 ≠ _ from l2), callO_batch]
      erw [hz]
      cases z <;> rfl
  · obtain ⟨r₁, s₁, d1, d2⟩ := did_bind.1 d
    have lv := h5 (.inl st)
    obtain rfl := lv.eq h3
    have u : Up O key ω n (o.rho, o.t) s e := ⟨G.reach, h1, lv.deals⟩
    have hr := hear_spec u G.procs.echoes lv.own (h6.2 st) d1
    rcases r₁ with a | e₁
    · obtain ⟨e1, rfl⟩ := did_pure.1 d2
      obtain ⟨rfl, f1, f2⟩ := hr
      refine stop (by simp) (by simp [st]) (.refl h1) ?_ e1
      unfold Helper.round
      rw [st]
      dsimp only
      rw [f2 _ (callO_serves hj (by simp) _) (callO_forges f1 _)]
      rfl
    · obtain ⟨y₁, rfl, f1, f2, u₁, m₁, f3⟩ := hr
      obtain ⟨⟨e₂, coin⟩, s₂, d3, d4⟩ := did_bind.1 d2
      obtain ⟨y₂, rfl, g1, g2, u₂, m₂, g3, g4⟩ := toss_spec u₁ d3
      obtain ⟨r, s₃, d5, d6⟩ := did_bind.1 d4
      have s3 : s₃ = s' := by rcases r with a | ⟨_, _, _⟩ <;> exact (did_pure.1 d6).2
      subst s3
      refine send g3 (g2.trans (f2.trans st)) (by simp [st]) (fun _ => ⟨rfl, g1.trans f1⟩) u₂ (m₁.trans m₂) d5
        (fun e' f f' z hz => ?_) (fun p => absurd st p) (by rcases r with a | ⟨_, _, _⟩ <;> exact (did_pure.1 d6).1)
      have sv := (callO_serves (O := O) (key := key) (ω := ω) (n := n) (e := e') (f.1 ▸ hj) g3 []).of (e' := e)
        ⟨f.1.symm, f.2.1.symm, f.2.2.1.symm, (f' st).1.symm, (f' st).2.symm⟩ f.2.2.2.symm
      unfold Helper.round
      rw [st]
      dsimp only
      rw [f3 _ sv (callO_short _)]
      dsimp only [Except.bind]
      erw [g4 _ (sv.of ⟨rfl, rfl, rfl, rfl, f1⟩) (callO_coin g3), hz]
      cases z <;> rfl
  · exact ended (.inl st) d
  · exact ended (.inr st) d

/-- A new helper meets the invariant of a batch. -/
theorem new_inv [Wide] [X : Streams] {O : Oracles} (hX : Draws X O) {geo g} (hg : IsGeometry geo g) {P α : Type} {I : shows.Program P} {Y : P → α → Prop}
    {w : Part g α} {p : P} (hp : Implements (At g.κ (helperPt w.me)) I w.z Y p w.c) {id : Usize} {keys : alloc.vec.Vec _} {kid : Array U8 64#usize}
    {task seed : Array U8 32#usize} (hid : id.val = w.me) (hk : Strings keys.val (ofFn w.key)) (e1 : bytes kid.val = w.kid)
    (e2 : bytes task.val = w.task) (e3 : bytes seed.val = w.seed) :
    engine.Helper.new I geo id keys kid task seed p ⦃ x => Inv O w I Y x (.new g) ⦄ := by
  obtain ⟨g1, g2, g3, -⟩ := hg.sizes
  have me := w.me.2
  have m2 := hg.valid.bounds.2.2.2.1
  have lp : geo.to_points.val.length = g.M := by simpa using hg.toPoints.length
  refine WP.spec_mono (new_fields hX geo id keys kid task seed p fun _ => by omega) ?_
  rintro x ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, h⟩
  rw [if_pos ⟨by omega, by simpa [g1] using congrArg List.length hk⟩] at h
  obtain ⟨s, row, nonce⟩ := h
  rw [Inv, s]
  refine ⟨⟨⟨hg.valid, f1 ▸ hid, f2 ▸ g1, by rw [f3, ← g1, ← g2, ← g3]; rfl, f4 ▸ hk, f5 ▸ e1, f6 ▸ e2, ?_, ?_⟩, ?_, f9, f7 ▸ hp⟩, rfl⟩
  · rw [nonce, hid, (strings_get hk w.me).2, e3, e2, UScalar.cast_val_eq, hid, Nat.mod_eq_of_lt (by simp; omega)]; rfl
  · rw [IsView, row, hid]; exact hg.toPoints.ofFn_get w.me
  · have := (checks inferInstance).2.1.1
    rwa [f8, WP.spec_ok] at this
theorem begin_spec [Wide] {o : KeyOut c.p lock slots} {pub sk O'} (hp : IsPublic pub (c.setting e.r (o.rho, o.t)))
    (hs : IsHelperKey sk (helperOf key e.j e.r o)) :
    @begin (calls O') pub sk e.t e.given.2 (c.seed (.inl e.given.1)) ⦃ y => y.pub = pub ∧ y.sk = sk ∧ y.sender = none ∧ IsGeometry y.geo c.g ∧
      Inv O' (e.part key (GyreHelped.expand o.rho)) (@program (calls O')) (Left e.r e.t) y.helper (.new c.g) ⦄ := by
  have sh := hp.shape
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at sh
  obtain ⟨-, -, s1, s2, s3, -⟩ := sh
  have eg : (⟨pub.helpers, pub.corrupt, pub.lanes⟩ : Geometry) = c.g := by rw [s1, s2, s3]; rfl
  have va : Valid c.g := ⟨c.ok.1, c.valid.2.2.1⟩
  obtain ⟨r, e1, hr⟩ := WP.spec_imp_exists ((packs inferInstance).1 pub.helpers pub.corrupt pub.lanes)
  rcases r with _ | geo
  · exact absurd (eg ▸ va) hr
  replace hr : IsGeometry geo c.g := eg ▸ hr
  have lp : geo.to_points.val.length = c.M := by simpa using hr.toPoints.length
  have me : sk.me.val = e.j := hs.me
  have lt : e.t.val < 2 ^ 32 := by have := e.t.2; have := c.caps.2; change _ < c.groups + 1 at *; omega
  unfold begin
  rw [e1]
  simp only [bind_tc_ok, need, shows.View.of]
  refine WP.spec_bind (vec_get _ _ (by have := e.j.2; omega)) fun row hrow => ?_
  have vw : IsView c.k ⟨row⟩ (helperPt e.j) := by rw [IsView, hrow, me]; exact hr.toPoints.ofFn_get e.j
  refine WP.spec_bind (prepares inferInstance _ _ hp _ _ _ va.bounds.1 va.bounds.2.1 vw) fun a ha => ?_
  rw [vecOf, dif_pos (by have := usize_big; simp; omega), bind_tc_ok]
  refine WP.spec_bind (ha.2 e.t _ lt (by simp)) fun z hz => ?_
  refine WP.spec_bind (@new_inv _ (calls O') O' (draws_calls O') _ _ hr _ _ _ _ (e.part key (GyreHelped.expand o.rho)) _ hz _ _ _ _ _ me hs.peer hp.kid
    (bytes_arr _ _) (bytes_arr _ _)) fun y hy => ?_
  exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl, hr, hy⟩

theorem step_start [Wide] (O : Oracles) (key : Keys c) (j r t) : Step O key (.start j r t) := by
  intro ω T k s x g v h k' s' G d
  have rc := d.reach G.reach
  simp only [shim] at d
  obtain ⟨u, s₁, d1, d2⟩ := did_bind.1 d
  replace d1 := did_move.1 d1
  change Under T (pure _) _ at d1
  rw [under_pure] at d1
  have none (e1 : (none, s) = (u, s₁)) : Follows' O key ω T x g (.start j r t) v h k' s' := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    obtain ⟨e2, rfl⟩ := did_pure.1 d2
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e2
    exact .inl ⟨rfl, G⟩
  rcases ho : helperKey GyreHelped.expand slots ω s j r with _ | o <;> rw [ho] at d1
  · exact none d1
  dsimp only at d1
  split_ifs at d1 with ok
  swap
  · exact none d1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj d1
  obtain ⟨e2, rfl⟩ := did_pure.1 d2
  split_ifs at e2 with few
  swap
  · obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e2
    exact .inl ⟨rfl, rc.1, G.procs.frame G.reach rc.2 (List.prefix_append _ _) rfl (fun _ _ _ => Iff.rfl) rfl rfl rfl,
      G.labels.frame (fun _ _ => Iff.rfl) rfl rfl, G.signers.frame G.reach rc.2 List.prefix_rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e2
  have ho' := helperKey_stable _ _ _ rc.2 (fun y hy => (G.reach.core.key y hy).counted) ho
  have free : k.procs s.batches.length = Option.none := by
    rcases hk : k.procs s.batches.length with _ | e
    · rfl
    · obtain ⟨m, _, h1, -⟩ := G.procs.ok _ e hk
      simp at h1
  have good (x' : Code c) (c1 : x'.signers = x.signers) (c2 : ∀ i ≠ s.batches.length, x'.procs i = x.procs i)
      (c3 : ∀ y ∈ x'.procs s.batches.length, NodeOk O key ω s.batches.length ⟨j, r, c.size t, 0, .new _, [], [], s.batches.length, t⟩ (.start (.inl j) r (c.size t) (o.rho, o.t)) o y) :
      Good O key ω T { k with procs := update k.procs s.batches.length (some ⟨j, r, c.size t, 0, .new _, [], [], s.batches.length, t⟩) }
        { s with batches := s.batches ++ [Proc.start (.inl j) r (c.size t) (o.rho, o.t)] } x' := by
    refine ⟨rc.1, ⟨fun i e he => ?_, fun i hi => ?_, G.procs.echoes⟩, G.labels.frame (fun _ _ => Iff.rfl) rfl rfl,
      G.signers.frame G.reach rc.2 List.prefix_rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ c1⟩
    · by_cases hi : i = s.batches.length
      · subst hi
        obtain rfl : _ = e := by simpa using he
        refine ⟨_, o, by simp, ho', ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, few⟩, by simp [Helper.new], by simp [Helper.new], fun u => ?_, c3⟩
        refine iff_of_false (by simp) fun hu => ?_
        obtain ⟨a, lab, h1, h2, -⟩ := G.reach.core.spent _ _ hu
        obtain ⟨-, y, hy, -⟩ := G.reach.core.said _ _ h1
        have := (State.member_spec hy).1
        rw [h2] at this
        simp at this
      · have ok := G.procs.ok i e (by simpa [hi] using he)
        refine ok.frame G.reach rc.2 ?_ (fun _ => Iff.rfl) (c2 i hi)
        obtain ⟨m, _, h1, -⟩ := ok
        exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1
    · have ne : i ≠ s.batches.length := fun z => by simp [z] at hi
      rw [c2 i ne]; exact G.procs.none i (by simpa [ne] using hi)
  refine .inr ⟨nofun, _, has_callO _ _ _, ?_⟩
  rcases hp : some? (IsPublic · (c.setting r (o.rho, o.t))) with _ | pub
  · exact ⟨Option.none, x, by simp only [act, ho', hp], by simp, good x rfl (fun _ _ => rfl) (by simp [G.procs.none _ free])⟩
  have pb : IsPublic pub (c.setting r (o.rho, o.t)) := some?_spec (R := (IsPublic · (c.setting r (o.rho, o.t)))) hp
  obtain ⟨sk, e1, hs⟩ := some?_exists (R := (IsHelperKey · (helperOf key j r o))) (exists_helperKey _ (fun _ => by simp [helperOf]) fun _ => by simp [helperOf])
  obtain ⟨y, e2, rfl, rfl, f1, f2, f3⟩ := WP.spec_imp_exists (begin_spec (e := ⟨j, r, c.size t, 0, .new _, [], [], s.batches.length, t⟩)
    (O' := callO O key ω s.batches.length ⟨j, r, c.size t, 0, .new _, [], [], s.batches.length, t⟩ Option.none []) pb hs)
  refine ⟨Option.none, { x with procs := update x.procs s.batches.length (some y) }, ?_, by simp, good _ rfl (fun i hi => by simp [hi]) fun y₁ hy => ?_⟩
  · simp only [act, ho', hp]
    erw [e1]
    simp only [need, bind_tc_ok]
    erw [e2]
    rw [bind_tc_ok]
  · obtain rfl : _ = y₁ := by simpa using hy
    exact ⟨pb, hs, f2, inv_congr f3 ((callO_nonce _ ⟨rfl, rfl, rfl, rfl⟩ ..).trans (serves_base ok.1).part_nonce.symm) (by simp [Helper.new]),
      fun _ => rfl, by simp [f1]⟩
end Refine.GyreHelpedBatch.Play
