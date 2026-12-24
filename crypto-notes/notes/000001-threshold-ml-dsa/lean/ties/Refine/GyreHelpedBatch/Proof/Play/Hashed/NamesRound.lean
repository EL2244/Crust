import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesRoundMoves
/-! # A round uses each spot once -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

variable {n : ℕ} {e : Entry c} {b : Bytes} {t₀ t₁ : Trace c}
/-- The MAC of an echo that its honest author has not logged was not read. -/
theorem round_unread (m : Mirror D ω k t B) (o : Once D k t B) (he : k.procs n = some e) (run : e.y.stage = .running) {f}
    (node : e.blank blank D.zero = .echo f) {a : Fin c.M} (no : (a, e.rid, e.y.view) ∉ k.echoes) :
    Spot.hid e.r (.mac (label "echo", [zeroKey, e.y.rid, le 4 a, le 4 e.j, le 4 (e.y.echoStage (.echo f)), e.y.dg])) ∉ t.read := fun h => by
  have is := m.echoIs he run node
  rcases o.read _ _ h with ⟨_, _, -, q⟩ | ⟨_, _, _, _, -, q⟩ | ⟨ρ, rid, σ, d, a', j, h1, -, q, h4⟩ | ⟨_, _, _, -, -, q, -⟩
  · cases (Spot.hid.inj q).2
  · cases (Spot.hid.inj q).2
  · simp only [Point.mac.injEq, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at q
    obtain ⟨rfl, q2, q3, q4, rfl⟩ := q
    obtain rfl : a = a' := Fin.ext (Play.le4_inj (helper_lt _) (helper_lt _) q2)
    obtain rfl : e.j = j := Fin.ext (Play.le4_inj (helper_lt _) (helper_lt _) q3)
    rcases h4 with ⟨V, is', log⟩ | ⟨e₀, p, -, dead⟩
    · obtain ⟨rfl, rfl⟩ := is.unique m.numbered m.seen is' q4
      exact no log
    · obtain rfl := rid_back m.numbered m.seen is.1 h1
      have own : (e.rid.nonces e.j).val = n := ((m.entry he).2.2.2 run).2.1
      rw [own, he] at p
      cases p
      rw [run] at dead; cases dead
  · exact absurd (congrArg Prod.fst (Point.mac.inj q)) (by dsimp only; decide)
/-- The tries at a forged MAC: none, or one read of a MAC that an honest helper has not logged. -/
theorem round_probes (m : Mirror D ω k t B) (o : Once D k t B) (he : k.procs n = some e) {hq x}
    (g : Go D.u false (probes D.zero k (.inl ⟨.round n b, hq⟩)) t x t₀) : t₀ = t ∨ (e.y.stage = .running ∧ GyreHelped.Small b ∧
      (∀ O, Leaves (fun r => ∃ x, r = .error x) (Play.hear O D.zero n e k.toBook b)) ∧ ∃ a ∉ c.Ch, ∃ σ bd,
        t₀ = { t.used D.u (.hid e.r (.mac (label "echo", [zeroKey, e.y.rid, le 4 a, le 4 e.j, le 4 σ, e.y.dg]))) with bad := bd }) := by
  unfold probes at g
  dsimp only at g
  rw [he] at g
  dsimp only at g
  split_ifs at g with run
  swap; · exact .inl (go_pure.1 g).2.symm
  split at g
  swap; · exact .inl (go_pure.1 g).2.symm
  rename_i f node
  split at g
  swap; · exact .inl (go_pure.1 g).2.symm
  rename_i v tags a rd fd
  obtain ⟨-, ha, no⟩ : a ≠ e.j ∧ a ∉ c.Ch ∧ (a, e.rid, e.y.view) ∉ k.echoes := by simpa using List.find?_some fd
  unfold Go probe at g
  rw [if_neg (round_unread m o he run.1 node no)] at g
  obtain ⟨_, t₂, g1, g2⟩ := go_bind.1 g
  obtain ⟨-, rfl⟩ := go_use.1 g1
  exact .inr ⟨run.1, run.2, fun _ => once_lack rd node ha no, a, ha, _, _, go_flag.1 g2⟩
/-- The notes after a round of helper `n`. -/
structure RoundNotes (k k' : Notes c) (n : ℕ) (e e' : Entry c) : Prop where
  procs : k'.procs = update k.procs n (some e')
  ids : e'.j = e.j ∧ e'.r = e.r ∧ e'.given = e.given ∧ (e.y.stage = .failed → e'.y.stage = .failed)
  rest : k'.signers = k.signers ∧ k'.asked = k.asked
  echoes : k'.echoes = k.echoes ∨ ∃ ρ V, k'.echoes = (e.j, ρ, V) :: k.echoes
theorem RoundNotes.echo_le {e'} (h : RoundNotes k k' n e e') : k.echoes ⊆ k'.echoes := by
  rcases h.echoes with q | ⟨_, _, q⟩ <;> rewrite [q]
  exacts [List.Subset.refl _, List.subset_cons_self _ _]
theorem round_once (o : Once D k t B) (he : k.procs n = some e) (hj : e.j ∉ c.Ch) {e'} (h : RoundNotes k k' n e e') (st : Stable k k')
    (l : Later D.u t t') (le : B.Le B') (up : Upto D k' t' B' t → Upto D k' t' B' t') : Once D k' t' B' := by
  have one {m x} (hx : k.procs m = some x) : ∃ x' ∈ k'.procs m, x'.j = x.j ∧ x'.r = x.r ∧ x'.given = x.given ∧ (x.y.stage = .failed → x'.y.stage = .failed) := by
    rw [h.procs]
    by_cases q : m = n
    · subst q; obtain rfl := Option.some.inj (he.symm.trans hx); exact ⟨e', update_self .., h.ids⟩
    · exact ⟨x, by rw [update_of_ne q]; exact hx, rfl, rfl, rfl, id⟩
  have firm : Firm k t k' := ⟨fun m x hx s => let ⟨x', a, b, _, _, d⟩ := one hx; ⟨x', a, b, d s⟩,
    fun m x hx => let ⟨x', a, b1, b2, b3, _⟩ := one hx; ⟨x', a, by rw [nonceSpot, nonceSpot, b1, b2, b3]⟩,
    fun _ _ _ _ _ q => h.rest.1 ▸ q, h.echo_le, h.rest.2 ▸ ⟨List.Subset.refl _, fun _ q => .inl q⟩⟩
  refine (up (o.upto st firm l.toGrows le)).once o st l le.1 h.rest.2 fun a ρ V q => ?_
  rcases h.echoes with p | ⟨_, _, p⟩ <;> rw [p] at q
  · exact o.echoes _ _ _ q
  · rcases List.mem_cons.1 q with q | q
    · cases q; exact hj
    · exact o.echoes _ _ _ q
/-- The end of a round: the helper speaks. -/
theorem round_send {w} {k₁ : Notes c} {e₂ : Entry c} {B₁} (m' : Mirror D ω k' t' B') (hj : e.j ∉ c.Ch) (ok : e.y.stage ≠ .failed)
    (run : e₂.y.stage = .running) (ids : e₂.j = e.j ∧ e₂.r = e.r ∧ e₂.given = e.given)
    (same : k₁.procs = k.procs ∧ k₁.signers = k.signers ∧ k₁.asked = k.asked ∧ k₁.echoes = k.echoes) {t₂}
    {r} (g1 : Go D.u false (serveT (serve ω w) (speak D.zero n e₂) B₁) t₁ (r, B') t₂)
    (fin : (∃ a, r = .error a ∧ k' = { k₁ with procs := update k₁.procs n (some { e with y := { e.y with stage := .failed } }) }) ∨
      ∃ v e'' made, r = .ok (v, e'', made) ∧ k' = { k₁ with
        procs := update k₁.procs n (some e''), echoes := if made then (e.j, e''.rid, e''.y.view) :: k₁.echoes else k₁.echoes }) :
    (∃ e', RoundNotes k k' n e e') ∧ k'.seen = k₁.seen ∧ k'.strange = k₁.strange ∧ k'.made = k₁.made ∧ B'.T = B₁.T ∧ B'.C = B₁.C ∧
      (Upto D k' t' B' t₁ → Upto D k' t' B' t₂) := by
  have sp : RoundSpoke D.zero e₂ r ∧ B'.T = B₁.T ∧ B'.C = B₁.C := by
    change Go D.u false (serveT (serve ω w) (fetch e₂.r (bought D.zero e₂ ++ round_out D e₂) >>= fun F =>
      moves (Play.speak (oraclesOf F) D.zero n e₂)) B₁) t₁ (r, B') t₂ at g1
    obtain ⟨F, B₃, t₄, h1, h2⟩ := serves_bind.1 g1
    rw [serve_moves] at h2
    obtain ⟨-, rfl, -⟩ := go_fetch h1
    exact ⟨serves_leaves round_spoke h2, (round_silent (round_speak_calls _ _) h2).1, (round_silent (round_speak_calls _ _) h2).2.1⟩
  rcases fin with ⟨a, rfl, rfl⟩ | ⟨v', e₃, made, rfl, rfl⟩
  · exact ⟨⟨{ e with y := { e.y with stage := .failed } }, by rw [← same.1], ⟨rfl, rfl, rfl, fun _ => rfl⟩, ⟨same.2.1, same.2.2.1⟩, .inl same.2.2.2⟩, rfl, rfl, rfl, sp.2.1, sp.2.2,
      fun h => (round_speak_once m' (ids.1 ▸ hj) run (fun _ _ _ p => by cases p) h g1).1⟩
  · obtain ⟨y₃, own, q, -⟩ := sp.1
    refine ⟨⟨e₃, by rw [← same.1], ⟨q ▸ ids.1, q ▸ ids.2.1, q ▸ ids.2.2, fun s => absurd s ok⟩, ⟨same.2.1, same.2.2.1⟩, ?_⟩, rfl, rfl, rfl,
      sp.2.1, sp.2.2, fun h => (round_speak_once m' (ids.1 ▸ hj) run (fun _ _ _ p => ?_) h g1).1⟩
    · cases made
      exacts [.inl same.2.2.2, .inr ⟨_, _, by rw [← same.2.2.2]; rfl⟩]
    · cases p
      exact ⟨update_self .., fun p => by rw [p, ids.1]; exact List.mem_cons_self⟩

attribute [local irreducible] Helper.node speak hear whereOf serveT Go nodeOf Proc.signAt in
theorem once_round [Wide] (n : ℕ) (b : Bytes) (hq) : OnceStep D (.inl ⟨.round n b, hq⟩) := by
  intro ω k B t v k' B' t' m m' st o g nb
  have l := steady_later.step ω D.zero _ _ _ _ _ g
  obtain ⟨_, t₀, g0, g⟩ := go_bind.1 g
  obtain ⟨y, t₅, g1, g⟩ := go_bind.1 g
  obtain ⟨_, t₆, g2, g⟩ := go_bind.1 g
  obtain ⟨_, t₇, g3, g⟩ := go_bind.1 g
  obtain ⟨q, rfl⟩ := go_pure.1 g
  obtain rfl : y = ((v, k'), B') := by obtain ⟨⟨_, _⟩, _⟩ := y; cases q; rfl
  clear q g
  have last (h : Upto D k' t₇ B' t₅) : Upto D k' t₇ B' t₇ := by
    have := h.flags t₇.named t₇.bad
    rwa [show ({ t₅ with named := t₇.named, bad := t₇.bad } : Trace c) = t₇ by rw [go_flag.1 g3, go_note.1 g2]] at this
  change Go D.u false (serveT (serve ω (whereOf D.zero k (.inl ⟨.round n b, hq⟩))) (toParty k (k.procs n) (GyreHelped.Small b) (fun _ => True) fun e =>
    round D.zero n e k (((k.made.find? (·.2 = n)).map (·.1)).getD []) b) B) t₀ ((v, k'), B') t₅ at g1
  have le := (served_grows m.solid g1).2
  rcases he : k.procs n with _ | e
  · rw [he] at g1
    obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g1
    cases q
    obtain rfl : t = t₀ := by unfold probes at g0; dsimp only at g0; rw [he] at g0; exact (go_pure.1 g0).2
    exact (last ⟨o.clean, fun s hs => (o.fresh s hs).mono hs st ⟨fun _ e h s => ⟨e, h, rfl, s⟩, fun _ e h => ⟨e, h, rfl⟩, fun _ _ _ _ _ h => h,
      List.Subset.refl _, List.Subset.refl _, fun _ h => .inl h⟩ l.toGrows le, fun r z hz => (o.read r z hz).mono st ⟨fun _ e h s => ⟨e, h, rfl, s⟩,
      fun _ e h => ⟨e, h, rfl⟩, fun _ _ _ _ _ h => h, List.Subset.refl _, List.Subset.refl _, fun _ h => .inl h⟩ l.toGrows le.1, o.fronts⟩).once
      o st l le.1 rfl o.echoes
  obtain ⟨hj, sz, early, late⟩ := m.entry he
  have pr := round_probes m o he g0
  have still {a e'} (no : e.y.stage ≠ .running ∨ ¬ GyreHelped.Small b)
      (g : Go D.u false (serveT (serve ω (whereOf D.zero k (.inl ⟨.round n b, hq⟩))) (pure (a, { k with procs := update k.procs n (some e') })) B) t₀
        ((v, k'), B') t₅) (ids : e'.j = e.j ∧ e'.r = e.r ∧ e'.given = e.given ∧ (e.y.stage = .failed → e'.y.stage = .failed)) : Once D k' t₇ B' := by
    obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g
    cases q
    obtain rfl := pr.resolve_right fun p => no.elim (· p.1) (· p.2.1)
    exact round_once o he hj ⟨rfl, ids, ⟨rfl, rfl⟩, .inl rfl⟩ st l le last
  have self : k = { k with procs := update k.procs n (some e) } := by rw [← he, update_eq_self]
  rw [he] at g1
  unfold toParty at g1
  dsimp only at g1
  by_cases hb : GyreHelped.Small b
  swap; · rw [if_pos hb] at g1; exact still (.inr hb) (e' := e) (by rw [← self]; exact g1) ⟨rfl, rfl, rfl, id⟩
  rw [if_neg (not_not.2 hb), if_pos trivial] at g1
  unfold round at g1
  dsimp only at g1
  have wh : (whereOf D.zero k (.inl ⟨.round n b, hq⟩)).run = some e.r ∧
      (whereOf D.zero k (.inl ⟨.round n b, hq⟩)).rid = digAt (label "batch", [ofFn (dig e.r), ofFn e.given.2, b]) ∧
      ∀ V tag a z a', Go D.u false ((whereOf D.zero k (.inl ⟨.round n b, hq⟩)).coinIn V tag) a z a' →
        z = coinInput { e.y with
          dg := if e.blank blank D.zero matches .show .. | .list .. then ofFn (D.u (.dig (label "common", [e.y.dg, b])) : Dig) else e.y.dg,
          view := e.y.view ++ V.getLast?.toList } tag ∧ (a' = a ∨ ∃ d, a' = a.used D.u (.dig d)) := by
    unfold whereOf
    dsimp only
    rw [he]
    refine ⟨rfl, rfl, fun V tag a z a' g => ?_⟩
    dsimp only at g
    by_cases ld : (e.blank blank D.zero matches .show .. | .list ..) = true
    · erw [if_pos ld] at g
      obtain ⟨d, a₁, c1, c2⟩ := go_bind.1 g
      obtain ⟨_, c3, rfl⟩ := go_map.1 c1
      obtain ⟨rfl, rfl⟩ := go_use.1 c3
      obtain ⟨rfl, rfl⟩ := go_pure.1 c2
      exact ⟨by rw [if_pos ld], .inr ⟨_, rfl⟩⟩
    · erw [if_neg ld] at g
      obtain ⟨d, a₁, c1, c2⟩ := go_bind.1 g
      obtain ⟨rfl, rfl⟩ := go_pure.1 c1
      obtain ⟨rfl, rfl⟩ := go_pure.1 c2
      exact ⟨by rw [if_neg ld], .inl rfl⟩
  cases hs : e.y.stage <;> rw [hs] at g1 <;> dsimp only at g1
  · split_ifs at g1 <;> exact still (.inl (by simp [hs])) g1 ⟨rfl, rfl, rfl, by simp [hs]⟩
  · split_ifs at g1 with len own
    · exact still (.inl (by simp [hs])) g1 ⟨rfl, rfl, rfl, by simp [hs]⟩
    · exact still (.inl (by simp [hs])) g1 ⟨rfl, rfl, rfl, by simp [hs]⟩
    obtain rfl := pr.resolve_right fun p => by rw [hs] at p; cases p.1
    obtain ⟨⟨rid, k₂⟩, B₂, t₂, h1, g1⟩ := serves_bind.1 g1
    obtain ⟨d', B₄, t₄, h3, h4⟩ := serves_bind.1 h1
    obtain ⟨q, rfl, rfl⟩ := serves_pure.1 h4
    cases q
    obtain ⟨rfl, h5⟩ := serves_own.1 h3
    obtain ⟨rfl, rfl⟩ := go_use.1 h5
    obtain ⟨_, B₃, t₃, h2, g1⟩ := serves_bind.1 g1
    obtain ⟨r₂, B₅, t₉, sp1, sp2⟩ := serves_bind.1 g1
    obtain ⟨rfl, rfl⟩ : B₅ = B' ∧ t₉ = t₅ := by rcases r₂ with a | ⟨v', e₃, made⟩ <;> exact (serves_pure.1 sp2).2
    obtain ⟨⟨e', nt⟩, s1, s2, s3, -, eC, up⟩ := round_send (k := k) (e := e)
      (k₁ := { k.list (listing c.M (ofFn e.given.2) b) with seen := _ :: k.seen }) m' hj (by simp [hs]) (by rfl) (by exact ⟨rfl, rfl, rfl⟩)
      ⟨rfl, rfl, rfl, rfl⟩ sp1 (by
        rcases r₂ with a | ⟨v', e₃, made⟩ <;> have q := (Prod.mk.inj (serves_pure.1 sp2).1).2.symm
        exacts [.inl ⟨a, rfl, q⟩, .inr ⟨v', e₃, made, rfl, q⟩])
    refine round_once o he hj nt st l le fun h => last (up ?_)
    replace h := h.usedPub (s := .dig (label "batch", [ofFn (dig e.r), ofFn e.given.2, b])) nofun nofun
    obtain ⟨-, un, cs⟩ := go_join (serves_play.1 h2)
    rcases cs with ⟨x, j, ns', x1, x2, x3, rid, t₈, r1, r2⟩ | ⟨-, rfl, -⟩
    swap; · exact h
    obtain ⟨pk, p0⟩ := early hs
    simp only [answer, answerWith, under_pure, p0] at un
    rw [← (Prod.mk.inj un).2] at x1
    have fx : x.run = e.r ∧ x.task = e.t ∧ ns' = fun a => (k.list (listing c.M (ofFn e.given.2) b)).helperNo e.given.2 a (chunks c.M b a) := by
      split_ifs at x1
      · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 p0).1] at x1
        cases x1; cases x3; exact ⟨rfl, rfl, rfl⟩
      · rw [p0] at x1; cases x1; cases x3
    rw [wh.2.1] at r1
    rw [wh.1] at r2
    obtain ⟨_, r3, rfl⟩ := go_map.1 r1
    obtain ⟨rfl, rfl⟩ := go_use.1 r3
    rw [fx.1, fx.2.1, fx.2.2] at r2
    refine round_cells_once (ρ := ⟨e.r, e.t, _⟩) o m' st ⟨e.given.2, b, not_not.1 len, sz, by rw [s2]; exact List.subset_append_right _ _, fun a => ?_, rfl,
      by rw [s1]; exact List.mem_cons_self⟩ (by rfl) r2 eC (h.usedPub (s := .dig _) nofun nofun)
    show Notes.helperNo _ _ _ _ = _
    unfold Notes.helperNo Notes.other
    rw [s2, s3, nt.procs]
    congr 4; funext z
    by_cases q : z.2 = n
    · simp only [q, update_self, show (k.list (listing c.M (ofFn e.given.2) b)).procs n = some e from he, Option.mem_def, Option.some.injEq,
        exists_eq_left', nt.ids.1, nt.ids.2.2.1]
    · rw [update_of_ne q]; rfl
  · obtain ⟨J, own, pk, u, ho, hm⟩ := late hs
    obtain ⟨⟨r, k₂⟩, B₂, t₂, h1, g1⟩ := serves_bind.1 g1
    have same : k₂.procs = k.procs ∧ k₂.signers = k.signers ∧ k₂.asked = k.asked ∧ k₂.echoes = k.echoes := by
      rcases (round_hear_once m m (.refl _) (.refl _) (List.Subset.refl _) he hs h1).2.1 with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
    rcases r with a | e₁
    · obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g1
      cases q
      have nt : RoundNotes k { k₂ with procs := update k₂.procs n (some { e with y := { e.y with stage := .failed } }) } n e
          { e with y := { e.y with stage := .failed } } :=
        ⟨by rw [← same.1], ⟨rfl, rfl, rfl, fun _ => rfl⟩, ⟨same.2.1, same.2.2.1⟩, .inl same.2.2.2⟩
      refine round_once o he hj nt st l le fun h => last ((round_hear_once m m' st le.1 nt.echo_le he hs h1).1 ?_).1
      rcases pr with rfl | ⟨-, -, -, a, ha, σ, bd, rfl⟩
      · exact h
      refine (h.usedHid m' (z := .mac (label "echo", [zeroKey, e.y.rid, Rust.le 4 a, Rust.le 4 e.j, Rust.le 4 σ, e.y.dg])) ⟨shaped_echo ha hj, rfl⟩ (.inr (.inr (.inl ⟨e.rid, e.y.rid, σ, e.y.dg, a, e.j, J.rid.mono st, rfl, rfl,
        .inr ⟨{ e with y := { e.y with stage := .failed } }, ?_, rfl, rfl⟩⟩)))).flags _ bd
      rw [show (e.rid.nonces e.j).val = n from own]; exact update_self ..
    obtain ⟨x, B₃, t₃, h2, g9⟩ := serves_bind.1 g1
    obtain ⟨-, -, O, hv, hr, loud⟩ := round_hear_once m m (.refl _) (.refl _) (List.Subset.refl _) he hs h1
    obtain rfl := pr.resolve_right fun p => by obtain ⟨_, q⟩ := serves_leaves (p.2.2.1 O) hr; cases q
    have heard := serves_leaves round_heard hr
    obtain ⟨y₁, rfl, r1, r2, -⟩ := id heard
    have tossed : x.1.j = e.j ∧ x.1.r = e.r ∧ x.1.given = e.given ∧ x.1.y.stage = y₁.stage := by
      rw [serve_moves] at h2
      refine serves_leaves (P := fun x => x.1.j = e.j ∧ x.1.r = e.r ∧ x.1.given = e.given ∧ x.1.y.stage = y₁.stage) ?_ h2
      unfold toss
      split
      exacts [fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩]
    obtain ⟨r₂, B₅, t₉, sp1, sp2⟩ := serves_bind.1 g9
    obtain ⟨rfl, rfl⟩ : B₅ = B' ∧ t₉ = t₅ := by rcases r₂ with a | ⟨v', e₃, made⟩ <;> exact (serves_pure.1 sp2).2
    obtain ⟨⟨e', nt⟩, s1, -, -, eT, -, up⟩ := round_send (k := k) m' hj (by simp [hs]) (tossed.2.2.2.trans (r2.trans hs))
      ⟨tossed.1, tossed.2.1, tossed.2.2.1⟩ same sp1 (by
        rcases r₂ with a | ⟨v', e₃, made⟩ <;> have q := (Prod.mk.inj (serves_pure.1 sp2).1).2.symm
        exacts [.inl ⟨a, rfl, q⟩, .inr ⟨v', e₃, made, rfl, q⟩])
    obtain ⟨q1, q2, -⟩ := round_silent (round_hear_calls _ _ _ _) hr
    have did := (did_moves (round_third (round_hear_calls _ _ _ _)) m.solid hr).2.2.2 0 _ _ (.refl _) (.refl _)
    rw [q2] at did
    have nd : nodeOf O D.zero (tableOf ω B.C) pk e = nodeOf (D.cor e) D.zero (tableOf ω B.C) pk e := round_nodeOf hv
    obtain ⟨y', q3, -, -, u₁, -⟩ := hear_spec (round_up hv.symm u) (m.good _ (.refl _)).procs.echoes (by rw [nd]; exact ho) (by rw [nd]; exact hm) did
    rw [← q2] at u₁
    refine round_once o he hj nt st l le fun h => last (up ?_)
    obtain ⟨h', fr⟩ := (round_hear_once m m' st le.1 nt.echo_le he hs h1).1 h
    refine round_toss_once o m' st l nb le.1 nt.rest.2 u₁ q1 fr (fun tag f node => ?_) h2 (eT ▸ .refl _) h'
    have sk := (blank_skel (O := blank) (key := D.zero) { e with y := y₁ }).symm
    rw [node] at sk
    obtain ⟨p1, p2, p3⟩ := round_point m st le.1 he hs heard sk fun p => ⟨(loud p).1, s1 ▸ (loud p).2⟩
    refine ⟨p1, fun a z a' g => ?_⟩
    obtain ⟨rfl, q⟩ := wh.2.2 _ _ _ _ _ g
    refine ⟨?_, q⟩
    erw [← p2, ← p3]
    cases tag <;> rfl
  · exact still (.inl (by simp [hs])) (e' := e) (by rw [← self]; exact g1) ⟨rfl, rfl, rfl, id⟩
  · exact still (.inl (by simp [hs])) (e' := e) (by rw [← self]; exact g1) ⟨rfl, rfl, rfl, id⟩
end Refine.GyreHelpedBatch.Play.Hashed
