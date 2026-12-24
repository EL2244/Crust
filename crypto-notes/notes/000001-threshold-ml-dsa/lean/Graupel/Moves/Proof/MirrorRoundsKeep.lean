import Graupel.Moves.Proof.MirrorRoundsTurn
/-! # Across resharing: the round in which a new party stores its share -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls
open Graupel.Reshare.Moves.Wide (Memory Grows)
variable {E : Evaluator} {L : Line} {kem : Kem}
/-- The core after the round, with the name of the new sharing and the share a. -/
def stored (c : Core E L) (r : ℕ) (o : Role L) (T : Table) (name : Digest) (a : RQ) : Core E L :=
  { c.put r .idle with held := some ⟨⟨o.me.party, L.t o.q.new, L.n o.q.new, T, name, a, 0⟩, fun _ => .idle, fun _ => none⟩ }
/-- The tests of the round. -/
def Listed (o : Role L) (v : Values) (l : ByParty Values) : Prop :=
  On (·.val < L.n o.q.new) l ∧ l o.me.party = some v ∧ Passes (L.t o.q.new) (L.n o.q.new) fun k => (l k).getD 0
theorem advance_stop {c : Core E L} {r o d view a v} {l : ByParty Values} (e : c.runs r = .listed o d view a v)
    (n : ¬ (Listed o v l ∧ c.held.isNone)) : advance (CT := kem.CT) c r (.lists l) = pure (.dropped, c.put r .idle) := by
  simp only [advance, e]; exact if_neg fun u => n ⟨⟨u.1, u.2.1, u.2.2.1⟩, u.2.2.2⟩
theorem advance_keep {c : Core E L} {r o d view a v} {l : ByParty Values} (e : c.runs r = .listed o d view a v) (u : Listed o v l)
    (n : c.held.isNone) : advance (CT := kem.CT) c r (.lists l) = digestOf (.handle view l) >>= fun handle =>
      keys (.keep r d handle a (L.n o.q.new)) >>= fun _ => digestOf (.group c.table.toPublished (L.t o.q.new) (L.n o.q.new) handle) >>= fun name =>
        (fun k => (.stored k, stored c r o c.table name a)) <$> o.tags r o.q.New d .stored handle := by
  simp only [advance, e]; exact if_pos ⟨u.1, u.2.1, u.2.2, n⟩
/-- The calls of the round on both sides. -/
theorem Scene.Lock.stores {G : World E L kem} {X : Scene G} {s : Lane E L kem} {v' m b} (c : X.Set) (h : X.Lock s (v', m, b))
    {u u' : Core E L} {r o d view a a' v} {l : ByParty Values} (e : u.runs r = .listed o d view a v) (e' : u'.runs r = .listed o d view a' v)
    (table : u'.table = u.table) (ok : Listed o v l) (n : u.held.isNone) (n' : u'.held.isNone)
    (top : X.Top (go X.ask (advance u r (.lists l)) s).2) : ∃ k name w γ,
    (go X.ask (advance u r (.lists l)) s).1 = (.stored k, stored u r o u.table name a) ∧
    go (G.chore X.i X.ek X.mark) (Moves.own (advance u' r (.lists l))) (v', m, b) =
      ((.stored k, stored u' r o u.table name a'), w, m, { b with gate := γ }) ∧
    X.Lock (go X.ask (advance u r (.lists l)) s).2 (w, m, { b with gate := γ }) := by
  rw [advance_keep e ok n] at top ⊢
  rw [advance_keep e' ok n', table, Scene.go_own]
  simp only [go_bind (p := digestOf (.handle view l)), go_bind (p := keys _)] at top ⊢
  have h₁ : X.Lock (go X.ask (digestOf (.handle view l)) s).2 (v', m, b) := ⟨h.logs, h.hold⟩
  obtain ⟨w, γ, a1, a2⟩ := h₁.keep c r d (G.F.hash (.inr (.handle view l))) a a' (L.n o.q.new) (top.back (X.go_up ..))
  obtain ⟨y, w', γ', b1, ⟨k, name, b2, rfl⟩, b3⟩ := Scene.Lock.pair c
    (T := fun y y' => ∃ k name, y = (Reply.stored k, stored u r o u.table name a) ∧ y' = (Reply.stored k, stored u' r o u.table name a'))
    (pair_bind (Scene.soft_digest _) fun name => pair_map (Scene.soft_tags ..) fun k => ⟨k, name, rfl, rfl⟩) a2 ⟨rfl, fun _ => .inl rfl⟩ top
  refine ⟨k, name, w', γ', b2, ?_, b3⟩
  rw [Scene.go_own] at b1
  refine Eq.trans ?_ b1
  show go _ _ (G.chore X.i X.ek X.mark (.own (.key (.keep r d (G.F.hash (.inr (.handle view l))) a' (L.n o.q.new)))) (v', m, b)).2 = _
  rw [a1]; rfl
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {z : Seed}
theorem deal_keep (m : Memory E L) (b : Base L) {d j name y} (e : b.r.runs d = some y)
    (u : j ∈ y.added \ b.r.fallen y.q.new ∧ ¬ b.r.held (y.q.new, j)) : G.deal m b (.keep d j name) =
    (some (y.q.new, j), m.stored (.keep d j name) (some (y.q.new, j)), { b with
      r := { b.r with held := update b.r.held (y.q.new, j) true }
      s := { b.s with share := update b.s.share (y.q.new, j) (b.s.sum d j).1 } }) := by
  simp only [deal, Deal.serve, e, if_pos u, eval_pure]
theorem Starts.keeping {l : ByParty Values} {o d view p v} (S : G.Starts Γ s t i run (.inr (.inr (.lists l))) z)
    (e : (t.h.core i).runs run = .listed o d view p v) : G.Ends Γ s t i run (.inr (.inr (.lists l))) z := by
  have D := S.rel.deals
  have eL := S.stage
  rw [e, fillStage] at eL
  obtain ⟨a, mark⟩ := Option.isSome_iff_exists.1 (S.sane.added i run d (by rw [eL]; rfl))
  have of : s.g.marks.of i o.me d = a := by simp only [Marks.of, mark, Option.getD_some]
  have none : (coreL s i (.inr (.inr (.lists l)))).held.isNone = (coreR s t i (.inr (.inr (.lists l)))).held.isNone := by
    show (s.g.core i).held.isNone = (t.h.core i).held.isNone
    rw [S.heldL]; split_ifs <;> simp
  have plain (q : a = false) := S.work_plain (fun u => let ⟨_, u⟩ := u.1; nomatch u) fun ⟨_, y, u, f⟩ => by
    rw [e] at u; cases u; rw [S.rel.alike.marks, S.seat.1, of, q] at f; cases f
  have lean' (q : a = true) := S.work_lean (d := d) (me := o.me) rfl (by rw [e]; rfl) (of.trans q)
  by_cases ok : Listed o v l ∧ (coreL s i (.inr (.inr (.lists l)))).held.isNone
  swap
  · have w := walk_msg (G := G) (s := s) (i := i) (run := run) (z := z) (.lists l)
    rw [advance_stop (c := coreL s i (.inr (.inr (.lists l)))) eL ok] at w
    have r := advance_stop (kem := kem) (c := coreR s t i (.inr (.inr (.lists l)))) e (none ▸ ok)
    refine S.turn (w := t.h.vault) (γ := t.b.gate) (X := .idle) (X' := .idle) ?_ (by rw [w]; exact S.lock) (by rw [w]; rfl) rfl
      (by rw [w]; exact .stop) (.inl ⟨rfl, rfl⟩) (by rw [w]; exact ⟨rfl, rfl⟩) nofun
    cases a
    · rw [plain rfl, fed_msg, r, w]; rfl
    · rw [lean' rfl, w]; simp only [lean, show (coreR s t i (.inr (.inr (.lists l)))).runs run = _ from e, r]; rfl
  have fits := S.sane.stage i run
  rw [eL] at fits
  obtain ⟨big, tid, n, trail⟩ := fits
  obtain ⟨seat, -, admits, -⟩ := S.sane.began i run _ trail
  obtain rfl : i = (o.q.new, o.me.party) := seat.trans (Prod.ext (if_neg (not_lt.2 big)) rfl)
  have bare := (S.sane.bare _ (Option.isNone_iff_eq_none.1 ok.2)).1
  have table : (coreL s (o.q.new, o.me.party) (.inr (.inr (.lists l)))).table = G.T := (S.sane.seat _).2.trans S.rel.alike.keys.2.2
  have w := walk_msg (G := G) (s := s) (i := (o.q.new, o.me.party)) (run := run) (z := z) (.lists l)
  obtain ⟨k, name, v', γ, a1, a2, a3⟩ := S.lock.stores (S.set _) (u := coreL s _ (.inr (.inr (.lists l))))
    (u' := coreR s t _ (.inr (.inr (.lists l)))) eL e (S.seat.2.trans table.symm)
    ok.1 ok.2 (none ▸ ok.2) (by have := S.top fun _ _ _ _ => False; rw [w] at this; exact this)
  rw [table] at a1 a2
  have out : (G.walk s (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z).1.1 = .inr (.stored k) := by rw [w]; exact congrArg (Sum.inr ·.1) a1
  have core : (G.walk s (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z).1.2 = _ := (congrArg (·.1.2) w).trans (congrArg (·.2) a1)
  have mk : (G.after s (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z).2.g.marks =
      { s.g.marks with holds := update s.g.marks.holds (o.q.new, o.me.party) a } := by
    rw [S.marks, out]; simp only [Marks.after, eL, S.seatL, of]
  have lock : (G.scene s (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z).Lock (G.walk s (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z).2
      (v', t.m, { t.b with gate := γ }) := by rw [w]; exact a3
  have deals {t' : G.Right} (runs : t'.b.r.runs = t.b.r.runs) (lists : t'.b.r.lists = t.b.r.lists) := S.deals (t' := t') core (fun _ => .inl rfl) nofun
    (fun _ y q => ⟨y, runs ▸ q, Subset.refl _⟩)
    (fun d y q => have q : y ∈ t.b.r.runs d := runs ▸ q
      ⟨.inl ⟨y, q, rfl⟩, fun _ u => .inl ⟨y, q, u⟩, fun _ u => .inl ⟨y, q, u⟩, fun _ u => .inl ⟨y, q, u, rfl⟩⟩)
    (fun d q => .inl (by rw [mk] at q; exact q)) (runs ▸ lists ▸ D.lists) (adds := fun u q d f g => by
      rw [S.trail core] at q; simp only [Ghost.after, update_self] at q
      exact .inl ⟨u, q, f, rfl, .inl (g.resolve_right nofun)⟩) (weighed := nofun)
  have empty : t.m.held (o.q.new, o.me.party) = .none := (D.name _).trans (if_neg bare)
  cases a
  · have right : G.work s t (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z = (((G.walk s (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z).1.1,
        stored (coreR s t (o.q.new, o.me.party) (.inr (.inr (.lists l)))) run o G.T name p, t.h.notes), v', t.m, { t.b with gate := γ }) := by
      rw [plain rfl, fed_msg, out, Moves.own, Hop.via_map, go_map]; erw [a2]; rfl
    refine S.finish right lock core rfl rfl ?_ (.refl _) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => .inl rfl)
      (fun u => (bare u).elim) (fun u => ?_) ?_
    · simp only [mk, update_self, mark]; rfl
    · simp [mk] at u
    · rw [S.beyond, right]
      refine deals rfl rfl ⟨fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩ <;> simp only [mk, update_self]
      exacts [(D.held _).trans (by simpa using bare), empty]
  obtain ⟨y, run', added⟩ := (D.adds _ run _ trail d rfl (.inl rfl)).resolve_left (by simp [mark])
  obtain ⟨-, j, n', u, u1, u2, u3⟩ := D.runs d y run'
  have q : y.q = o.q := u3.symm.trans (S.sane.one _ _ _ _ d u u1 _ trail u2 rfl).1
  have f := deal_keep (G := G) t.m { t.b with gate := γ } (name := name) run' ⟨mem_sdiff.2 ⟨added, by
    rw [q]; exact fun c => S.free.2 (S.rel.low.fallen _ ▸ c)⟩, by rw [q]; exact fun c => bare (D.held _ ▸ c)⟩
  rw [q] at f
  have step := Wide.Step.stored G.P (m := t.m) (.keep d o.me.party name) (some (o.q.new, o.me.party)) fun _ c => by cases c; exact empty
  have right : G.work s t (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z = (((G.walk s (o.q.new, o.me.party) run (.inr (.inr (.lists l))) z).1.1,
      stored (coreR s t (o.q.new, o.me.party) (.inr (.inr (.lists l)))) run o G.T name p, t.h.notes), v',
      (G.deal t.m { t.b with gate := γ } (.keep d o.me.party name)).2) := by
    rw [lean' rfl, out]
    simp only [lean, show (coreR s t (o.q.new, o.me.party) (.inr (.inr (.lists l)))).runs run = _ from e, go_bind]
    erw [a2]; rfl
  rw [f] at right
  have hold := lock.hold
  refine S.finish right ⟨lock.logs, hold.same, { hold.tie with }, { hold.low with good := hold.low.good.step step }, hold.tidy, hold.calm,
      hold.honest⟩ core rfl rfl ?_ (S.rel.low.good.grows step) rfl rfl rfl rfl (fun _ => rfl) (fun j c => update_of_ne (c.elim id fun c q => ?_) ..)
    (fun _ _ => .inl rfl) (fun u => (bare u).elim) (fun _ p c => ?_) ?_
  · simp only [mk, update_self, mark, if_true]; rfl
  · subst q; exact (Nat.not_lt_zero _ (c ▸ admits.2.2 : o.q.old < 0)).elim
  · cases c
    refine ⟨⟨_, rfl⟩, nofun, nofun, nofun, fun B c u => ?_, nofun, nofun, nofun, nofun, nofun⟩
    obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 u
    have := S.rel.low.good.slots.holds u
    rw [c] at this
    exact nomatch empty.symm.trans this
  · rw [S.beyond, right]
    refine deals rfl rfl ⟨fun _ c => ⟨update_of_ne c .., update_of_ne c ..⟩, ?_, ?_⟩ <;> simp only [mk, update_self]
    exacts [update_self .., update_self ..]
end World
end Graupel.Reshare.Moves.Mirror
