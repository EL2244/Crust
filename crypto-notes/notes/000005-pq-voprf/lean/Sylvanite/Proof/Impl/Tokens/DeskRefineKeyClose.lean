import Sylvanite.Proof.Impl.Tokens.DeskRefineKitKey
/-! The relation after a step on the key. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

private theorem put_same {α} (f : Bool → ℕ → α) (a i y) : put f a i y a i = y := by simp [put]
private theorem put_ne {α} (f : Bool → ℕ → α) {a i j} (y) (h : j ≠ i) : put f a i y a j = f a j := by
  simp [put, Function.update_of_ne h]

open _root_.Classical in
/-- The note of the stored key. -/
noncomputable def noted' (w : Hall Λ) (cl : Clerk) (a : Whole) (pos : Pos) (fault : Option Bool) : Hall Λ :=
  match pos, cl.todo with
  | .keySwap _ e, .Swap _ old _ => if a.key = vV old ∧ fault ≠ some false then w.store cl.owner { w.users cl.owner with key := e.key } else w
  | _, _ => w

theorem give_gives {w : Hall Λ} {h cl ev fault broken now s σ c act a' σ' c' b}
    (hb : ((s cl.owner).seats true (3 * h + cl.shelf)).busy = some b) (nl : ∀ p o n, b.pos ≠ .list p o n)
    (run : Runs' Z cl.owner (3 * h + cl.shelf) broken now 17 s σ c ev fault act a' σ' c') :
    let cl' := cl.plan act ((a'.seats true (3 * h + cl.shelf)).busy.any (·.drawn)) now.val
    Gives Z.H (flat Z.under (give Z.P w h cl ev fault broken now) ((s, σ), c))
      ((cl'.emit now, (noted' w cl (s cl.owner) b.pos fault).set h { cl' with dead := (cl'.emit now).isNone }),
        (Function.update s cl.owner a', σ'), c') := by
  unfold give
  simp only [Ind.flat_bind, under_whole, pure_bind]
  refine gives_bind (by simpa only [Runs', Ind.flat_bind] using run) ?_
  simp only [under_whole, pure_bind, hb, Function.update_self, Option.map_some, Option.elim_some, Option.bind_some, Ind.flat_pure']
  unfold noted'
  generalize b.pos = p at nl
  cases p <;> first | exact (nl _ _ _ rfl).elim | skip
  case keySwap => cases cl.todo <;> first | rfl | (dsimp only; congr)
  all_goals rfl

theorem effect_plain {s : Ideal Λ} {h j c f b p'} (r : j.phase.reads = none) (w : j.phase.writes = none) :
    (s.effect Z.P Z.k h j c f b p').jobs = Function.update (fun i => (s.jobs i).map fun j => { j with fresh := j.fresh }) h
      (some { j with phase := p' }) := by
  simp [Ideal.effect, r, w]

/-- From the phases on the key to a later one. -/
theorem Tab'.onward {e e' c lead u u' a a' h cl cl' j z z' p'} (t : Tab' Z e c lead u a h cl j z) (l : e.Le e')
    (hp : Within' j.phase .key .keep) (hp' : p' = .fetch ∨ p' = .keep ∨ p' = .count ∨ p' = .release)
    (lb : u'.lease = u.lease ∧ u'.bar = u.bar)
    (ec : cl' = { cl with todo := cl'.todo, last := cl.began + 3600, stage := stageOf p', dead := false })
    (ez : z' = { z with result := z'.result })
    (rel : p' = .release → (∀ n, passed n cl'.todo = some z'.result) ∧ z'.result.ends)
    (go : p' ≠ .release → ∃ b, (a'.seats true (3 * h + cl.shelf)).busy = some b ∧ b.began.val = cl.began ∧ cl'.todo = b.todo ∧
      (b.drawn = false ∧ b.opened = []) ∧ Doing Z e' (cfgV (completed c)) cl.began a' { j with phase := p' } z' b) :
    Tab' Z e' c lead u' a' h cl' { j with phase := p' } z' := by
  have ni : j.phase ≠ .idle := fun x => by rw [x] at hp; revert hp; decide
  have b := t.busy ni
  have o : j.op = 1#u8 := by
    have := b.op; generalize j.phase = p at hp this
    cases p <;> first | exact (Option.some.inj this).symm | exact absurd hp (by decide)
  have oc : cl.op = 1#u8 := t.same.2.1 ▸ o
  have hj : Holding j := ⟨le_trans (by decide) hp.1, hp.2.trans (by decide)⟩
  have hj' : Holding { j with phase := p' } := by rcases hp' with rfl | rfl | rfl | rfl <;> (unfold Holding; dsimp only; decide)
  have us : j.used = true := by
    by_contra x; exact ni ((t.once (by rw [oc]; decide)).2 (by simpa using x)).1
  have lv : Live e'.t { j with phase := p' } → Live e.t j := fun v => l.t ▸ v
  rw [ec, ez]
  refine ⟨⟨t.same.1, t.same.2.1, t.same.2.2.1, t.same.2.2.2.1, rfl⟩, rfl, t.shelf,
    ⟨fun _ _ => iff_of_true ((t.holds.1 oc ni).2 hj) hj', fun x => x.elim (· oc |>.elim) fun y => by simp [us] at y⟩,
    fun x => by rw [oc] at x; exact absurd x (by decide), fun x => ⟨(t.once x).1, fun y => by simp [us] at y⟩, fun _ => ?_⟩
  refine ⟨by rcases hp' with rfl | rfl | rfl | rfl <;> exact congrArg some o.symm, l.t ▸ b.began, b.shelf,
    by rcases hp' with rfl | rfl | rfl | rfl <;> simp [life, o], b.cell, b.shown, b.due, fun _ => ?_, fun y => ?_,
    fun _ => b.none ⟨le_trans (by decide) hp.1, hp.2.trans (by decide)⟩, fun y => ?_, fun _ v => lb.1 ▸ b.lease hj (lv v),
    fun _ v => lb.2 ▸ b.bar ⟨le_trans (by decide) hp.1, hp.2.trans (by decide)⟩ (lv v), rel, fun y => ?_⟩
  · obtain ⟨p, q⟩ := b.key ⟨le_trans (by decide) hp.1, hp.2.trans (by decide)⟩
    exact ⟨p, fun k hk => let ⟨x, y, v⟩ := q k hk; ⟨x, y, l.issued _ _ v⟩⟩
  · rcases hp' with rfl | rfl | rfl | rfl <;> exact absurd y (by dsimp only; decide)
  · rcases hp' with rfl | rfl | rfl | rfl <;> cases y
  · obtain ⟨x, p, q, r, v, d⟩ := go y
    exact ⟨x, p, q, r, fun _ => v, ez ▸ d⟩

/-- A step on the key: the record 1, its note and the object change. -/
theorem Knit.keyed {N w s σ cc t τ zs cc'} (K : Knit Z N (w, (s, σ), cc) ((t, τ, zs), cc')) {h j c cl f b p' κ y seat σ₂ cc₂ τ₂ cc₂' cl' z'}
    (hj : t.jobs h = some j) (hc : t.clients j.owner = some c) (hcl : w.clerks h = some cl)
    (hp : Within' j.phase .key .keep) (hp' : p' = .fetch ∨ p' = .keep ∨ p' = .count ∨ p' = .release) (v : Live w.now.1 j)
    {w₁ : Hall Λ} (hw : w₁ = w.store j.owner { w.users j.owner with key := κ })
    (g : σ₂.time = σ.time ∧ σ₂.users = σ.users ∧ τ₂.users = τ.users ∧ τ₂.starts = σ₂.starts ∧ σ₂.chosen = σ.chosen)
    (g' : (cc₂.sessions = cc₂'.sessions ∧ cc₂.rejected = cc₂'.rejected ∧ ∀ r, cc₂.keys.lookup r = cc₂'.keys.lookup r) ∧
      ∀ r, (cc.keys.lookup r).isSome → (cc₂.keys.lookup r).isSome)
    (key : κ = (w.users j.owner).key ∧ y = (s j.owner).key ∧ (j.phase = .keep → f = some false) ∨
      j.phase = .keep ∧ f ≠ some false ∧ ∃ ref, κ = some ref ∧ w.newest = some ref ∧ (∃ m, w.issued m = some ref) ∧
        (cc.keys.lookup ref).isSome ∧ Stored Z (cfgV (completed c.1)).sealed (s j.owner).no ref y)
    (ec : cl' = { cl with todo := cl'.todo, last := cl.began + 3600, stage := stageOf p', dead := false })
    (ez : z' = { zs h with result := z'.result })
    (rel : p' = .release → (∀ n, passed n cl'.todo = some z'.result) ∧ z'.result.ends)
    (go : p' ≠ .release → ∃ b, seat.busy = some b ∧ b.began.val = cl.began ∧ cl'.todo = b.todo ∧ (b.drawn = false ∧ b.opened = []) ∧
      Doing Z ⟨w.now.1, w.issued, fun r => (cc₂.keys.lookup r).isSome⟩ (cfgV (completed c.1)) cl.began
        { s j.owner with key := y, seats := put (s j.owner).seats true (3 * h + cl.shelf) seat } { j with phase := p' } z' b) :
    Knit Z (N + 18) (w₁.set h cl', (Function.update s j.owner { s j.owner with
      key := y, seats := put (s j.owner).seats true (3 * h + cl.shelf) seat }, σ₂), cc₂)
      ((t.effect Z.P Z.k h j c f b p', τ₂, Function.update zs h z'), cc₂') := by
  obtain ⟨cl₀, e₀, ow, hu, ha, st, rc, me, tb⟩ := K.job hj hc
  cases hcl.symm.trans e₀
  subst hw
  have hj₀ : Holding j := ⟨le_trans (by decide) hp.1, hp.2.trans (by decide)⟩
  have rw' : j.phase.reads = none ∧ j.phase.writes = none ∧ j.phase.swaps = false := by
    generalize j.phase = p at hp; cases p <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd hp (by decide)
  have G := K.glob
  have le : (env Z (w, (s, σ), cc)).Le ⟨w.now.1, w.issued, fun r => (cc₂.keys.lookup r).isSome⟩ :=
    ⟨rfl, fun _ _ x => x, g'.2⟩
  refine K.move (n := j.owner) (h := h) (cl' := cl') (j' := { j with phase := p' }) (fun j => j.fresh) (Nat.le_add_right ..) hcl ow hu
    ⟨⟨G.now.1, g.1.trans G.now.2.1, G.now.2.2⟩, G.keys, ⟨g.2.1.trans G.counts.1, g.2.2.1.trans G.counts.2.1, g.2.2.2.1⟩, g.2.2.2.2 ▸ G.chosen,
      g'.1, G.selects, G.newest⟩ le rfl
    (fun i n => by simp [Hall.set, Hall.store, Ideal.effect, Function.update_of_ne n]) (by simp [Hall.set, Hall.store]) rfl
    (by rw [ec]; exact ow) (effect_plain rw'.1 rw'.2.1) (fun i n => Function.update_of_ne n ..)
    (fun i n => by
      simp only [Function.update_self]
      exact Desk.put_ne _ _ fun x => n (by have := tb.shelf; omega)) ?_ ⟨Function.update_self .., ?_⟩ ?_ (fun _ _ => rfl) (fun i j' n q o => ?_)
    fun _ _ i j' n q o x => n (K.one i h j' j q hj o x.1 hj₀ x.2 v)
  · have m := rc.more le (Nat.le_add_right N 18)
    simp only [Hall.set, Hall.store, Function.update_self]
    refine ⟨m.dir, m.count, ?_, m.lease, m.version, m.tokens, m.few⟩
    rcases key with ⟨rfl, rfl, -⟩ | ⟨-, -, ref, rfl, -, a₁, a₃, a₄⟩
    · exact m.key
    · exact ⟨nofun, by rintro _ ⟨⟩; exact ⟨a₁, le.held _ a₃, a₄⟩⟩
  · simp only [Hall.set, Hall.store, Function.update_self, rw'.2.2]
    rcases key with ⟨rfl, rfl, a⟩ | ⟨a, b, ref, rfl, n, -⟩
    · refine Eq.trans ?_ me
      split
      · unfold Mem.write
        generalize j.phase = p at hp a
        rename_i q
        cases p <;> first | rfl | exact absurd hp (by decide) | exact (q.1 (a rfl)).elim
      · rfl
    · rw [if_pos ⟨b, by simp⟩, me]
      simp [Mem.write, a, Shelf.mem, n]
  · simp only [Hall.set, Hall.store, Function.update_self]
    exact tb.onward le hp hp' ⟨rfl, rfl⟩ ec ez rel fun x => by dsimp only; rw [Desk.put_same]; exact go x
  · simp only [Hall.set, Hall.store, Function.update_self]
    exact ⟨rfl, .inl ⟨rfl, rfl⟩, .inr fun x => n (K.one i h j' j q hj o x.1 hj₀ x.2 v), .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

end Sylvanite.Tok.Desk
