import Sylvanite.Proof.Impl.Tokens.DeskRefineKeyClose
/-! A step on the key, as runs with one outcome on both sides. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

/-- The ways in which such a step ends: the action, what shows, the next phase and the result. -/
inductive Ends' (left : ℕ) (z : Note) : Action → Out → Phase → Note → Prop
  | fail (e) : Ends' left z (.Fail e) (.put 4) .release { z with result := .fail (errV e) }
  | count : Ends' left z (.Read 3#u8) (.read 3) .count z
  | get (u n) : Ends' left z (.Get u n) (.get (vV u) n.val left) .fetch z
  | swap (u v) : Ends' left z (.Swap 1#u8 u v) (.swap 1) .keep z

structure Opened (Z : Ctx S Λ) (N : ℕ) (w : Hall Λ) (s : ℕ → Whole) (σ : Ind.Notes) (t : Ideal Λ) (z : Note) (cc : Bl S Z.X)
    (h : ℕ) (r : Reply) (j : Job) (c : accept.Config × Mem) (cl : Clerk) (b : Busy) (k : Entry) (now : U64) : Prop where
  own : cl.owner = j.owner
  cfg : (s j.owner).cfg = some (c.1, c.2.lead.val)
  set : Settings Z c.1 c.2.lead
  recs : Records Z ⟨w.now.1, w.issued, fun r => (cc.keys.lookup r).isSome⟩ N c.1 c.2.lead (w.users j.owner) (s j.owner)
  kept : c.2.kept = true ↔ (w.users j.owner).key = some k.key
  busy : ((s j.owner).seats true (3 * h + cl.shelf)).busy = some b
  began : b.began.val = cl.began
  todo : cl.todo = b.todo
  new : b.drawn = false ∧ b.opened = []
  doing : Doing Z ⟨w.now.1, w.issued, fun r => (cc.keys.lookup r).isSome⟩ (cfgV (completed c.1)) cl.began (s j.owner) j z b
  key : z.key = some k ∧ L.entryOk k = true ∧ k.kind = Z.k.value ∧ w.issued (cl.began / Z.P + 1) = some k.key
  newest : w.newest = some k.key
  live : Live w.now.1 j
  reads : Ind.Reads 300 σ.time c.2.lead.val now

theorem keyed_open {N w s σ cc t τ zs cc' h r j c} (K : Knit Z N (w, (s, σ), cc) ((t, τ, zs), cc'))
    (hj : t.jobs h = some j) (hc : t.clients j.owner = some c) (hp : Within' j.phase .key .keep) (g : r.jitter ≤ 300)
    (tm : w.now.1 + r.jitter ≤ j.began + life j.op) : ∃ cl b k now, Opened Z N w s σ t (zs h) cc h r j c cl b k now ∧
    ∀ {act y seat σ₂ cc₂ o p' z' τ₂ cc₂' κ},
      Runs' Z j.owner (3 * h + cl.shelf) r.broken now 17 s σ cc r.ev (if b.todo matches .Read _ | .Swap .. then r.fault else none) act
        (seatIn { s j.owner with key := y } (3 * h + cl.shelf) seat) σ₂ cc₂ →
      Gives Z.H (flat (core Z.X false Z.r) (refill (M := rom Q R) (Leak := Leak) Z.k Z.short c.1 j.cell j.began (w.now.1 + r.jitter) r
        (bit Z.P c.2 j w.now.1 r.jitter) (zs h) τ j.phase) cc') ((o, p', z', τ₂), cc₂') →
      Ends' (j.began + 3600 - (w.now.1 + r.jitter)) (zs h) act o p' z' → j.phase.ctorIdx < p'.ctorIdx →
      noted' w cl (s j.owner) b.pos (if b.todo matches .Read _ | .Swap .. then r.fault else none) =
        w.store j.owner { w.users j.owner with key := κ } →
      (σ₂.time = σ.time ∧ σ₂.users = σ.users ∧ τ₂.users = τ.users ∧ τ₂.starts = σ₂.starts ∧ σ₂.chosen = σ.chosen) →
      ((cc₂.sessions = cc₂'.sessions ∧ cc₂.rejected = cc₂'.rejected ∧ ∀ r, cc₂.keys.lookup r = cc₂'.keys.lookup r) ∧
        ∀ r, (cc.keys.lookup r).isSome → (cc₂.keys.lookup r).isSome) →
      (κ = (w.users j.owner).key ∧ y = (s j.owner).key ∧ (j.phase = .keep → r.fault = some false) ∨
        j.phase = .keep ∧ r.fault ≠ some false ∧ κ = some k.key ∧
          (cc.keys.lookup k.key).isSome ∧ Stored Z (cfgV (completed c.1)).sealed (s j.owner).no k.key y) →
      (p' ≠ .release → ∃ b', seat.busy = some b' ∧ b'.began = b.began ∧ act = b'.todo ∧ (b'.drawn = false ∧ b'.opened = []) ∧
        Doing Z ⟨w.now.1, w.issued, fun r => (cc₂.keys.lookup r).isSome⟩ (cfgV (completed c.1)) cl.began
          (seatIn { s j.owner with key := y } (3 * h + cl.shelf) seat) { j with phase := p' } z' b') →
      Tied Z (.go h r) N (w, (s, σ), cc) ((t, τ, zs), cc') := by
  obtain ⟨cl, hcl, ow, hu, ha, st, rc, me, tb⟩ := K.job hj hc
  have ni : j.phase ≠ .idle := fun x => by rw [x] at hp; revert hp; decide
  have B := tb.busy ni
  have op : opOf j.phase = some 1#u8 ∧ stageOf j.phase = .pass ∧ j.phase ≠ .release ∧ j.phase ≠ .raise ∧ j.phase ≠ .list := by
    generalize j.phase = p at hp; cases p <;> first | decide | exact absurd hp (by decide)
  have o : j.op = 1#u8 := Option.some.inj (B.op.symm.trans op.1)
  have oc : cl.op = 1#u8 := tb.same.2.1 ▸ o
  have hj₀ : Holding j := ⟨le_trans (by decide) hp.1, hp.2.trans (by decide)⟩
  obtain ⟨b, hb, bg, td, nw, dg⟩ := B.doing op.2.2.1
  have G := K.glob
  have lv : Live w.now.1 j := le_trans (Nat.le_add_right ..) tm
  have : ∃ k, (zs h).key = some k := by
    unfold Doing at dg; generalize j.phase = p at hp dg
    cases p <;> first | exact dg.imp fun _ x => x.1 | exact absurd hp (by decide)
  obtain ⟨k, hk⟩ := this
  obtain ⟨k₁, k₂, k₃⟩ := (B.key ⟨le_trans (by decide) hp.1, hp.2.trans (by decide)⟩).2 k hk
  have top : w.newest = some k.key := G.top (by rw [show era Z.P w.now.1 = _ from B.era_eq o lv]; exact k₃)
  have nv : (reading w.now.1 c.2.lead r.jitter).val = w.now.1 + c.2.lead + r.jitter :=
    reading_val (by have := G.now.2.2.1; have := c.2.lead.isLt; dsimp only at *; omega)
  refine ⟨cl, b, k, reading w.now.1 c.2.lead r.jitter, ⟨ow, ha, st, rc, ?_, hb, bg, td,
    nw ⟨le_trans (by decide) hp.1, hp.2.trans (by decide)⟩, dg, ⟨hk, k₁, k₂, k₃⟩, top, lv, ?_⟩, ?_⟩
  · rw [me]; simp only [Shelf.mem, top, decide_eq_true_eq]
    exact ⟨fun x => x.2, fun x => ⟨by simp [x], x⟩⟩
  · rw [Ind.Reads, nv, show σ.time = w.now.1 from G.now.2.1]; omega
  intro act y seat σ₂ cc₂ out p' z' τ₂ cc₂' κ run sim en lt gh g₁ g₂ ky go
  have la : cl.last = cl.began + 3600 := by have := B.last; simpa [op.2.2.2.1, life, o] using this
  have bg' := B.began.1
  simp only [life, o, if_true] at tm
  have stg : cl.stage = .pass := tb.stage.trans op.2.1
  have tn : t.now = w.now := G.now.1
  unfold Tied
  rw [left_go hcl (ow ▸ hu) (by simp [stg, g]), right_refill hj hc op.1 o g (fun x => (op.2.2.2.2 x).elim)
    (by simp only [life, o, if_true, tn]; exact tm)]
  have nl : ∀ p o n, b.pos ≠ .list p o n := by
    unfold Doing at dg; generalize j.phase = p at hp dg
    cases p <;> first | exact absurd hp (by decide) | skip
    · obtain ⟨_, -, ⟨e, -⟩, -⟩ := dg; rw [e]; nofun
    · obtain ⟨_, -, _, ⟨e, -⟩, -⟩ := dg; rw [e]; nofun
    · obtain ⟨_, -, _, _, ⟨e, -⟩, -⟩ := dg; rw [e]; nofun
  have gv := give_gives (Z := Z) (w := w) (ow ▸ hb) nl (ow ▸ run)
  simp only [answer, stg, td, if_neg (show ¬ cl.last < (reading w.now.1 c.2.lead r.jitter).val by omega)]
  refine lf_gives (gives_map _ gv) (gives_map _ (tn ▸ sim)) ?_
  have hd : cl.holds = true := (tb.holds.1 oc ni).2 hj₀
  have nx (x : Prop) : j.phase.Next p' x := by
    refine .inr ⟨lt, fun _ => lt_of_lt_of_le (by decide) hp.1, ?_⟩
    rintro (⟨a, -⟩ | rfl | rfl)
    · exact absurd (hp.1.trans a) (by decide)
    all_goals cases en
  simp only [if_pos (nx _), if_neg op.2.2.2.2, ow, gh]
  have em : ∀ d, (cl.plan act d (reading w.now.1 c.2.lead r.jitter).val).emit (reading w.now.1 c.2.lead r.jitter) = some out := by
    intro d; cases en <;> simp [Clerk.plan, Clerk.emit, hd, oc, counts, passed, nv]
    omega
  refine ⟨em _, ?_⟩
  rw [em, tn]
  refine K.keyed hj hc hcl hp (by cases en <;> simp) lv rfl g₁ g₂
    (ky.imp id fun ⟨a, b, d, f, i⟩ => ⟨a, b, _, d, top, ⟨_, k₃⟩, f, i⟩) ?_ (by cases en <;> rfl) (fun x => ?_) fun x => ?_
  · cases en <;> simp [Clerk.plan, hd, oc, counts, stageOf]
  · cases en <;> first | exact ⟨fun _ => rfl, rfl⟩ | cases x
  · obtain ⟨b', p₁, p₂, p₃, p₄, p₅⟩ := go x
    exact ⟨b', p₁, p₂ ▸ bg, p₃, p₄, p₅⟩

end Sylvanite.Tok.Desk
