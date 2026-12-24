import Sylvanite.Proof.Impl.Tokens.DeskRefineKitForget
import Sylvanite.Proof.Impl.Tokens.DeskRefineKitRest
/-! Steps of a refill after its request. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

/-- A step from the reply to the write of the wallet. Only that write changes a record. -/
theorem Knit.onward {N w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) {h j cm cl} (hj : s.jobs h = some j)
    (hc : s.clients j.owner = some cm) (hl : w.clerks h = some cl) (ph : Within' j.phase .post .add) (lv : Live w.now.1 j)
    {st seat c₂ c₂' cl' p' fault b} {z' : Note} (np : Within' p' .shelf .release) (ord : j.phase.ctorIdx < p'.ctorIdx)
    (core : c₂.keys = c.keys ∧ c₂'.keys = c'.keys ∧ c₂.sessions = c₂'.sessions ∧ c₂.rejected = c₂'.rejected)
    (ecl : cl' = { cl with todo := cl'.todo, stage := stageOf p', last := cl.began + 3600 }) (ez : z'.key = (zs h).key ∧ z'.url = (zs h).url)
    (hw : if j.phase = .add ∧ fault ≠ some false ∧ b = true then (∀ i, i ≠ j.shelf → st i = (a j.owner).stock i) ∧
        ((a j.owner).stock j.shelf).version < (st j.shelf).version ∧
        Records Z (env Z (w, (a, σ), c)) (N + 18) cm.1 cm.2.lead (w.users j.owner) { a j.owner with stock := st } ∧
        cm.2.write Z.P j w.now.1 (Z.k.outputs * (cfgV (completed cm.1)).count) =
          (w.users j.owner).mem Z.P { a j.owner with stock := st } w.newest w.now.1 (cm.1, cm.2.lead)
      else st = (a j.owner).stock)
    (rel : p' = .release → (∀ n, passed n cl'.todo = some z'.result) ∧ z'.result.ends)
    (doing : p' ≠ .release → ∃ x, seat.busy = some x ∧ x.began.val = cl.began ∧ cl'.todo = x.todo ∧
      Doing Z (env Z (w, (a, σ), c)) (cfgV (completed cm.1)) cl.began { a j.owner with stock := st }
        { j with phase := p', fresh := fun r => j.fresh r ∨ j.phase.reads = some r } z' x) :
    Knit Z (N + 18) (w.set h cl', (Function.update a j.owner
        { a j.owner with stock := st, seats := put (a j.owner).seats true (3 * h + cl.shelf) seat }, σ), c₂)
      ((s.effect Z.P Z.k h j cm fault b p', σ', Function.update zs h z'), c₂') := by
  obtain ⟨cl₀, e₀, ow, hu, ha, set, rc, mm, t⟩ := K.job hj hc
  cases hl.symm.trans e₀
  have ni : j.phase ≠ .idle := by intro e; rw [e] at ph; revert ph; decide
  have bz := t.busy ni
  have op : j.op = 1#u8 := by
    have := bz.op; generalize j.phase = p at ph this
    cases p <;> first | exact (Option.some.inj this).symm | (exfalso; revert ph; decide)
  have hd : Holding j := ⟨le_trans (by decide) ph.1, ph.2.trans (by decide)⟩
  have ev : env Z (w.set h cl', (Function.update a j.owner
      { a j.owner with stock := st, seats := put (a j.owner).seats true (3 * h + cl.shelf) seat }, σ), c₂) = env Z (w, (a, σ), c) := by
    simp only [env, Hall.set, core.1]
  have wr : ∀ r, (fault ≠ some false ∧ (j.phase.swaps → b = true)) ∧ j.phase.writes = some r ↔
      (j.phase = .add ∧ fault ≠ some false ∧ b = true) ∧ r = .wallet := fun r => by
    generalize j.phase = p at ph
    cases p <;> first | (exfalso; revert ph; decide) | simp [Phase.writes, Phase.swaps, eq_comm]
  have g := K.glob
  refine K.move (cl := cl) (cl' := cl') (c := cm.1) (lead := cm.2.lead) (n := j.owner) (fun x r => x.fresh r ∧
    ¬ ((fault ≠ some false ∧ (j.phase.swaps → b = true)) ∧ x.owner = j.owner ∧ j.phase.writes = some r ∧ (r = .wallet → x.shelf = j.shelf)))
    (by omega) hl ow hu ⟨g.now, g.keys, g.counts, g.chosen, ⟨core.2.2.1, core.2.2.2, core.1 ▸ core.2.1 ▸ g.core.2.2⟩, g.selects, g.newest⟩
    (ev ▸ .refl _) rfl (fun i n => ?_) ?_ rfl (ecl ▸ ow) rfl (fun i n => Function.update_of_ne n ..) (fun i n => ?_) ?_ ⟨Function.update_self .., ?_⟩ ?_
    (fun x n => funext fun r => by simp [n]) (fun i x n hx o => ?_) fun _ _ i x n hx o y => n (K.one i h x j hx hj o y.1 hd y.2 lv)
  · simp only [Hall.set, Ideal.effect, Function.update_of_ne n, and_self]
  · simp only [Hall.set, Function.update_self, and_self]
  · have := t.shelf
    simp only [Function.update_self, put]; exact Function.update_of_ne (by omega) ..
  · rw [ev]; simp only [Hall.set, Function.update_self]
    split at hw
    exacts [hw.2.2.1.seats _, hw ▸ (rc.more (.refl _) (by omega)).seats _]
  · simp only [Hall.set, Function.update_self, ← g.now.1]
    have e := g.now.1
    dsimp only at e mm
    rw [e]
    split at hw <;> rename_i y
    · rw [if_pos ⟨y.2.1, fun _ => y.2.2⟩]; exact hw.2.2.2
    · have : (if fault ≠ some false ∧ (j.phase.swaps → b = true) then cm.2.write Z.P j w.now.1 (Z.k.outputs * (cfgV (completed cm.1)).count)
          else cm.2) = cm.2 := by
        split <;> [skip; rfl]
        rename_i v
        unfold Mem.write
        generalize j.phase = p at ph y v
        cases p <;> first | (exfalso; revert ph; decide) | rfl | exact (y ⟨rfl, v.1, v.2 rfl⟩).elim
      rw [this, hw]; exact mm
  · rw [ev]; simp only [Hall.set, Function.update_self]
    have n1 : cl.op = 1#u8 := t.same.2.1 ▸ op
    have hh := (t.holds.1 n1 ni).2 hd
    have hd' : Within' p' .unbar .release := ⟨le_trans (by decide) np.1, np.2⟩
    have us : j.used = true := by
      by_contra u; exact ni ((t.once (by rw [n1]; decide)).2 (by simpa using u)).1
    have no (q : Phase) (x : q.ctorIdx < Phase.shelf.ctorIdx) : ¬ p'.ctorIdx ≤ q.ctorIdx := by have := np.1; omega
    rw [ecl]
    refine ⟨t.same, rfl, t.shelf, ⟨fun _ _ => ⟨fun _ => hd', fun _ => hh⟩, ?_⟩, fun o => ?_, fun o => ⟨(t.once o).1, fun u => ?_⟩, fun _ => ?_⟩
    · rintro (x | x); exacts [(x n1).elim, by simp [us] at x]
    · rw [n1] at o; cases o
    · simp [us] at u
    refine ⟨?_, bz.began, bz.shelf, ?_, bz.cell, bz.shown, bz.due, fun _ => ?_, fun y => (no .mark (by decide) y.2).elim,
      fun y => (no .raise (by decide) y.2).elim, fun y => (no .hold (by decide) (le_of_eq (congrArg _ y))).elim, fun _ v => bz.lease hd v,
      fun y v => ?_, rel, fun y => ?_⟩
    · rw [op]; cases p' <;> first | rfl | (exfalso; revert np; decide)
    · rw [if_neg fun y => no .raise (by decide) (le_of_eq (congrArg _ y))]; simp [life, op]
    · rw [ez.1, ez.2]; exact bz.key ⟨le_trans (by decide) ph.1, ph.2⟩
    · have lt : j.phase.ctorIdx < Phase.barred.ctorIdx := ord.trans_le y.2
      rw [← bz.bar ⟨le_trans (by decide) ph.1, lt.le⟩ v]
      generalize j.phase = p at ph lt
      cases p <;> first | (exfalso; revert ph lt; decide) | simp [Phase.reads]
    · obtain ⟨x, a₁, a₂, a₃, a₄⟩ := doing y
      exact ⟨x, by simpa [put] using a₁, a₂, a₃, fun y => (no .raise (by decide) y.2).elim, a₄⟩
  · simp only [Hall.set, Function.update_self]
    have f (r) (n : r ≠ Rec.wallet) : (decide (x.fresh r ∧ ¬ ((fault ≠ some false ∧ (j.phase.swaps → b = true)) ∧ x.owner = j.owner ∧
        j.phase.writes = some r ∧ (r = .wallet → x.shelf = j.shelf)))) = x.fresh r := by
      have : ¬ ((fault ≠ some false ∧ (j.phase.swaps → b = true)) ∧ x.owner = j.owner ∧
        j.phase.writes = some r ∧ (r = .wallet → x.shelf = j.shelf)) := fun y => n ((wr r).1 ⟨y.1, y.2.2.1⟩).2
      simp only [this, not_false_eq_true, and_true, Bool.decide_eq_true]
    refine ⟨rfl, .inl ⟨rfl, f _ nofun⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, f _ nofun⟩, .inl ⟨rfl, f _ nofun⟩, ?_⟩
    split at hw <;> rename_i y
    · by_cases e : x.shelf = j.shelf
      · have v := (wr .wallet).2 ⟨y, rfl⟩
        exact .inr ⟨decide_eq_false fun u => u.2 ⟨v.1, o, v.2, fun _ => e⟩, e ▸ hw.2.1⟩
      · exact .inl ⟨hw.1 _ e, by simp [e]⟩
    · refine .inl ⟨congrFun hw _, ?_⟩
      have : ¬ ((fault ≠ some false ∧ (j.phase.swaps → b = true)) ∧ x.owner = j.owner ∧
        j.phase.writes = some .wallet ∧ (Rec.wallet = .wallet → x.shelf = j.shelf)) := fun u => y ((wr _).1 ⟨u.1, u.2.2.1⟩).1
      exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left this))

end Sylvanite.Tok.Desk
