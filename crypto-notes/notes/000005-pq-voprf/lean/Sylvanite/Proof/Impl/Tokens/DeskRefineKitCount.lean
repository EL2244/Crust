import Sylvanite.Proof.Impl.Tokens.DeskRefineKitForget
import Sylvanite.Proof.Impl.Tokens.DeskRefineKitRest
import Sylvanite.Proof.Impl.Tokens.AsksTwinSim
import Sylvanite.Proof.Impl.Tokens.AsksTwinStep
/-! Steps of the holder of the lease that write no record but the count. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

/-- The clause of `Records` on the count. -/
def CountOk (Z : Ctx S Λ) (t cells : ℕ) (dir cnt : Bytes) : Prop :=
  (Rec.readTimes cnt).isSome ∧ cnt.length ≤ 8194 ∧ (∀ x ∈ times cnt, x / Z.P ≤ era Z.P t) ∧
    (∀ m, counted Z m cnt ≤ cells) ∧ counted Z (era Z.P t) cnt ≤ marks Z t dir

/-- Sessions were started or finished on both sides alike. -/
structure Sessions (σ σ₂ : Ind.Notes) (σ' σ₂' : Counts) (c c₂ c' c₂' : Bl S Z.X) : Prop where
  left : σ₂.time = σ.time ∧ σ₂.users = σ.users ∧ σ₂.chosen = σ.chosen
  right : σ₂'.users = σ'.users ∧ σ₂'.starts = σ₂.starts
  core : c₂.keys = c.keys ∧ c₂'.keys = c'.keys ∧ c₂.sessions = c₂'.sessions ∧ c₂.rejected = c₂'.rejected

theorem Knit.sessions {N w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) : Sessions σ σ σ' σ' c c c' c' :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, K.glob.counts.2.2⟩, rfl, rfl, K.glob.core.1, K.glob.core.2.1⟩

theorem Knit.held {N N' w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) {h j cm cl cnt st σ₂ σ₂' c₂ c₂' z' p' todo last fault b}
    (hN : N ≤ N') (hj : s.jobs h = some j) (hc : s.clients j.owner = some cm) (hk : w.clerks h = some cl)
    (ph : j.phase ∈ [Phase.fetch, .count, .raise, .post, .barred, .tally, .refund]) (lv : Live w.now.1 j)
    (ss : Sessions σ σ₂ σ' σ₂' c c₂ c' c₂')
    (seats : ∀ i, i / 3 ≠ h → st true i = (a cl.owner).seats true i)
    (ct : CountOk Z w.now.1 cm.1.cells.length (a cl.owner).dir cnt)
    (next : p' ≠ .idle → j.phase.ctorIdx ≤ p'.ctorIdx ∧
      last = (if p' = .raise then min (cl.began + 3600) (z'.asked + cm.2.lead + 300) else cl.began + 3600) ∧
      (z'.key = (zs h).key ∧ z'.url = (zs h).url) ∧ (Within' p' .marks .raise → z'.opened = []) ∧
      (p' = .release → (∀ n, passed n todo = some z'.result) ∧ z'.result.ends) ∧
      (p' ≠ .release → ∃ y, (st true (3 * h + cl.shelf)).busy = some y ∧ y.began.val = cl.began ∧ todo = y.todo ∧
        (Within' p' .marks .raise → y.drawn = false ∧ y.opened = []) ∧
        Doing Z (env Z (w, (a, σ), c)) (cfgV (completed cm.1)) cl.began { a cl.owner with count := cnt, seats := st }
          { j with phase := p' } z' y)) :
    Knit Z N' (w.set h { cl with todo, last, stage := stageOf p', dead := false },
        (Function.update a cl.owner { a cl.owner with count := cnt, seats := st }, σ₂), c₂)
      ((s.effect Z.P Z.k h j cm fault b p', σ₂', Function.update zs h z'), c₂') := by
  obtain ⟨cl', e, o, hu, -, -, rc, mm, t⟩ := K.job hj hc
  cases hk.symm.trans e
  dsimp only at hu rc mm t
  rw [← o] at hu rc mm t
  have ni : j.phase ≠ .idle := by intro x; rw [x] at ph; revert ph; decide
  have bz := t.busy ni
  have f : j.phase.writes = none ∧ j.phase.reads = none ∧ opOf j.phase = some 1#u8 ∧ Within' j.phase .fetch .refund ∧
      ∀ m n, Mem.write Z.P m j w.now.1 n = m := by
    unfold Mem.write
    generalize j.phase = p at ph
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ph
    rcases ph with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, by decide, fun _ _ => rfl⟩
  obtain ⟨fw, fr, fo, ⟨f₁, f₂⟩, fm⟩ := f
  have op : j.op = 1#u8 := Option.some.inj (bz.op.symm.trans fo)
  have hd : Holding j := ⟨le_trans (by decide) f₁, f₂.trans (by decide)⟩
  have g := K.glob
  have ev : env Z (w.set h { cl with todo, last, stage := stageOf p', dead := false },
      (Function.update a cl.owner { a cl.owner with count := cnt, seats := st }, σ₂), c₂) = env Z (w, (a, σ), c) := by
    simp only [env, Hall.set, ss.core.1]
  have ot {i x} (n : i ≠ h) (p : s.jobs i = some x) (q : x.owner = cl.owner) : ¬ (Holding x ∧ Live w.now.1 x) :=
    fun y => n (K.one i h x j p hj (q.trans o) y.1 hd y.2 lv)
  have tn : s.now.1 = w.now.1 := congrArg Prod.fst g.now.1
  refine K.move (m' := cm.2) (j' := { j with phase := p' }) (·.fresh) hN hk rfl hu
    ⟨⟨g.now.1, ss.left.1.trans g.now.2.1, g.now.2.2⟩, g.keys,
      ⟨ss.left.2.1.trans g.counts.1, ss.right.1.trans g.counts.2.1, ss.right.2⟩, ss.left.2.2 ▸ g.chosen,
      ⟨ss.core.2.2.1, ss.core.2.2.2, fun r => by rw [ss.core.1, ss.core.2.1]; exact g.core.2.2 r⟩, g.selects, g.newest⟩
    (ev ▸ .refl _) rfl (fun i n => ⟨rfl, Function.update_of_ne n .., by simp only [Ideal.effect, ← o, Function.update_of_ne n]⟩)
    ⟨rfl, by simp⟩ rfl rfl ?_ (fun i n => Function.update_of_ne n ..) (by simpa using seats) ?_ ⟨?_, ?_⟩ ?_ (fun _ _ => rfl)
    (fun i x n p q => ?_) fun _ _ i x n p q => ot n p q
  · simp [Ideal.effect, fw, fr]
  · rw [ev]; simp only [Function.update_self]
    exact ⟨rc.dir, ct, rc.key, rc.lease, fun x => (rc.version x).trans hN, rc.tokens, rc.few⟩
  · simp only [Ideal.effect, ← o, Function.update_self, tn, fm, ite_self]
  · simp only [Function.update_self]; exact mm
  · rw [ev]; simp only [Function.update_self]
    have oc : cl.op = 1#u8 := t.same.2.1 ▸ op
    have us : j.used = true := by
      by_contra x; exact ni ((t.once (by rw [oc]; decide)).2 (by simpa using x)).1
    refine ⟨⟨t.same.1, t.same.2.1, t.same.2.2.1, t.same.2.2.2.1, rfl⟩, rfl, t.shelf, ⟨fun _ x => ?_, fun x => ?_⟩,
      fun x => by rw [oc] at x; exact absurd x (by decide), fun x => ⟨(t.once x).1, fun y => by simp [us] at y⟩, fun x => ?_⟩
    · obtain ⟨n₁, -⟩ := next x
      have up : p'.ctorIdx ≤ Phase.release.ctorIdx := by cases p' <;> decide
      exact iff_of_true ((t.holds.1 oc ni).2 hd) ⟨hd.1.trans n₁, up⟩
    · simp [oc, us] at x
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := next x
    have lo : Phase.fetch.ctorIdx ≤ p'.ctorIdx := f₁.trans n₁
    refine ⟨?_, bz.began, bz.shelf, by simp only [n₂, life, op, if_true], bz.cell, bz.shown, bz.due, fun y => ?_, fun y => ?_, n₄,
      fun y => ?_, fun _ v => bz.lease hd v, fun y v => bz.bar ⟨le_trans (by decide) f₁, n₁.trans y.2⟩ v, n₅, n₆⟩
    · dsimp only; rw [op]; revert lo; cases p' <;> decide
    · rw [n₃.1, n₃.2]; exact bz.key ⟨le_trans (by decide) f₁, n₁.trans y.2⟩
    · exact absurd (lo.trans y.2) (by decide)
    · dsimp only at y; rw [y] at lo; exact absurd lo (by decide)
  · simp only [Function.update_self]
    exact ⟨rfl, .inl ⟨rfl, rfl⟩, .inr (ot n p q), .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

theorem put_other {α} (f : Bool → ℕ → α) {h s i} (y) (hs : s < 3) (n : i / 3 ≠ h) : put f true (3 * h + s) y true i = f true i := by
  simp only [put, Function.update_self]; exact Function.update_of_ne (by omega) ..

theorem marks_le {e N c lead u a} (r : Records Z e N c lead u a) : marks Z e.t a.dir ≤ c.cells.length := by
  rcases r.dir.2.2.1 with x | x
  · simp [marks, x]
  · exact x ▸ List.count_le_length

end Sylvanite.Tok.Desk
