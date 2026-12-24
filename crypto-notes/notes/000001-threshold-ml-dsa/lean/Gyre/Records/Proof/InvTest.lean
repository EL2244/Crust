import Gyre.Records.Proof.Quiet
/-! # The test keeps the invariant -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {τ : Type} {z : Seeds p.N π} {ρ : Reader z τ} {enc : Text p π → Bytes}

/-- A header that an honest dealer signed is its own, and its wire to an honest member carries its key. -/
theorem Good.head {s : State p π} {t} (g : Good ρ enc s t) {sid i k} (hs : ρ.Signed t i (enc (.head sid k))) :
    ∃ y ∈ s.dealer sid i, y.2.own = some k ∧ ∀ l, ∀ w ∈ k.wires l, Carries ρ t sid i l (y.2.out l) w := by
  obtain ⟨⟨n, y⟩, h1, h2⟩ := g.signed i _ hs
  obtain ⟨-, a, rfl, b, c⟩ := State.dealer_iff.1 h1
  obtain ⟨M, hM, e⟩ := Option.map_eq_some_iff.1 c
  obtain ⟨-, k', d, f⟩ := (g.procs n y a).dealt M hM
  obtain rfl : k' = k := by simpa [show y.own = some k from h2, eq_comm] using d
  obtain rfl : sid = (y.job, M.1) := Prod.ext b.symm e.symm
  exact ⟨_, h1, h2, fun l => (f l).2⟩
/-- What the test does: the keys from honest dealers are theirs, and objections name corrupt dealers alone. -/
theorem test_runs {s : State p π} {t} (g : Good ρ enc s t) {n : ℕ} {x} (hx : s.procs[n]? = some x) {sid D h σ a r t'}
    (hs : sid.1 = x.job) (run : ρ.Runs (test enc x sid D h σ a) t r t') :
    (∀ i ∈ r.2.objected, i ∈ p.C) ∧
    (r.2.keys = x.keys ∨ ∀ i ∉ p.C, ∀ k ∈ r.2.keys i, ∃ y ∈ s.dealer sid i, k = y.2.out x.party) ∧
    (r.2.script = x.script ∧ (r.2.keys = x.keys ∨ r.2.halted) ∨ ∃ V ∈ r.2.script, ∀ i ∈ V.D, ((r.2.keys i).isSome ∨ i = x.party) ∧ (sid.2 i).isSome) ∧
    ∀ i m, ρ.Signed t' i m → ρ.Signed t i m ∨ ∃ j ∈ p.C, m = enc (.objection (x.job.record.keys x.party) j) := by
  have f := g.procs n x hx
  unfold test at run
  obtain ⟨sg, t₁, r1, run⟩ := run.bind
  have q1 := fun i m => (Quiet.each fun i => Quiet.elim (.pure _) fun _ => .signedBy ..).old r1 (i := i) (m := m)
  split at run
  · obtain ⟨rfl, rfl⟩ := run.pure
    exact ⟨f.objected, .inl rfl, .inl ⟨rfl, .inl rfl⟩, fun i m e => .inl (q1 i m e)⟩
  rename_i hsg
  obtain ⟨ok, t₂, r2, run⟩ := run.bind
  have q2 := fun i m => (Quiet.each fun i => Quiet.elim (.pure _) fun _ => (Quiet.ask _).map _).old r2 (i := i) (m := m)
  split at run
  · obtain ⟨rfl, rfl⟩ := run.pure
    exact ⟨f.objected, .inl rfl, .inl ⟨rfl, .inl rfl⟩, fun i m e => .inl (q1 i m (q2 i m e))⟩
  dsimp only at run
  replace run := Reader.Runs.ite run
  rcases run with ⟨-, run⟩ | ⟨hok, run⟩
  · obtain ⟨rfl, rfl⟩ := run.pure
    exact ⟨f.objected, .inl rfl, .inl ⟨rfl, .inl rfl⟩, fun i m e => .inl (q1 i m (q2 i m e))⟩
  have listed (i) (hi : i ∈ D) : (sid.2 i).isSome := by
    have := (not_not.1 hok).2.2.2 i
    split at this
    exacts [this.2.1, (this hi).elim]
  obtain ⟨ks, t₃, r3, run⟩ := run.bind
  have q3 := fun i m => (Quiet.each fun i => Quiet.elim (.pure _) fun _ => .unmask ..).old r3 (i := i) (m := m)
  have true (i) (hi : i ∉ p.C) (w) (hw : (h i).bind (·.wires x.party) = some w) :
      ∃ y ∈ s.dealer sid i, ks i = some (y.2.out x.party) := by
    obtain ⟨k, hk, hw'⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨u, u', l1, e1, l2⟩ := r1.each i
    rw [hk] at e1
    have : ρ.Signed u i (enc (.head sid k)) := e1.signedBy (by simpa using not_exists.1 hsg i) hi
    obtain ⟨y, a1, -, a3⟩ := g.head (q1 _ _ (l2.2 _ _ (e1.le.2 _ _ this)))
    obtain ⟨v, v', l3, e2, -⟩ := r3.each i
    simp only [hw] at e2
    exact ⟨y, a1, unmask_true f.honest (hs ▸ g.opens hx) (fun h => hi (f.objected i h)) ((a3 _ w hw').le (r1.le.trans (r2.le.trans l3))) e2⟩
  have none (i) (hw : (h i).bind (·.wires x.party) = none) : ks i = none := by
    obtain ⟨v, v', -, e2, -⟩ := r3.each i
    simp only [hw] at e2
    exact e2.pure.1
  have keys (i) (hi : i ∉ p.C) (k) (hk : k ∈ ks i) : ∃ y ∈ s.dealer sid i, k = y.2.out x.party := by
    cases hw : (h i).bind (·.wires x.party) with
    | none => simp [none i hw] at hk
    | some w => obtain ⟨y, a, b⟩ := true i hi w hw; exact ⟨y, a, by simpa [b, eq_comm] using hk⟩
  split at run
  · obtain ⟨o, t₄, r4, run⟩ := run.bind
    obtain ⟨rfl, rfl⟩ := run.pure
    have late (i) (hi : ks i = Option.none ∧ ∃ w ∈ (h i).bind (·.wires x.party), ¬ w.spare ∧ ¬ (i ∈ x.objected ∧ (a i).isSome)) :
        i ∈ p.C := by
      by_contra hc
      obtain ⟨w, hw, -⟩ := hi.2
      obtain ⟨y, -, e⟩ := true i hc w hw
      simp [hi.1] at e
    refine ⟨fun i hi => ?_, .inl rfl, .inl ⟨rfl, .inl rfl⟩, fun i m e => ?_⟩
    · exact (Finset.mem_union.1 hi).elim (f.objected i) fun hi => late i (Finset.mem_filter.1 hi).2
    · refine (r4.each_signed (P := fun _ m => ∃ j ∈ p.C, m = enc (.objection (x.job.record.keys x.party) j)) (fun j u b u' e i m hs => ?_) i m e).imp_left
        fun e => q1 i m (q2 i m (q3 i m e))
      split at e
      · next hj => exact (e.sign i m hs).imp_right fun e => ⟨j, late j (Finset.mem_filter.1 hj).2, e.2⟩
      · exact .inl (e.pure.2 ▸ hs)
  · obtain ⟨o, t₄, r4, run⟩ := run.bind
    obtain ⟨rfl, rfl⟩ := run.pure
    have q4 := fun i m => (Quiet.each fun i => by split; exacts [(Quiet.ask _).map _, .pure _]).old r4 (i := i) (m := m)
    have q := fun i m e => Or.inl (b := ∃ j ∈ p.C, m = enc (.objection (x.job.record.keys x.party) j)) (q1 i m (q2 i m (q3 i m (q4 i m e))))
    dsimp only
    split
    · next hh => exact ⟨f.objected, .inr keys, .inr ⟨_, rfl, fun i hi => ⟨(hh i hi).1, listed i hi⟩⟩, q⟩
    · exact ⟨f.objected, .inr keys, .inl ⟨rfl, .inr rfl⟩, q⟩
end Gyre.Records
