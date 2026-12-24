import Pingo.Game.Wire.Step.Block
import Pingo.Game.Wire.Frame
import Pingo.Game.Wire.Step.AnswerPublic
import Pingo.Game.Wire.Step.AnswerRelease

/-! # Pingo: what the calls of the step Answer keep -/
noncomputable section
namespace Pingo.Game.Answer
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {c : Config (scheme Γ)} {n : ℕ} {Y : Layout Γ} {j : Place Γ} {x : Pool Γ}
  {m : Place Γ → Roots Γ} {tr : Dig} {b : Serial} {s s' : Mir Γ} {L L' : Rec Γ} {v : Vault Γ} {vw : Dig} {sc : Scene Γ}

/-- The calls of place `j` under the view `vw`. -/
@[simp] def Late (vw : Dig) (sc : Scene Γ) (j : Place Γ) (t : Touch Γ) : Prop :=
  t = .call (.view vw sc) ∨ t = .call (.respond vw j) ∨ ∃ p, t = .call (.part vw j p)
theorem vault_congr {r v} (o : VaultOk s r v) (a : s'.truth.att = s.truth.att) (d : s'.truth.sd = s.truth.sd)
    (k : ∀ pid b j, s'.ledger.Has (.commit pid b j) → s.ledger.Has (.commit pid b j)) : VaultOk s' r v := by
  rcases r with _ | ⟨Y, j, u⟩
  · exact o
  cases u <;> first | exact o | exact fun pid e => ⟨a ▸ (o pid e).1, fun b q => d ▸ (o pid e).2 b (k _ _ _ q)⟩

theorem got_coins {C pid} (ch : Change C (Late vw sc j) s L h s' L' h) : s'.ledger.got (.coins pid) = s.ledger.got (.coins pid) := by
  obtain ⟨l, e, u⟩ := ch.ledger
  have : Ledger.got l (.coins pid) = none := Ledger.got_eq_none.2 fun ⟨a, q⟩ => by simpa [tries] using u _ q
  rw [e, Ledger.got, List.dlookup_append, ← Ledger.got, this]; rfl

theorem content (M : Mid X h c n Y j x m tr b s L v) {ct} (B : Bound s Y j x.pid b ct) :
    ∃ mu cm d, L.Gave (.content tr b mu cm d) ct := by
  obtain ⟨y, hy, -, tr', mu, cm, d, -, -, r, e, -⟩ := (M.names.bound ct j).2 B.2
  obtain rfl : (x.pid, b, Y) = y := Option.some.inj (B.1.symm.trans hy)
  obtain rfl : tr = tr' := Option.some.inj (M.own.2.2.2.1.symm.trans r)
  exact ⟨mu, cm, d, e⟩

theorem late (M : Mid X h c n Y j x m tr b s L v) (ch : Change X.C (Late vw sc j) s L h s' L' h) (fine : ¬ s'.truth.bad)
    (T : Tabs X.g X.C X.p.key s' L') (hs : s'.ledger.scene vw = some sc) (B : Bound s Y j x.pid b sc.ct)
    (desk : s'.book.desk = s.book.desk) (begun : s'.book.begun = s.book.begun) (started : s'.book.started = s.book.started)
    (passed : s'.book.passed = s.book.passed)
    (new : s.ledger.scene vw = none → s'.book.viewed vw ∧ ∃ u : View Γ, u.ct = sc.ct ∧ u.k = sc.k ∧ Passes x b u.k u.o ∧
      Shown L Y x.pid tr m b u vw sc.γ sc.item) : Mid X h c n Y j x m tr b s' L' v := by
  have hp := (B.frame ch).1
  have spot : ∀ y, Late vw sc j (.call y) → Ledger.about s'.ledger y = none ∧ Ledger.spot s'.ledger y = none ∨
      Ledger.about s'.ledger y = some (x.pid, j) ∧ Ledger.spot s'.ledger y = some (x.pid, b, j) := by
    rintro y (e | e | ⟨p, e⟩) <;> cases e <;> simp [Ledger.about, Ledger.spot, hs, hp]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := M.own
  refine ⟨fine, T, M.shut.frame M.names ch, M.names.frame ch (about := ?_) (viewed := ?_), desk ▸ M.pool, fun i n' r e => ?_,
    by rw [desk, begun]; exact M.approved,
    ⟨a1, ch.legal.layout_later ch.suffix a2, a3, a4, a5.frame ch, a6, ch.turned a7, fun b' hb => ?_⟩,
    M.same.pub, fun i hi => ?_, ?_, M.same.corrupt, begun ▸ M.same.begun, desk ▸ M.same.approved, M.same.quiet⟩
  · intro y e _ z hz
    rcases spot y e with q | q <;> rw [q.1] at hz <;> cases hz
    simp [a1]
  · rintro vw' y (e | e | ⟨p, e⟩) no <;> cases e
    obtain ⟨seen, u, uc, uk, win, S⟩ := new no
    refine ⟨by simp [seen, hs], fun y hy z hz => ?_⟩
    obtain rfl : sc = y := Option.some.inj (hs.symm.trans hy)
    obtain rfl : (x.pid, b, Y) = z := Option.some.inj (hp.symm.trans hz)
    obtain ⟨mu, cm, d, e⟩ := content M B
    refine ⟨u, tr, m, ch.mint S.view, uc, uk, ch.turned a7, ⟨mu, cm, d, ch.gave e⟩,
      ⟨x.coins, (got_coins ch).trans (M.names.held _ _ _ a3), uk ▸ win⟩, fun p => ?_⟩
    obtain ⟨r, len, op, κ, w, hw, void⟩ := S.item p
    exact ⟨r.mono ch.record, len, uk ▸ op.mono ch.record, κ, w, uk ▸ ch.mint hw, void⟩
  · rw [desk] at e
    obtain ⟨r1, r2, r3, r4, r5⟩ := M.runs i n' r e
    refine ⟨r1, r2, begun ▸ r3, r4, fun q => (r5 q).frame ch fun pid hp => ⟨fun y e => ?_, by simp⟩⟩
    rcases spot y e with z | z <;> rw [z.1]
    · simp
    · exact fun z => M.far ‹_› q pid hp (Option.some.inj z).symm
  · by_cases q : b' = b
    · subst q; simp only [update_self]; trivial
    · refine (a8 b' hb).frame ch fun y e => ?_
      rcases spot y e with z | z <;> simp [z.2, Ne.symm q]
  · obtain ⟨s1, s2, s3, s4⟩ := M.same.state i hi
    refine ⟨s1, s2, desk ▸ s3, fun n' => desk ▸ vault_congr (s4 n') ?_ ?_ fun pid b j q => ch.old q (by simp)⟩
    · funext pid b k j
      refine (ch.att pid b k j).resolve_right ?_
      rintro (q | ⟨_, q⟩ | ⟨_, q⟩) <;> simpa using ch.new q
    · funext pid b j
      exact (ch.sd pid b j).resolve_right fun q => by simpa using ch.new q
  · rw [ch.tapes, ch.fair, started, passed]; exact M.same.shared
end Pingo.Game.Answer
