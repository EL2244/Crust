import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateLaws
import Refine.MoulinMajorityFull.Proof.PackedRunLaws
open Common MoulinMajority MoulinMajority.Packed
open MoulinMajority moulin_majority_full.coordinator moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {d : coordinator.Relay} {D D₀ : RunState G} {first : Received}
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.PackedRun

def RunState.told (D : RunState G) : Bytes := ((D.past.getD 1 {}).held.getD 0 []).getD 0 []
def RunState.read (D : RunState G) (j s : ℕ) : Moulin.Fp :=
  (_root_.MoulinMajority.unpack [(false, D.l.task.slots * openedIn D.l.task 6)] (((D.past.getD 5 {}).held.getD 0 []).getD 0 []) (D.l.task.slots * j + s)).1
def RunState.seventh (D : RunState G) : Vals :=
  _root_.MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD 6 {}).common.drop (Form.size [(false, 256 * D.l.task.attempts)]))
def views : Views G (RunState G) :=
  { sid := (·.l.sid), nu := (·.l.ditherSalt), r3 := (·.drawn), word := RunState.seventh, seeds := fun _ => [], dr := (·.dr), told := RunState.told, dy := RunState.dy
    read := RunState.read }
theorem nx_read (D : RunState G) (τ g) : D.nx τ g = shownOf D.l.task D.read τ g := rfl
def PackedAt [X : Rust.Ext] (D₀ : RunState G) (first : Received) (n : ℕ) (d : coordinator.Relay) (D : RunState G) : Prop :=
  EarlyAt D₀ first n d D ∧ (3 ≤ n → ∃ v, D.told = _root_.MoulinMajority.pack [(false, D₀.l.task.slots * coverCount D₀.l.task)] v) ∧
    (8 ≤ n → ∀ x < 1536 * D₀.l.task.attempts, (D.seventh x).2 = (coordinatorWord D₀.l.task (X.ora (.a D₀.key.rho)) D.drawn D.dy D.read x).2)
def PackedMid [Rust.Ext] (D₀ : RunState G) (first ld : Received) (d : coordinator.Relay) (D : RunState G) : Prop :=
  PackedAt D₀ first 5 d D ∧ FourthIs D₀.l.task ld (D.past.getD 3 {})
namespace AtRunState'
theorem past_other (X : Tables) (c) {n} (h : n ≠ D.past.length) : (landed X D false c).2.past.getD n {} = D.past.getD n {} := by
  rcases lt_or_gt_of_ne h with h | h
  · exact past_landed X c h
  · show (D.past ++ [c]).getD n {} = _
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ h.le]
theorem keeps_landed (X : Tables) (c) {n} (e : D.l.n + 1 = n) (p : D.past.length = D.l.n) (z : D.l.n ≠ 0) : views.Keeps n D (landed X D false c).2 := by
  refine ⟨if_neg z, fun u => if_neg (show ¬ D.l.n + 1 = 2 by omega), fun u => if_neg (show ¬ D.l.n + 1 = 3 by omega), fun u => ?_, fun u => ?_,
    fun u => funext fun x => ?_, fun u => funext₂ fun j s => ?_⟩
  · show RunState.seventh _ = RunState.seventh _; rw [RunState.seventh, RunState.seventh, past_other X c (by omega)]; rfl
  · show RunState.told _ = RunState.told _; rw [RunState.told, RunState.told, past_other X c (by omega)]
  · show RunState.dy _ _ = RunState.dy _ _; rw [RunState.dy, RunState.dy, past_other X c (by omega)]; rfl
  · show RunState.read _ _ _ = RunState.read _ _ _; rw [RunState.read, RunState.read, past_other X c (by omega)]; rfl
theorem sent_plain (γ i) {n} (h : n < 18) : (sentAt t γ i n).spread = false ∧ (sentAt t γ i n).step = .other := by
  interval_cases n <;> exact ⟨rfl, rfl⟩
end AtRunState'
variable [X : Rust.Ext]
theorem PackedAt.step {n d' E} (A : PackedAt D₀ first n d D) (A' : EarlyAt D₀ first (n + 1) d' E) (kp : views.Keeps n D E) (lo : 3 ≤ n)
    (seven : n = 7 → ∀ x < 1536 * D₀.l.task.attempts, (E.seventh x).2 = (coordinatorWord D₀.l.task (X.ora (.a D₀.key.rho)) D.drawn D.dy D.read x).2) :
    PackedAt D₀ first (n + 1) d' E := by
  refine ⟨A', fun _ => by rw [show E.told = D.told from kp.told (by omega)]; exact A.2.1 lo, fun u => ?_⟩
  rw [show E.drawn = D.drawn from kp.r3 (by omega), show E.dy = D.dy from kp.dy (by omega), show E.read = D.read from kp.read (by omega)]
  by_cases n7 : n = 7
  · exact seven n7
  · rw [show E.seventh = D.seventh from kp.word n7]; exact A.2.2 (by omega)
theorem pk_send {n fs dt whole} {m : Outgoing G (PartyState G)} (A : EarlyAt D₀ first n d D) (lt : n < 18) (wh : whole = true → n ≠ 4)
    (hm : m.spread = false ∧ m.step = .other) {w} (hb : Boards X.toTables D₀.l.task d fs dt false true D .other (earlyBoard D w)) :
    Meets X.toTables (runStateLine D₀.l.task) endKind (d.exchange_with fs dt) ((sendOn role whole m).run D) (runStateLine D₀.l.task d) fun r d' v =>
      ∃ y c r', r = .Ok y ∧ LandedRaw D₀.l.task D.l.task y fs (earlyBoard D w) c r' ∧ v = landed X.toTables D false c ∧ EarlyAt D₀ first (n + 1) d' v.2 ∧
        (n = 3 → ¬ Bad X.toTables (.inr (.g (label "audit") (encode [D.l.sid, D.dr])))) := by
  obtain ⟨e, et, n0, st⟩ := A.runState
  have nx := A.next
  have lg : d.logged = true := (e.logged n0).trans (decide_eq_true ⟨A.before.attempts, by split_ifs <;> omega⟩)
  have m0 := send_with_meets e n0 (spread := false) (lg ▸ hb)
  have m1 : Meets X.toTables (runStateLine D₀.l.task) endKind (d.exchange_with fs dt) ((RunState.oneRound false .other).run D) (runStateLine D₀.l.task d) fun r d' v =>
      (∃ y, r = .Ok y ∧ Flew X.toTables D₀.l.task D false .other fs (earlyBoard D w) y d' v) ∧
        (n = 3 → ¬ Bad X.toTables (.inr (.g (label "audit") (encode [D.l.sid, D.dr])))) := by
    by_cases n3 : n = 3
    · exact meets_weaken (meets_good m0 (by show label "audit" ∉ _; decide) fun v l' ex => audit_asked e A.before (by omega) hb.1 hb.2.1 ex)
        (fun _ _ a => a) fun _ _ _ a => ⟨a.1, fun _ => a.2⟩
    · exact meets_weaken m0 (fun _ _ a => a) fun _ _ _ a => ⟨a, fun u => absurd u n3⟩
  simp only [sendOn, runState_send, runState_after, hm.1, hm.2, StateT.run_bind, StateT.run_get, pure_bind]
  rw [show d.exchange_with fs dt = d.exchange_with fs dt >>= fun x => ok (x.1, x.2) from (bind_pure _).symm]
  refine meets_bind m1 ?_ fun r d' h q => ⟨r, rfl, q⟩
  rintro _ d' _ ⟨⟨y, rfl, c, r', la, e', -, cp⟩, good⟩
  obtain rfl := computes_eq cp (computes_landed (D := D.lively .other) rfl la.brings false)
  refine meets_computes (v := landed X.toTables D false c) ?_ ⟨y, c, r', rfl, la, rfl, A.step ⟨e', et, Nat.succ_ne_zero _, Nat.le_succ_of_le st⟩, good⟩
  cases whole
  · exact computes_pure _
  · show Computes _ ((RunState.after m.lists false >>= _).run (landed X.toTables D false c).2) _
    rw [StateT.run_bind, after_quiet (E := (landed X.toTables D false c).2) A.before.attempts (show D.l.n + 1 ≤ _ by split_ifs <;> omega)
      (show D.l.n + 1 ≠ 4 by have := wh rfl; omega)]
    exact computes_pure _
end Refine.MoulinMajorityFull.Coordinator
