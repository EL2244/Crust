import MoulinMajority.Sealed.Adaptive.Late.Proof.WrapTop
/-! # A static adversary with late names for each final set of fallen parties -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap.Named
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop MoulinMajority.Adaptive.Late
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {τ α β : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

section
variable (pay : α → Stand G × τ → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C)
include h0
theorem late_val (S : Set K g C)
    (hp : ∀ o (z : Stand G) w t, w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map (fun a => (a.party, a.transcript.task)) →
      pay o ({ z with w := w }, t) = pay o (z, t)) (A : Prog (Act G) Act.Reply α) : ∀ (z : Stand G) t b, z.Sane →
    avg (redraw C (Read C z.w) z.w.tables) (fun L => val (flagged (Late.lateOf (K.host g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A ((tabled z L, t), b)) =
      val (flagged (Late.lateOf (K.lazy g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A ((z, t), b) := by
  induction A with
  | ret o =>
    intro z t b _
    simp only [val_ret]
    rw [avg_congr_on (F' := fun _ => if b = false then pay o (z, t) else 0) fun L _ => by rw [hp o z (withT z.w L) t rfl], avg_const]
  | draw q k ih =>
    intro z t b hz
    simp only [val_draw]
    rw [avg_swap]
    exact avg_congr_on fun y _ => ih y z t b hz
  | ask x k ih =>
    intro z t b hz
    simp only [val_ask]
    by_cases ok : ∀ j, x = .fall j → z.May j → j ∈ C
    · have hz' := late_sane' (x := x) hz
      simp only [flagged_late, tabled_late]
      rw [← read_late (x := x), ← late_w_tables (x := x),
        step_late _ S.fine (@World.TidyF.tables G (Bad.of (z.late x).fallen) _ _ hz'.tidy) fun j e m => ok j e (late_may.1 m)]
      refine avg_congr_on fun y hy => ?_
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ih _ _ _ _ (lazy_sane S.fit x hz' v hv)
    · simp only [not_forall] at ok
      obtain ⟨j, rfl, may, hj⟩ := ok
      have out (z' : Stand G) (e : z'.falls = z.falls) {v} (hv : v ∈ (K.host g C (.fall j) (z', t)).support) : ¬ v.2.1.fallen ⊆ C := by
        rw [host_fall hv, if_pos (show z'.May j by unfold Stand.May Stand.fallen; rw [e]; exact may)]
        exact fun s => hj (s (by rw [Stand.fallen_without]; exact mem_insert_self _ _))
      rw [avg_congr_on (F' := fun _ => 0) fun L _ => ?_, avg_const, avg_congr_on (F' := fun _ => 0) fun y hy => ?_, avg_const]
      · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        rw [Late.lateOf, Kit.lazy, fresh] at hv
        · erw [PMF.pure_bind] at hv
          exact val_out pay h0 (grows_late fun x z y hy => (lazy_grows x y hy).1) _ _ (out z rfl hv)
        · nofun
      · rw [avg_congr_on (F' := fun _ => 0) fun y hy => ?_, avg_const]
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        exact val_out pay h0 (grows_late fun x z y hy => (host_grows x y hy).1) _ _ (out (tabled z L) rfl hv)
end
/-- The late draw does not change the value of a payoff that reads no stream and is 0 unless the final set is C. -/
theorem host_eq_lazy (S : Set K g C) {α : Type} (pay : α → Stand G × τ → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C)
    (hp : ∀ o (z : Stand G) w t, w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map (fun a => (a.party, a.transcript.task)) →
      pay o ({ z with w := w }, t) = pay o (z, t)) (A : Prog (Act G) Act.Reply α) (t : τ) :
    val (flagged (Late.lateOf (K.host g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) =
      val (flagged (Late.lateOf (K.lazy g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A ((.init, t), false) := by
  rw [← late_val pay h0 S hp A .init t false Stand.sane_init]
  exact (avg_pure [] fun L => val (flagged (Late.lateOf (K.host g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A ((tabled .init L, t), false)).symm
section
variable (g C)
theorem held_worth (pay : Win → Held G → ℝ≥0∞) (B : Prog (Move G) Move.Reply Win) : letI := Bad.of C
    val (staticLate (realKit G g) g C) (fun o y => pay o y.2.1) B (.empty, .init, ()) ≤ worthLate Task.plan (heldMode g 0) pay B Held.init := by
  let _ := Bad.of C
  refine val_le_rel (fun (y : World G × Held G × Unit) (y' : World G × Held G) => y' = (y.1, y.2.1)) (fun o y y' e => by rw [e])
    (fun x y y' F F' e hF => ?_) B _ _ rfl
  subst e
  have e := congrFun ((held_carries g C).answer Task.plan x (y.1.late Task.plan x)) y.2
  refine le_of_eq_of_le (congrArg (fun p => avg (PMF.map _ p) F) e) ?_
  refine le_of_eq_of_le ((avg_map ..).trans (avg_map ..)) (le_of_le_of_eq ?_ (avg_map ..).symm)
  exact avg_le_avg fun r _ => hF _ _ _ rfl
theorem free_worth (ok : @Setup.Ok (Bad.of C) G) (fits : Fitting (G := G) Task.plan) (B : Prog (Move G) Move.Reply Win) : letI := Bad.of C
    freeWorthLate g G.maxRuns B ≤ val (staticLate (simKit g C) g C) (fun o y => freePay g o y.2) B (.empty, .init, ⟨[], []⟩, []) := by
  let _ := Bad.of C
  have same (x : Move G) (z : World G × (freeOn G g).σ) (hz : z.1.Sane Task.plan) :
      (simKit g C).static g C x z = step Task.plan (freeMode g G.maxRuns) x z := by
    have e := answer_first (freeMode g G.maxRuns) (freeAll g).firstCommit (fun w a κ h => funext fun y => by
      simp only [freeAll, freeMode, freeFirst, h, not_true_eq_false, and_false, if_false, pure_bind]
      split_ifs <;> rfl) hz x
    unfold Kit.static step
    rw [← e, ← free_eq]
    rfl
  unfold freeWorthLate worthLate
  refine val_le_rel (fun (z : World G × (freeOn G g).σ) (z' : World G × Held G × Kept G) => z = z' ∧ z.1.Sane Task.plan)
    (fun a z z' e => e.1 ▸ le_rfl) (fun x z z' F F' e hF => ?_) B _ _ ⟨rfl, (keeps G Task.plan ok fits).1⟩
  obtain ⟨rfl, hz⟩ := e
  rw [show staticLate (simKit g C) g C x z = _ from same x (z.1.late Task.plan x, z.2) (Late.late_sane hz)]
  exact avg_le_avg fun r hr => hF r.1 r.2 r.2 ⟨rfl, (keepsLate ok fits _ x z hz r hr).1⟩
end
/-- The game with falls against the static game. -/
theorem real_le (fit : G.Fit) (bears : G.Bears C) (A : Prog (Act G) Act.Reply Win) : letI := Bad.of C
    realOnLate g C A ≤ worthLate Task.plan (heldMode g 0) (heldPay g) (wrapLate g C A ⟨.init, []⟩) Held.init := by
  let _ := Bad.of C
  have S : Set (realKit G g) g C := ⟨fit, bears, realKit_fine g C⟩
  let pay (o : Win) (z : Stand G × Unit) : ℝ≥0∞ := if ¬ z.1.Split ∧ z.1.fallen = C then realPay g o z.1 else 0
  have h0 (o z) (e : pay o z ≠ 0) : z.1.fallen = C ∧ z.1.Counts o := by
    have c : ¬ z.1.Split ∧ z.1.fallen = C := by_contra fun c => e (if_neg c)
    exact ⟨c.2, realPay_counts (by rwa [show pay o z = _ from if_pos c] at e)⟩
  refine le_trans (le_of_eq ?_) (((host_eq_lazy S pay (fun o z e => (h0 o z e).1) (fun o z w t e => ?_) A ()).le.trans
    (lazy_le_static S pay (fun o y => heldPay g (wide := fun _ => drawWideMask) o y.1) A trivial h0 fun o z h far lost e cnt => ?_)).trans
      (held_worth g C (heldPay g) _))
  · simp only [realOnLate, realHost_eq g C, ite_and, pay]
  · simp only [pay, realPay, Stand.wins, counts_congr e]
    rfl
  · simp only [pay]
    split_ifs with c
    · have sp : ¬ h.s.Split := far.unsplit (by have := c.1; unfold Stand.Split at this; rwa [e] at this)
      have := far.wins (g := g) e cnt
      simp only [heldPay, lined, lost, sp, Bool.false_eq_true, or_self, if_false, realPay, Stand.wins, if_pos cnt]
      subst e
      exact this
    · exact zero_le
theorem host_le_late (pay : Win → SimStand G → ℝ≥0∞) (h0 : ∀ o z, pay o z ≠ 0 → z.1.fallen = C) (A : Prog (Act G) Act.Reply Win) : ∀ z,
    val (flagged (Late.lateOf ((simKit g C).host g C))) (fun o z => if z.2 = false then pay o z.1 else 0) A z ≤
      val (flagged (Late.lateOf (boxed g (Sim.late C)))) (fun o z => if z.2 = false then pay o z.1 else 0) A z := by
  induction A with
  | ret o => intro z; rw [val_ret, val_ret]
  | draw p k ih => intro z; rw [val_draw, val_draw]; exact avg_le_avg fun v _ => ih v z
  | ask x k ih =>
    intro z
    by_cases s : z.1.1.fallen ⊆ C
    · rw [val_ask, val_ask, flagged, flagged, Late.lateOf, Late.lateOf, late_eq g C x _ (late_fallen.subset.trans s)]
      exact avg_le_avg fun r _ => ih r.1 r.2
    · exact (val_out pay h0 (grows_late fun x z y hy => (host_grows x y hy).1) _ z s).trans_le zero_le
theorem free_le (fit : G.Fit) (bears : G.Bears C) (A : Prog (Act G) Act.Reply Win) : letI := Bad.of C
    freeWorthLate g G.maxRuns (wrapLate g C A ⟨.init, []⟩) ≤ simOn g (Late.lateOf (boxed g (Sim.late C))) (·.toFinset = C) A := by
  let _ := Bad.of C
  have S : Set (simKit g C) g C := ⟨fit, bears, simKit_fine g C (fit.ok bears)⟩
  let pay (o : Win) (z : SimStand G) : ℝ≥0∞ := if z.1.fallen = C then simWin g o z else 0
  have h0 (o z) (e : pay o z ≠ 0) : z.1.fallen = C := by_contra fun c => e (if_neg c)
  refine (free_worth g C (fit.ok bears) fit.fitting _).trans ((static_le_lazy S pay (fun o y => freePay g o y) A (t := (⟨[], []⟩, []))
    (fun _ h => nomatch h) free_junk (fun o y e => if_pos e) fun o z h far lost e cnt => le_of_eq ?_).trans
      ((host_eq_lazy S pay h0 (fun o z w t e => ?_) A _).ge.trans ((host_le_late pay h0 A _).trans (le_of_eq ?_))))
  · have := far.last e cnt
    simp only [pay, if_pos e, freePay, lost, Bool.false_eq_true, if_false, simPay, simWin, if_pos cnt, this]
    subst e
    rfl
  · simp only [pay, simWin, counts_congr e]
    rfl
  · simp only [simOn, ite_and, pay]
    congr!
end MoulinMajority.Adaptive.Wrap.Named
namespace MoulinMajority.Adaptive.Late
theorem wrapsLate : WrapsLate := fun _ g C A fit bears =>
  ⟨Wrap.Named.wrapLate g C A ⟨.init, []⟩, Wrap.Named.real_le fit bears A, Wrap.Named.free_le fit bears A⟩
end MoulinMajority.Adaptive.Late
