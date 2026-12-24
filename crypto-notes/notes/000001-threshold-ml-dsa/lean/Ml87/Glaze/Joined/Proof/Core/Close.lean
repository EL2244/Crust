import Ml87.Glaze.Joined.Proof.Core.BlockMid
import Ml87.Glaze.Joined.Proof.Core.BlockTail
import Ml87.Glaze.Joined.Proof.Core.MidFake
import Ml87.Glaze.Centred.JointTest.Proof.Close
import Ml87.Glaze.Joined.Proof.Core.Shapes
-- A copy of `Glaze.Joined.Proof.Core.Close` at the constants of ML-DSA-87.
/-! # The game is close to its simulator -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Proof (lawWith_abs_inv only_bind only_each leaves_bind leaves_map lawWith_each pure_maps detach_attempt)
open JointTest.Units (run routed_map)
open Finset hiding image
open scoped ENNReal
variable {T : Test} {good : T.Known → Key → Prop} {F : Figures} (N : Counts)
attribute [local irreducible] picked givenPick Rules.pick challenges List.ofFn
/-- The two stages. -/
def stages (F : Figures) (N : Counts) : List KeyOnly.Stage :=
  [⟨(F.Z * F.k ^ F.h) ^ N.a * F.M ^ (N.s / F.α), 1 - 1 / F.α, N.a * (F.k ^ F.h * (F.tail + F.rare))⟩, ⟨loopFactor F N.L ^ N.a, 1, 0⟩]
/-- One allowed call on fresh values. -/
theorem act_eq (meets : T.Meets good F) {κ k} (hk : good κ k) (ball) (mk) {p : T.Head} {n} {x : T.Act} {z : T.Slot} (ok : p.Allows n z.toShot x) {m : ℕ}
    (hm : z.closed = none → m < N.a) :
    (lawWith (detach (caps F N) ball) (T.act κ k p.team x z) (m, [])).map (fun r => ((r.1.1, r.2.2), r.1.2, r.2.1)) =
      (T.realStep κ k ball p.team mk x z).map fun r => (r.1.1, r.2, m + closes x) := by
  cases x with
  | draw i tw => simp only [act, realStep, lawWith_sample_seq, PMF.map_bind, Common.lawWith_pure, PMF.pure_map, PMF.map_comp]; rfl
  | release π => exact pure_maps rfl
  | score i c =>
    rw [act, realStep]
    cases z.drawn i with
    | none => exact pure_maps rfl
    | some d =>
      simp only [lawWith_sample_seq, PMF.map_bind]
      refine congrArg _ (funext fun s => ?_)
      split_ifs
      · simp only [lawWith_sample_seq, PMF.map_bind, Common.lawWith_pure, PMF.pure_map, PMF.map_comp]; rfl
      · exact pure_maps rfl
  | last i tw msg shift =>
    rw [act, realStep, lawWith_call_seq, detach_attempt _ _ _ _ (last_fits N meets hk ok.1 tw shift (hm ok.2.2))]
    simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp]
    refine congrArg _ (funext fun d => congrArg (PMF.bind _) (funext fun y => ?_))
    have e : (fun j : Fin 1024 => (((List.ofFn fun i => ((T.rules p.team).high k.pub (cells (image k.1.2 d.2) + shift) i, y i))[j.val]?).map
        (·.2)).getD 0) = y := funext fun j => by simp only [List.getElem?_ofFn, j.2, dite_true, Option.map_some, Option.getD_some]
    simp only [comp, e]
    rw [lawWith_seq, detach_challenges, PMF.pure_bind]
    refine (PMF.pure_map ..).trans ?_
    simp only [picked, Option.map_map, comp_def, closes, Test.writes]
theorem real_closed {κ k ball A mk} {x : T.Act} {z : T.Slot} {w} (hw : w ∈ (T.realStep κ k ball A mk x z).support) (c : w.2.closed = none) : z.closed = none ∧ closes x = 0 := by
  cases x
  case last i tw msg shift =>
    simp only [realStep, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨_, -, _, -, rfl⟩ := hw
    cases c
  case score i c' =>
    rw [realStep] at hw
    split at hw
    · rw [(PMF.mem_support_pure_iff ..).1 hw] at c; exact ⟨c, rfl⟩
    · obtain ⟨_, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
      dsimp only at hw
      split_ifs at hw
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact ⟨c, rfl⟩
      · rw [(PMF.mem_support_pure_iff ..).1 hw] at c; exact ⟨c, rfl⟩
  case draw => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw; exact ⟨c, rfl⟩
  case release => rw [(PMF.mem_support_pure_iff ..).1 hw] at c; exact ⟨c, rfl⟩
/-- The count of steered attempts and the attempts that are not closed stay within the attempts that have started. -/
def Room (s : T.Desk T.Slot × ℕ) : Prop := ∃ O, Pending (·.toShot) s.1 O ∧ s.2 + #O ≤ s.1.attempts ∧ s.1.attempts ≤ N.a
theorem Room.lt {s : T.Desk T.Slot × ℕ} (h : Room N s) {b p z n} (e : s.1.blocks b = some (p, z)) (l : n < T.size p.team) (c : (z n).closed = none) : s.2 < N.a := by
  obtain ⟨O, h⟩ := h
  have := card_pos.2 ⟨_, h.1 b p z n e l c⟩
  omega
theorem Room.step (meets : T.Meets good F) {κ k} (hk : good κ k) (ball) (x : T.Call) {s : T.Desk T.Slot × ℕ} (room : Room N s) {u}
    (hu : u ∈ (lawWith (detach (caps F N) ball) (T.route (F := id) N k.pub (·.toShot) id (fun A _ => (·, fun _ => {}) <$> sample (T.toss A)) (T.act κ k) x s.1) (s.2, [])).support) :
    Room N (u.1.2, u.2.1) := by
  obtain ⟨O, h⟩ := id room
  obtain _ | ⟨b, A, e⟩ | ⟨b, n, x⟩ := x <;> rw [route] at hu
  · rw [mem_lawWith_pure.1 hu]; exact room
  · split_ifs at hu with c
    swap; · rw [mem_lawWith_pure.1 hu]; exact room
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
    obtain ⟨w', hw', rfl⟩ := mem_lawWith_map.1 hw
    have := card_start O b (T.size A)
    exact ⟨_, h.1.start _ _, by dsimp only at this ⊢; rw [(mem_lawWith_sample.1 hw').2]; omega, c.2⟩
  · split at hu
    · rw [mem_lawWith_pure.1 hu]; exact room
    rename_i p z e
    split_ifs at hu with c
    swap; · rw [mem_lawWith_pure.1 hu]; exact room
    obtain ⟨r', hr', rfl⟩ := mem_lawWith_map.1 hu
    obtain ⟨w, hw, ew⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg PMF.support (act_eq N meets hk ball (fun _ => False) c.2.1 (room.lt N e c.1))).subset
      ((PMF.mem_support_map_iff ..).2 ⟨r', hr', rfl⟩))
    obtain ⟨-, e1, e2⟩ : _ ∧ w.2 = r'.1.2 ∧ s.2 + closes x = r'.2.1 := by simpa only [Prod.mk.injEq] using ew
    have := card_act (O := O) (b := b) (n := n) (x := x) fun q => h.1 b p z n e c.1 (by cases x <;> first | exact c.2.1.2.2 | exact (q rfl).elim)
    exact ⟨_, h.1.act e x (e1 ▸ real_closed hw), by dsimp only; omega, h.2.2⟩
/-- On fresh values the game is a router over real units. -/
theorem detached_eq (meets : T.Meets good F) {κ k} (hk : good κ k) (o key ball) (mk : T.Marks) {α : Type} (D : Prog T.Call (Shown (T.signer κ o N key)) α) :
    (lawWith (detached (T.signer κ o N key) (caps F N) ball k) D ({}, 0)).map (fun r => (r.1, r.2.1)) =
      (lawWith (overUnits N k.pub (T.shows (T.realUnit κ k ball mk))) D ((fun _ => none, 0, 0), fun _ => none)).map fun r => (r.1, desk N r.2) := by
  rw [realUnit, unit_shows, over_desk meets.sizes unit_first fun b n x s h r hr => (unit_alive b n x s h r hr).1]
  refine lawWith_abs_inv Prod.fst (Room N) ?_ ?_ D ⟨∅, nofun, le_rfl, Nat.zero_le _⟩
  · intro x s h
    rw [detached, PMF.map_comp]
    refine route_eq (F := id) (fun r (t : ℕ × Writes) => (r, t.2)) x s.1 (fun _ => rfl) (fun A e => ?_) (fun b n y p z _ e l ok => ?_) fun p n π z r hr => ?_
    · rw [Common.lawWith_map, Common.lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
    · have := congrArg (PMF.map fun r => (r.1, r.2.1)) (act_eq N meets hk ball (mk p.team p.entries p.tossed n) ok (h.lt N e l))
      rwa [PMF.map_comp, PMF.map_comp] at this
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [(PMF.mem_support_pure_iff ..).1 hu]; exact Option.some_ne_none _
  · intro x s h r hr
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h.step N meets hk ball x hu
theorem stages_ok (meets : T.Meets good F) (hL : 0 < N.L) : ∀ s ∈ stages F N, s.Ok := by
  obtain ⟨hk, hZ, hα, hM, ht, hr, -⟩ := meets.ranges
  have := one_le_loopFactor meets hL
  have lt : 1 / F.α < 1 := by rw [div_lt_one (by linarith)]; exact hα
  simp only [stages, List.forall_mem_cons]
  exact ⟨⟨by positivity, sub_pos.2 lt, sub_le_self _ (by positivity), by positivity⟩, ⟨by positivity, one_pos, le_rfl, le_rfl⟩, by simp⟩
theorem charge_range {K M : ℝ≥0∞} (hK : 1 ≤ K ∧ K ≠ ⊤) (hM : 1 ≤ M ∧ M ≠ ⊤) (x : T.Call) (r) : 1 ≤ x.charge K M r ∧ x.charge K M r ≠ ⊤ := by
  cases x <;> rw [Call.charge] <;> first | split_ifs | nofun
  all_goals first | exact ⟨le_rfl, ENNReal.one_ne_top⟩ | exact hM | exact ⟨one_le_pow₀ hK.1, ENNReal.pow_ne_top hK.2⟩
theorem cost_eq {K M a : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (ha : 0 < a) (i j : ℕ) :
    (ENNReal.ofReal K ^ a) ^ i * ENNReal.ofReal M ^ j = ENNReal.ofReal (K ^ i * M ^ (j / a)) ^ a := by
  rw [ENNReal.ofReal_mul (pow_nonneg hK _), ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.ofReal_pow hK, ← ENNReal.ofReal_rpow_of_pos hM,
    ← ENNReal.rpow_mul, div_mul_cancel₀ _ ha.ne', ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast _ i, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm a]
section Stages
variable (meets : T.Meets good F) {κ : T.Known} {k : Key} (hk : good κ k) (ball : Dig → Out) (E : Prop × Names N → Prop)
include meets hk
theorem first_stage : Bounded (run (T.router N k.pub) (fun _ => none, 0, 0) E (T.shows (T.realUnit κ k ball (marks meets hk))) none)
    (run (T.router N k.pub) (fun _ => none, 0, 0) E (T.shows (T.midUnit κ k ball)) none)
    (chain [⟨(F.Z * F.k ^ F.h) ^ N.a * F.M ^ (N.s / F.α), 1 - 1 / F.α, N.a * (F.k ^ F.h * (F.tail + F.rare))⟩]) := by
  obtain ⟨h1, hZ, hα, hM, ht, hr, -⟩ := meets.ranges
  have K1 : 1 ≤ F.Z * F.k ^ F.h := one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ h1)
  have K1' : 1 ≤ ENNReal.ofReal (F.Z * F.k ^ F.h) ^ F.α := ENNReal.one_le_rpow (ENNReal.one_le_ofReal.2 K1) (by linarith)
  have a := costed_stage (ι := Fin N.a) (T.fullRouter N k.pub) (T.realUnit κ k ball (marks meets hk)) (T.midUnit κ k ball) (fun _ => none, 0, 0) none none E
    (fun _ r => ¬ r.2.2) (fun x r => x.charge (.ofReal (F.Z * F.k ^ F.h) ^ F.α) (.ofReal F.M) r.1) (F := (F.Z * F.k ^ F.h) ^ N.a * F.M ^ (N.s / F.α))
    (ε := N.a * (F.k ^ F.h * (F.tail + F.rare))) hα (one_le_mul_of_one_le_of_one_le (one_le_pow₀ K1) (Real.one_le_rpow hM (by positivity))) (by positivity)
    (fun x r => charge_range ⟨K1', ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top⟩ ⟨ENNReal.one_le_ofReal.2 hM, ENNReal.ofReal_ne_top⟩ x _)
    (fun u _ => real_mid meets hk ball u) (fun D => (faulty_size _ _ _ started _ (real_tail meets hk ball) (router_sizes N κ k ball _ D)).trans_eq (by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])) fun D => by
      have := (router_costs N k.pub K1' (ENNReal.one_le_ofReal.2 hM) D (fun _ => none, 0, 0)).2
      rwa [Nat.sub_zero, Nat.sub_zero, cost_eq (by linarith) (by linarith) (by linarith)] at this
  unfold run fullRouter at a
  rw [routed_map (V := fun x : T.Call => Shows x.Reply) (T.router N k.pub) (fun _ => Prod.fst), routed_map (V := fun x : T.Call => Shows x.Reply) (T.router N k.pub) fun _ => Prod.fst] at a
  exact a
theorem second_stage (hL : 0 < N.L) : Bounded (run (T.router N k.pub) (fun _ => none, 0, 0) E (T.shows (T.midUnit κ k ball)) none)
    (run (T.router N k.pub) (fun _ => none, 0, 0) E (T.fakeUnit κ k ball N.L) none) (chain [⟨loopFactor F N.L ^ N.a, 1, 0⟩]) := by
  have L1 := one_le_loopFactor meets hL
  have b := below_stage (ι := Fin N.a) (T.router N k.pub) (T.shows (T.midUnit κ k ball)) (T.fakeUnit κ k ball N.L) (fun _ => none, 0, 0) none none E
    (fun x r => x.charge (.ofReal (loopFactor F N.L)) 1 r) (F := loopFactor F N.L ^ N.a) (one_le_pow₀ L1) (fun u _ => mid_fake meets hk ball hL u) fun D => by
      have := (router_costs N k.pub (M := 1) (ENNReal.one_le_ofReal.2 L1) le_rfl D (fun _ => none, 0, 0)).1
      rwa [Nat.sub_zero, one_pow, mul_one, ← ENNReal.ofReal_pow (zero_le_one.trans L1)] at this
  exact b
end Stages
theorem close_on (meets : T.Meets good F) (hL : 0 < N.L) {κ k} (hk : good κ k) (ball) (D : Prog T.Call (fun x => Shows x.Reply) Prop) :
    ((lawWith (overUnits N k.pub (T.shows (T.realUnit κ k ball (marks meets hk)))) D ((fun _ => none, 0, 0), fun _ => none)).toOuterMeasure {r | r.1}).toReal ≤
      chain (stages F N) ((lawWith (overUnits N k.pub (T.fakeUnit κ k ball N.L)) D ((fun _ => none, 0, 0), fun _ => none)).toOuterMeasure {r | r.1}).toReal := by
  have c := stacked _ _ _ _ _ _ _ _ (fun s hs => stages_ok N meets hL s (by rw [List.mem_singleton.1 hs]; exact List.mem_cons_self))
    (first_stage N meets hk ball (·.1)) (second_stage N meets hk ball (·.1) hL) D
  simp only [Run.odds, run] at c
  exact c
theorem close (meets : T.Meets good F) (hL : 0 < N.L) (κ key) : Close (T.signer κ (T.seen κ) N key) (caps F N) (good κ) (chain (stages F N)) := by
  intro ball k D hk
  have e1 := congrArg (fun l : PMF (Prop × T.Desk T.Slot) => l.toOuterMeasure {r | r.1}) (detached_eq N meets hk (T.seen κ) key ball (marks meets hk) D)
  have e2 := congrArg (fun l : PMF (Prop × T.Desk T.Plan) => l.toOuterMeasure {r | r.1}) (simulator_eq N meets.sizes κ k ball D)
  simp only [PMF.toOuterMeasure_map_apply, Set.preimage_setOf_eq] at e1 e2
  simp only [and_true]
  refine (congrArg ENNReal.toReal e1).trans_le ((close_on N meets hL hk ball D).trans_eq ?_)
  exact congrArg (fun x => chain (stages F N) x.toReal) e2.symm
end Glaze.Game.Joined.Test
