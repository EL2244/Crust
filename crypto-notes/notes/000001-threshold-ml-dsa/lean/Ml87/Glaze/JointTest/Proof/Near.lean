import Ml87.Glaze.JointTest.Statement.Near
import Ml87.Glaze.JointTest.Proof.NearCarry
import Ml87.Glaze.JointTest.Proof.Forges
-- A copy of `JointTest.Proof.Near`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # The simulator draws from the tilted distribution at most once in an attempt -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Function Classical Test
open Finset hiding image
variable {T : Test} {t : T.Team → T.Entries → Chal → PMF (T.Toss × ℤ)} {s : ℝ}

/-- An attempt owes `s` until its toss. -/
def untossed (s : ℝ) : Option T.Plan → ℝ
  | none => s
  | some z => if z.tossed = none then s else 0
theorem picking_over (A : T.Team) (k : Public) :
    ∃ b, T.picking A k = b ∧ (T.retilt t).picking A k = b ∧ Leaves (fun r => ∀ p ∈ r.1, Fit p.2) b := by
  refine ⟨_, rfl, rfl, ?_⟩
  unfold Test.picking
  generalize (challenges call : _ → OnBall _) = b
  refine leaves_seq (leaves_all _) fun x _ => leaves_seq (leaves_all _) fun y _ => leaves_seq (leaves_all _) fun c _ p hp => ?_
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact pick_fit _ _ hj
theorem fake_over (s0 : 0 ≤ s) (near : ∀ B e c, Fit c → statDist (t B e c) (T.tilted B e c) ≤ s) (o : T.Open) (L : ℕ) (k : Public)
    (x : T.Act) (z : T.Plan) (h : z.toSeen.Allows x) : ∃ δ, Within δ ((fun r => (r.1, r.2.over t)) <$> T.fake o L k x z)
      ((fun r => (x.under t (· × Writes) r.1, r.2)) <$> (T.retilt t).fake o L k (x.over t) (z.over t)) ∧
      Leaves (fun r => δ + untossed s (some r.2) ≤ untossed s (some z)) (T.fake o L k x z) := by
  cases x with
  | start A => exact h.elim
  | toss e =>
    have last (z' : T.Plan) (a : z'.tossed ≠ none) : s + untossed s (some z') ≤ untossed s (some z) := by
      simp [untossed, a, h.1]
    refine ⟨s, ?_, ?_⟩
    · simp only [fake, Act.over]
      by_cases c : z.shown ≠ none
      · rw [if_pos c, if_pos (show (z.over t).shown ≠ none from c)]
        exact (Within.refl _).mono s0
      · obtain ⟨b, e1, e2, l⟩ := picking_over (t := t) z.team k
        rw [if_neg c, if_neg (show ¬ (z.over t).shown ≠ none from c), e1, show (T.retilt t).picking (z.over t).team k = b from e2]
        refine Within.map_after l fun ⟨p, y⟩ hp => .map_sample ?_ fun _ => rfl
        cases p with
        | none => exact (statDist_self _).le.trans s0
        | some p => exact (statDist_comm _ _).trans_le (near _ _ _ (hp p rfl))
    · rw [fake]; split_ifs
      · exact fun ω => last { z with tossed := some (e, ω) } (by simp)
      · generalize T.picking z.team k = pk
        refine leaves_seq (leaves_all pk) fun ⟨p, y⟩ _ => leaves_seq (leaves_all (sample _)) fun ⟨ω, v⟩ _ => ?_
        exact last { z with tossed := some (e, ω), ahead := some ⟨p, y, v⟩ } (by simp)
  | draw i tw => exact ⟨0, .refl _, fun _ => (zero_add _).le⟩
  | last i tw msg shift =>
    refine ⟨0, .of_eq ?_, leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => (zero_add _).le⟩
    simp only [fake, Act.over]
    exact map_seq_eq _ fun _ => map_seq_eq _ fun _ => rfl
  | score i c =>
    refine ⟨0, .of_eq ?_, ?_⟩
    · simp only [fake, Act.over]
      exact map_ite_eq .rfl (map_seq_eq _ fun _ => rfl) rfl
    · rw [fake]; split_ifs
      · exact leaves_seq (leaves_all _) fun _ _ => (zero_add _).le
      · exact (zero_add _).le
  | release π => exact ⟨0, .refl _, (zero_add _).le⟩
theorem forger_over (s0 : 0 ≤ s) (near : ∀ B e c, Fit c → statDist (t B e c) (T.tilted B e c) ≤ s) (N : Counts)
    (A : T.Player (Bytes × Sig)) (o : T.Open) (k : Public) :
    Within (N.a * s) (T.forger N A o k) ((T.retilt t).forger N (A.over t) o k) := by
  have run := within_serve (H := simHost (T.bare o N) k) (H' := fun x u => (Test.carry t x).serve (simHost ((T.retilt t).bare o N) k) u)
    (fun u => (carried (Plan.over t) u.1, u.2)) (fun u => Low N u.1.1) (fun u => owing N (untossed s) u.1.1)
    (fun u => sum_nonneg fun a _ => by unfold untossed; split; exact s0; split_ifs; exacts [s0, le_rfl]) (fun x u low => by
      rcases x with x | y | ⟨a, x⟩
      · refine ⟨0, .of_eq ?_, leaves_seq (leaves_all _) fun _ _ => ⟨low, (zero_add _).le⟩⟩
        rw [Test.carry, serve_call]
        simp only [simHost, Functor.map_map]
      · exact ⟨0, .refl _, low, (zero_add _).le⟩
      · obtain ⟨δ, w, l⟩ := route_over (F := (· × Writes)) t (Plan.over t) (untossed s) (seen := (·.toSeen)) (seen' := (·.toSeen))
          (fun _ => rfl) (new := fun A => { team := A }) (new' := fun A => { team := A }) (fun _ => rfl) (fun _ => by simp [untossed])
          (no := fun x => (x.refuse, [])) (no' := fun x => (x.refuse, [])) (fun x => by cases x <;> rfl) (run := T.fake o N.L k)
          (run' := (T.retilt t).fake o N.L k) (fake_over s0 near o N.L k) a x u.1 low
        refine ⟨δ, ?_, leaves_seq (leaves_via l _) fun r h => leaves_seq (leaves_all _) fun _ _ => h⟩
        have := (w.via fun ct => (call (List.ofFn ct) : P Out)).before fun r => do pure (r.1.1, r.2, ← record k.pk r.1.2 u.2)
        rw [Test.carry, serve_map, serve_call]
        simp only [via_map, bind_map_left, simHost, _root_.map_bind, map_pure] at this ⊢
        cases x <;> exact this) (A o) ((fun _ => none, 0), [], fun _ => none) fun _ _ => rfl
  have := run.map Prod.fst
  rw [Functor.map_map, ← serve_via] at this
  exact this.mono (by simp [owing, untossed])
theorem forgesNear : ForgesNear := by
  intro T t s good n N deal pass R A q m meets s0 near hL hR calls
  refine (forgery_over t N _ A).trans ((forges (T.retilt t) good n N deal pass R (A.over t) q m meets hL hR (calls_over t calls)).trans ?_)
  have le : keyOnly (deal.map fun d => (T.seen d.1, d.2)) ((T.retilt t).forger N (A.over t)) ≤
      keyOnly (deal.map fun d => (T.seen d.1, d.2)) (T.forger N A) + N.a * s :=
    (Within.pr (.draw _ fun a => .draw _ fun d => (forger_over s0 near N A _ _).before _)).2
  have x0 : 0 ≤ keyOnly (deal.map fun d => (T.seen d.1, d.2)) ((T.retilt t).forger N (A.over t)) := ENNReal.toReal_nonneg
  obtain ⟨hk, hZ, hα, hM, -⟩ := meets.ranges
  have hf := one_le_loopFactor meets hL
  have R0 : 0 ≤ R := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})) (not_le.1 c).le
    linarith
  have : 0 ≤ 1 - 1 / n.α := sub_nonneg.2 ((div_le_one (by linarith)).2 hα.le)
  gcongr
end JointTest.Proof
