import Graupel.Adaptive.Quantum.Proof.JoinSteps
/-! # The join under the rules with steady oracle calls: padded messages are formed from sums -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open scoped ENNReal
namespace Join
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool)

theorem goals (G : Scene E) (x : Call E) : G.Goal x := by
  cases x with
  | ora q =>
    by_cases c : ∃ tid L p, q = .inl (.coin tid L p)
    · obtain ⟨_, _, _, rfl⟩ := c; exact Scene.goal_coinOracle _ _ _
    · exact G.goal_oracle q fun tid L p e => c ⟨tid, L, p, e⟩
  | coin => exact G.goal_coin _ _ _
  | reveal => exact G.goal_reveal _ _ _
  | toss => exact Scene.goal_toss _ _ _
  | bind => exact G.goal_bind _ _
  | fix => exact G.goal_fix _ _ _
  | ask => exact G.goal_ask _ _ _ _ _
  | settle => exact Scene.goal_settle _ _
  | bare => exact G.goal_bare _ _
  | «unseal» => exact G.goal_unseal _ _ _
  | emit => exact G.goal_emit _ _
  | steer => exact Scene.goal_steer _ _ _ _
  | tell => exact Scene.goal_tell _ _ _
  | close => exact Scene.goal_close _ _ _ _
  | mark => exact G.goal_mark _
  | sync => exact Scene.goal_sync _ _ _ _
  | finish => exact G.goal_finish
theorem worth (n1 : 1 ≤ n) (g junk) (B) :
    (Game.fix (idealPads F n N rel) (seen g junk)).worth B ≤ (((Sums.sums E n rel).fix (lowT g)).under (eager F n N) (ownT g)).worth B := by
  let G (κ) : Scene E := ⟨F, n, N, κ, g, junk⟩
  let M := (Sums.sums E n rel).fix (lowT g)
  have host (κ x t) : M.host x (κ, t) = ((G κ).sums x t).map fun r => (r.1, κ, r.2) := by
    rw [Scene.sums, ← low_eq, ← fixed_map]; exact Up.host_on ..
  have lift (κ) {α : Type} (p : Below α) (t) : lawWith (Up.beside (ownT g) M.host) p (κ, t) =
      (lawWith (G κ).right p t).map fun r => (r.1, κ, r.2) := by
    refine (lawWith_abs (κ, ·) (fun y t => ?_) p t).symm
    rcases y with x | z
    · exact (host ..).symm
    · exact (PMF.pure_map ..).trans (by rw [← own_eq]; rfl)
  have fin (o κ m w v) : ∃ d : Bool, (d → ¬ Dead m w) ∧ (Game.fix (idealPads F n N rel) (seen g junk)).fin o (κ, m, w, v) =
      PMF.pure (forgesV (G κ).top κ.1.table o (if rel then m.freed else m.mus) && d) true :=
    ⟨_, fun c d => let c := @of_decide_eq_true _ (_) c; d.elim c.1 fun d => d.elim c.2.1 c.2.2.1,
      congrArg (· true) ((fixed_raise (G κ) _).trans ((G κ).L.map _ (run_forges (G κ).left_top ..)))⟩
  refine worth_le _ _ (fun (s : Dealt × Memory E × Bare E × Cache) (t : (Table × Memory E × Store E × Cache) × Dealt × Scene.Low) =>
    ∃ l u v, t = ((.above s.1.1.table, { s.2.1 with freed := l }, u, s.2.2.2), s.1, v) ∧ (G s.1).Inv s.2.1 (noted s.2.2.1) u v)
    (fun s : Dealt × Memory E × Bare E × Cache => Dead s.2.1 s.2.2.1) ?_ ?_ ?_ ?_ ?_ B
  · intro x ⟨κ, m, w, v⟩ d r u
    have e : (Game.fix (idealPads F n N rel) (seen g junk)).host x (κ, m, w, v) = _ := (fixed_raise (G κ) _).trans (fixed_map ..)
    obtain ⟨r', u', rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ u)
    exact dead_stays (G := G κ) x d v r' u'
  · intro o ⟨κ, m, w, v⟩ d
    obtain ⟨b, c, e⟩ := fin o κ m w v
    rw [e, Bool.eq_false_iff.2 fun h => c h d, Bool.and_false]
    exact PMF.pure_apply_of_ne false true nofun
  · let top (z : Top) := g (.top z)
    have e (κ : Dealt) : (Game.fix (idealPads F n N rel) (seen g junk)).first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
        .pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, .start (.start, fun _ => none, 0) (), 0) := by
      refine (fixed_raise (G κ) _).trans ((fixed_map ..).trans ((congrArg (PMF.map _) ((fixed_bind ..).trans rfl)).trans ?_))
      exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))))
    have e' : M.first = (fixed top (Two.Up.start engine)).bind fun κ => (unif _).bind fun a =>
        .pure (κ.table.toPublic, (κ, shares n (ringElement κ.x') a), .start, []) := (Up.first_on ..).trans ((fixed_bind ..).trans rfl)
    obtain ⟨κ₀, -⟩ := (fixed top (Two.Up.start engine)).support_nonempty
    rw [e (κ₀, 0)]
    show Sim _ _ (M.first.bind _)
    rw [e']
    refine Sim.congr (Sim.draw _ fun κ u => Sim.congr (Sim.draw _ fun a _ => ?_) rfl (PMF.bind_bind ..)) rfl (PMF.bind_bind ..)
    let κ' : Dealt := (κ, shares n (ringElement κ.x') a)
    have r := ((G κ').R (.start, [])).map (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, (0 : Cache)))
      (((G κ').R (.start, [])).seq ((G κ').right_top _ (.inr (.a κ.table.rho))) (f := fun A => Wide.top (.inr (.main κ.table.seed)) >>= fun a =>
      Wide.top (.inr (.sub κ.table.seed)) >>= fun a' => pure (κ.table.toPublic, Table.above ⟨κ.table.toPublic, A, a, a'⟩, (Memory.start : Memory E),
        (⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩ : Store E)))
      (((G κ').R _).seq ((G κ').right_top ..) (((G κ').R _).seq ((G κ').right_top ..) (((G κ').R _).ret _))))
    refine Sim.congr (Sim.pure ?_) rfl ((PMF.pure_bind ..).trans ((congrArg (PMF.map _) ((lift κ' _ _).trans ((congrArg (PMF.map _) r).trans
      (PMF.pure_map ..)))).trans (PMF.pure_map ..)))
    exact .inr ⟨rfl, [], _, _, congrArg (fun T => ((Table.above T, _), _)) (start_table u), (G κ').inv_start n1⟩
  · rintro x ⟨κ, m, w, v⟩ _ ⟨l, s, t, rfl, z⟩ d
    refine Sim.congr (Sim.map (f := fun r => (r.1, κ, r.2)) (f' := fun r => (r.1.1, (.above κ.1.table, r.1.2), κ, r.2))
      (Sim.mono (step (l := l) (goals (G κ)) x z d v) ?_))
      ((fixed_raise (G κ) _).trans (fixed_map ..)) ?_
    · rintro ⟨_, m', w', v'⟩ ⟨⟨r, _, s', _⟩, t'⟩ (h | ⟨h, ⟨f, rfl⟩, rfl, z⟩)
      exacts [.inl h, .inr ⟨h, f, s', t', rfl, z⟩]
    refine (congrArg (PMF.map _) ((lift κ _ t).trans (congrArg (PMF.map _) (lawWith_map ..)))).trans ?_
    exact (congrArg (PMF.map _) (PMF.map_comp ..)).trans (PMF.map_comp ..)
  · rintro o ⟨κ, m, w, v⟩ _ ⟨l, s, t, rfl, z⟩ -
    obtain ⟨b, -, e⟩ := fin o κ m w v
    have e' : fixed (G κ).low _ = _ := run_forges (G κ).low_top κ.1.table o (if rel then t.2 else t.1.mus)
    rw [← low_eq] at e'
    refine e.trans_le (le_of_le_of_eq ?_
      ((val_ret ..).trans ((Up.fin_on ..).trans (congrArg (· true) e'))).symm)
    by_cases c : forgesV (G κ).top κ.1.table o (if rel then m.freed else m.mus)
    · rw [forgesV_mono (l' := if rel then t.2 else t.1.mus) (by cases rel; exacts [z.flags.mus, z.flags.freed]) c, PMF.pure_apply_self]
      exact PMF.coe_le_one ..
    · rw [Bool.eq_false_iff.2 c, Bool.false_and, PMF.pure_apply_of_ne false true nofun]; exact zero_le
/-- The tables of both games in one table. -/
def left : Up.Part (idealPads F n N rel) Joint.law :=
  ⟨(leftTables F n N rel).e, (leftTables F n N rel).m, (leftTables F n N rel).inj, (leftTables F n N rel).law⟩
def right : Up.Part ((eager F n N).comp (Sums.sums E n rel)) Joint.law :=
  ⟨(rightTables F n N rel).e, (rightTables F n N rel).m, (rightTables F n N rel).inj, (rightTables F n N rel).law⟩
end Join
theorem joins : Joins := fun E F n N rel B n1 _ _ => by
  beta_reduce
  rw [← chance_comp]
  refine Up.compare' (Join.left F n N rel) (Join.right F n N rel) B B fun g => ?_
  convert Join.worth F n N rel n1 (fun z => g (.inl z)) (fun x => g (.inr x)) B using 2
  · congr 1; funext z; rcases z with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  · refine (Up.fix_comp ..).trans (congrArg₂ (fun a b => ((Sums.sums E n rel).fix a).under (eager F n N) b) (funext fun z => ?_) (funext fun z => ?_))
    · rcases z with _ | _ <;> rfl
    · cases z <;> rfl
end Graupel.Falls.Wide.Steady
