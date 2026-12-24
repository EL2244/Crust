import Moulin.TQDef
import Moulin.TCoins
import Moulin.QRun
import Moulin.QEnv
/-! The game with a clock on the meaning of a quantum adversary: the strict verifier, the points of Env, the coins. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Prog Skel.Q E2E Fields MM Classical Orc
variable {code : Entry → Lang.Proc} {W : Num → Com} {G : Reg XQ Y} {C : Clock}

abbrev liftT {α : Type} (U : Orc α) : Prog (Timed XQ) Threshold.Ans α := (asXof U).mapQ .base
/-- The game on A with the verifier v. -/
noncomputable def playT (code : Entry → Lang.Proc) (W : Num → Com) (C : Clock) (v : Bytes → Bytes → Bytes → Orc (Option Bool))
    (A : Prog (Timed XQ) Threshold.Ans Forgery) : Orc Bool :=
  (A.via (ticking C (step (codeMachine code) W)) (start _, {})).bind fun r => wonT (codeMachine code) W C v r.1 r.2
theorem lift_tick {σ α : Type} (m : Machine XQ σ) (s : World σ × Time) (U : Orc α) : (liftT U).via (ticking C (step m W)) s = U.map (·, s) := by
  induction U with
  | ret a => rfl
  | ask p k ih =>
    simp only [liftT, asXof, Prog.mapQ, Prog.via, ticking, inner, later, step, Prog.bind, Prog.map] at ih ⊢
    simp only [ih]
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem den_tick {σ β : Type} (m : Machine XQ σ) (s : World σ × Time) (A : QP G (Timed XQ) Threshold.Ans Forgery)
    (fin : Forgery × World σ × Time → Orc β) : ((A.den liftT).via (ticking C (step m W)) s).bind fin =
      (readAll G.y0 G.pts).bind fun h => ((A.born h G.v0).via (ticking C (step m W)) s).bind fin := by
  unfold QP.den
  rw [pvia_bind, lift_tick, Orc.map_bind', prog_bind_assoc]
section
variable {N : Nat} (hC : ∀ e, ∃ n, n ≤ N ∧ (code e).cost = some n) (A : QP G (Timed XQ) Threshold.Ans Forgery) {q n : Nat}
  (hq : A.Budget (·.cost Cmd.isXof) 1 q) (hn : A.Budget (·.cost Cmd.isCall) 0 n)
theorem tick_cost (hC : ∀ e, ∃ n, n ≤ N ∧ (code e).cost = some n) (s) (c : Timed XQ) :
    Prog.Budget (fun _ => 1) (ticking C (step (codeMachine code) W) s c) (c.cost Cmd.isXof + N * c.cost Cmd.isCall) :=
  (ticking_budget (a := 1) (b := N) (fun w c => (Blk.step_budget _ W N (fun e _ _ => let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1) w c).mono
    (by omega)) s c).mono (by omega)
include hC hq hn
theorem strict_leT : ((playT code W C Fips.verify (A.den liftT)).run (lazy (univ Y)) []).Pr (·.1) ≤
    ((playT code W C Orc.strict (A.den liftT)).run (lazy (univ Y)) []).Pr (·.1) + 4 * ((q + N * n + 40 : Nat) : Rat) ^ 2 / 2 ^ 528 := by
  let sel : Forgery × World Lang.Store × Time → Option (Bytes × Bytes × Bytes) := fun r =>
    if r.2.1.flag then none else if (Calm W C r.2.2 ∨ ¬ r.2.1.NoGood W) ∧ r.2.1.Born (codeMachine code) r.1.1.nat ∧ ¬ r.2.1.Signed W r.1.1.nat r.1.2.1.nat then
      some (r.1.1.nat, r.1.2.1.nat, r.1.2.2.nat) else none
  have s2 : ((((A.den liftT).via (ticking C (step (codeMachine code) W)) (start _, {})).bind fun r => runsOut (sel r)).run
      (lazy (univ Y)) []).E (fun r => ind r.1) ≤ 4 * ((q + N * n + 40 : Nat) : Rat) ^ 2 / 2 ^ 528 := by
    have e : ((A.den liftT).via (ticking C (step (codeMachine code) W)) (start _, {})).bind (fun r => runsOut (sel r)) =
        ((A.via (ticking C (step (codeMachine code) W)) (fun _ => []) (start _, {})).bind fun r => .ofProg (runsOut (sel r))).den id := by
      rw [den_tick]
      unfold QP.den
      simp only [id, QP.born_bind_ofProg, QP.born_via]
    rw [e]
    have b : (A.via (ticking C (step (codeMachine code) W)) (fun _ => []) (start _, {})).Budget (fun _ => 1) 1 (q + N * n) :=
      QP.Budget.via (cq := 1 + N * 0) _ (tick_cost hC) (hq.add (hn.scale N)) _
    refine Rat.le_trans (none_leQ _ sel _ b) ?_
    rw [Rat.natCast_add (q + N * n) 40]
    have n0 : (0 : Rat) ≤ ((q + N * n : Nat) : Rat) := Rat.natCast_nonneg
    generalize ((q + N * n : Nat) : Rat) = x at *
    have p0 : (0 : Rat) ≤ ((2 : Rat) ^ 528)⁻¹ := by decide +kernel
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    generalize ((2 : Rat) ^ 400)⁻¹ = p at *
    have a := Rat.mul_nonneg n0 p0
    simp only [Rat.natCast_ofNat]
    grind
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 s2)
  unfold playT Dist.Pr
  rw [E_run_bind, E_run_bind, E_run_bind, ← E_add]
  refine E_mono _ fun r => ?_
  simp only [wonT, sel]
  split
  · simp [Prog.run, runsOut]
  · split
    · simp only [runsOut, Orc.strict, E_run_map]
      rw [← E_add]
      refine E_mono _ fun v => ?_
      rcases v.1 with _ | _ | _ <;> decide +kernel
    · simp [Prog.run, runsOut]
end
/-- The game with the strict verifier, where E and pad answer their points. -/
noncomputable def gameET (code : Entry → Lang.Proc) (W : Num → Com) (C : Clock) (E : Env) (pad : Orc.Pad) (A : QP G (Timed XQ) Threshold.Ans Forgery) :=
  ((recast G.y0 G.pt (fun y b => G.act ((Orc.known E pad (G.pt b)).getD y) b) (fun y b => by rw [G.pt_act, G.act_act])
    (fun _ _ => G.pt_act ..) A).via (fun s c => Orc.tr (Orc.answer id E pad) (ticking C (step (codeMachine code) W) s c)) (fun _ => [])
      (start _, {})).bind fun r => .ofProg (Orc.tr (Orc.answer id E pad) (wonT (codeMachine code) W C Orc.strict r.1 r.2))
variable (A : QP G (Timed XQ) Threshold.Ans Forgery)
theorem gameET_under (hA : Plain A) (E : Env) (pad : Orc.Pad) (O : XQ → Y) (g : Bool → Rat) :
    (under O ((gameET code W C E pad A).den id)).E g =
      (under (fun p => (Orc.answer id E pad p).elim id O) (playT code W C Orc.strict (A.den liftT))).E g := by
  have m : ∀ b, G.pt b ∈ G.pts := fun b => List.mem_map.2 ⟨b, G.all b, rfl⟩
  rw [playT, den_tick, under_bind, gives_under (gives_read ..), ← under_tr, Orc.tr, LazyTools.subst_bind, LazyTools.subst_via]
  unfold QP.den gameET
  rw [id, under_bind, gives_under (gives_read ..), QP.born_bind_ofProg, QP.born_via,
    born_recast (h := Br.rd G.y0 (fun p => (Orc.answer id E pad p).elim id O) G.pts) (fun b => by
      rw [Br.rd_mem _ _ (m b), answer_elim]
      exact congrArg (fun y => G.act ((Orc.known E pad (G.pt b)).getD y) b) (Br.rd_mem _ _ (m b))) hA]
  rfl
theorem env_leT (hA : Plain A) : ((playT code W C Orc.strict (A.den liftT)).run (lazy (univ Y)) []).Pr (·.1) ≤
    (envLaw.E fun E => Orc.goodPads.E fun pad => val (univ Y) [] (gameET code W C E pad A)) + 1 / 2 ^ 279 := by
  refine Rat.le_trans (Orc.env_le id (fun _ _ h => h) (playT code W C Orc.strict (A.den liftT)) ind (test_ind id))
    (Rat.add_le_add_right.2 (E_mono _ fun E => E_mono _ fun pad => ?_))
  exact Orc.lazy_le_of_under Orc.univY_ne _ ((gameET code W C E pad A).den id) [] ind ind fun O _ =>
    le_of_eq' ((under_tr ..).trans (gameET_under A hA E pad O ind).symm)
theorem gameET_budget {N : Nat} (hC : ∀ e, ∃ n, n ≤ N ∧ (code e).cost = some n) {q n : Nat} (hq : A.Budget (·.cost Cmd.isXof) 1 q)
    (hn : A.Budget (·.cost Cmd.isCall) 0 n) (E : Env) (pad : Orc.Pad) : (gameET code W C E pad A).Budget (fun _ => 1) 1 (q + N * n + 2 ^ 10) := by
  unfold gameET
  refine QP.Budget.bind (QP.Budget.via (c := fun c : Timed XQ => c.cost Cmd.isXof + N * c.cost Cmd.isCall) (cq := 1 + N * 0) _
    (fun w c => Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) (tick_cost hC w c)) (recast_budget (hq.add (hn.scale N))) _) fun r =>
    QP.Budget.ofProg (Orc.budget_tr (fun _ _ _ => Nat.le_refl 1) ?_)
  unfold wonT
  split
  · trivial
  · split
    · exact Orc.budget_map (Orc.budget_map ((Orc.verify_budget ..).mono (by decide)) _) _
    · trivial
theorem gameET_le (hW : ∀ d, (W d).Fit) (hA : Plain A) (E : Env) (pad : Orc.Pad) :
    runP (onto askP ((gameET code W C E pad A).den id)) ind ≤ runP (gameT code W C E pad (A.den liftT)) ind := by
  refine Rat.le_trans (runP_le _ (onto (askE E pad) (playT code W C Orc.strict (A.den liftT))) ind ind fun Ω => le_of_eq' ?_) ?_
  · rw [under_onto (O := fun p => (route p).2 (Ω (route p).1)) (f := askP) (fun _ => rfl), gameET_under A hA,
      under_onto (gives_askE Ω E pad)]
    rfl
  · rw [playT, Blk.onto_bind, Blk.onto_via, Blk.onto_ticking]
    unfold runP gameT
    exact Blk.coins_time hW C E pad (A.den liftT) (fun r => wonT (codeMachine code) W C Orc.strict r.1 r.2) _ _ [] [] (fun _ _ => rfl)
      fun _ _ _ => ⟨rfl, rfl⟩
end Threshold.Moulin
