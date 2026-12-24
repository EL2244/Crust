import Selection.Proof.Single.Defer
import Selection.Proof.Single.Cond
/-! The games of the statement in terms of `Signer.value`. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} {α : Type} (f : S.Others) (sim : S.Simulator) (pk : S.PK)

def simSrc : P0 S.Session := ev f (S.simSession sim pk)

theorem run_programming (A : Prog S.PreSig α) (s : Programming S) (c : Cache S) (F : α → Rest S → Rat) :
    (run f (A.simulate (S.programming sim pk) s) c).expect (fun r => F r.1.1 (r.1.2.book, r.2)) =
      (A.simulate (whole f fun _ => simSrc f sim pk).serve (s.waiting, s.sessions, s.book, c)).expect
        fun x => F x.1 x.2.2.2 := by
  induction A generalizing s c with
  | pure a => rfl
  | unif n k ih =>
    simp only [simulate_unif, run, expect_unif]
    exact avg_congr fun i => ih i s c
  | query q k ih =>
    simp only [simulate_query, run_bind, expect_bind, ih]
    cases q with
    | fn q =>
      simp only [programming, Signer.serve, whole, booked, inRom, bind_eq, pure_eq, run_bind, run_pure, expect_bind,
        expect_pure]
    | pre =>
      simp only [programming, Signer.serve, whole, booked, bind_eq, pure_eq, run_bind, run_pure, expect_bind,
        expect_pure]
      cases s.waiting.head? with
      | none => simp only [Option.elim, run_others, expect_bind, expect_pure]; rfl
      | some t => rfl
    | fin j μ =>
      simp only [programming, Signer.serve]
      cases s.sessions.getD j none with
      | none => rfl
      | some t =>
        simp only [Option.elim, whole, booked, inRom, bind_eq, pure_eq, run_bind, run_pure, expect_bind, expect_pure]

theorem prob_pre (A : S.PreForger) : S.probROM f (S.preGame A) = (ev f S.gen).expect fun k =>
    (run f ((A k.1).simulate (S.preOracles k.1 k.2) {}) {}).expect fun r => win f k.1 r.1.2.signed r.2 r.1.1 := by
  simp only [probROM_eq, preGame, bind_eq, pure_eq, run_bind, run_others, run_pure, expect_bind, expect_pure, win]
  simp

noncomputable def accepted (out : Bits × S.Signature) (r : Rest S) : Rat :=
  (run f (S.check pk out.1 out.2) r.2).expect fun x => ind (x.1 = true)

theorem prob_nma (A : S.PreForger) : S.probROM f (S.nmaGame (S.nmaForger sim A)) = (ev f S.gen).expect fun k =>
    (whole f fun _ => simSrc f sim k.1).value (A k.1) [] ({}, {}) (accepted f k.1) := by
  simp only [probROM_eq, nmaGame, nmaForger, bind_eq, pure_eq, run_bind, run_others, run_pure, expect_bind, expect_pure]
  exact congrArg _ (funext fun k => run_programming f sim k.1 (A k.1) _ _ (accepted f k.1))

theorem ev_vec (p : Prog S.O α) (n : Nat) : ev f (vec p n) = vec (ev f p) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vec, ev_bind, ih]; rfl

def session (triple : Option S.Ch → Prog S.O S.Triple) : P0 S.Session :=
  (uniformRow S).bind fun R => (ev f (S.sel R)).bind fun ch => (ev f (triple ch)).bind fun t => .pure (R, t)

theorem ev_session (triple : Option S.Ch → Prog S.O S.Triple) :
    ev f ((vec (bits S.h) S.c).bind fun R => (S.sel R).bind fun ch => (triple ch).bind fun t => .pure (R, t)) =
      session f triple := by
  simp only [ev_bind, ev_vec]; rfl

theorem simSrc_eq : simSrc f sim pk = session f (sim pk) := ev_session f (sim pk)

theorem prob_zk (A : S.PreForger) (triple n) :
    S.probOthers f (S.zkGame triple n (S.distinguisher sim A)) = (ev f S.gen).expect fun k =>
      (vec (session f (triple k.1 k.2)) n).expect fun v =>
        (whole f fun _ => simSrc f sim k.1).value (A k.1) v.toList ({}, {}) (winOrBad f k.1) := by
  simp only [probOthers_eq, zkGame, distinguisher, Scheme.winOrBad, bind_eq, pure_eq]
  rw [ev_bind, expect_bind]
  refine congrArg _ (funext fun k => ?_)
  rw [ev_bind, expect_bind, ev_vec, ev_session]
  refine congrArg _ (funext fun v => ?_)
  rw [ev_bind, expect_bind, ev_simulate]
  refine Eq.trans ?_ (run_programming f sim k.1 (A k.1) { waiting := v.toList } {} (winOrBad f k.1))
  simp only [run_bind, run_pure, expect_bind, expect_pure, winOrBad, ev, lift_pure]
  simp

end Selection.Single
