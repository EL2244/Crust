import Common.Hops.Proof.LawVal
import MoulinUnaided.Proof.Box.TopLink
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Shared.Games Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem keeps_below (ν : (z : Empty) → PMF (Nothing z)) (p : Boxed α) (T) : (below p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem sim_run (A : Attacker G Claim) :
    (sim G).run A () = (fun r => Sim.last r.1 r.2) <$> (A ()).serve Sim.answer .init := by
  have : (sim G).run A () = aside (sim G).ν (below ((fun r => Sim.last r.1 r.2) <$> (A ()).serve Sim.answer .init)) := by
    rw [below, via_map, via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_below _ _ _)).trans ?_
  rw [Functor.map_map]
  exact id_map _
theorem play_sim (A : Attacker G Claim) :
    play (pure ((), [])) (Moulin.Proof.Box.answer G.caps (step G.caps)) Moulin.Proof.Box.verdict ((sim G).run A) =
      play (pure ((), Duo.init)) bothSim (fun o D => Moulin.Proof.Box.verdict (Sim.last o D.1) D.2) A := by
  have nest : (bothSim : (x : Call G) → _) = Law.nest Sim.answer (Moulin.Proof.Box.answer G.caps (step G.caps)) := rfl
  simp only [play, pure_bind, sim_run, nest, Duo.init, Law.serve_serve, map_eq_pure_bind, serve_bind,
    LawfulMonad.bind_assoc]
  rfl
theorem plus_init (O : Table) (n : Noises G) : (Duo.init : Duo G).plus O n = .init := by
  simp [Duo.plus, Duo.init, Sim.init, State.init]; rfl
theorem budget_init : (((State.init : State G).budget : ℝ≥0∞) * unit).toReal = checks G := by
  simp only [State.budget, State.init, checks, unit, List.length_nil, Finset.range_zero, Finset.sum_empty, List.map_nil,
    List.sum_nil, Nat.sub_zero, add_zero, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_pow, div_eq_mul_inv]
  push_cast; ring
theorem unit_ne_top : unit ≠ ⊤ := ENNReal.inv_ne_top.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 Moulin.prime_P.ne_zero))
theorem couples_all (plain : CouplesPlain) (make : CouplesMake) (batch : CouplesBatch) (hand : CouplesHand)
    (net : CouplesNet) (wave : CouplesWave) : Always fun _ O D => ∀ x, Couples O D x := fun G O D ok f x => by
  cases x with
  | ora z => exact (plain G O D ok f).1 z
  | toss ρ v => exact (plain G O D ok f).2.1 ρ v
  | look => exact (plain G O D ok f).2.2
  | keygen N => exact make G O D ok f N
  | batch P key nb x => exact batch G O D ok f P key nb x
  | reshare P key N => exact hand G O D ok f P key N
  | net r j x => exact (net G O D ok f).1 r j x
  | relay r j L => exact (net G O D ok f).2 r j L
  | turn c x => exact (wave G O D ok f).1 c x
  | unpad c => exact (wave G O D ok f).2 c
theorem keeps_all (gate : KeepsGate) (net : KeepsNet) (wave : KeepsWave) : Always fun _ O D => ∀ x, Keeps O D x :=
  fun G O D ok f x => by
  obtain ⟨a, b, c, d, e, g⟩ := gate.2 G O D ok f
  cases x with
  | ora z => exact a z
  | toss ρ v => exact b ρ v
  | look => exact c
  | keygen N => exact d N
  | batch P key nb x => exact e P key nb x
  | reshare P key N => exact g P key N
  | net r j x => exact (net G O D ok f).1 r j x
  | relay r j L => exact (net G O D ok f).2 r j L
  | turn c x => exact (wave G O D ok f).1 c x
  | unpad c => exact (wave G O D ok f).2 c
instance (z : Ora) : Countable z.Ans := by cases z <;> infer_instance
theorem simulated_of : Joined := by
  intro plain make batch hand net wave gate knet kwave same stays pays ends G A ok
  have fix (O : Table) : fixed O (play (pure ((), .init)) answer (verdict Unmet) A) true ≤
      1 * fixed O (play (pure ((), Duo.init)) bothSim (fun o D => Moulin.Proof.Box.verdict (Sim.last o D.1) D.2) A) true +
        fixed O (pure false : X Bool) true + (State.init : State G).budget * unit := by
    have := link (h := fun x s => fixed O (answer x s)) (b := fun x D => fixed O (both x D))
      (b' := fun x D => fixed O (bothSim x D)) (κ := fun D => (unif (Noises G)).map (D.plus O)) (Inv := (·.Facts O))
      (Done := Duo.Found) (bud := fun D => D.1.s.budget) (c := fun x D => D.1.s.lawCost x)
      (c' := fun x D => D.1.s.checkCost x) (u := unit) (fin := fun o s => fixed O (verdict Unmet o s) true)
      (fin' := fun o D => fixed O (Moulin.Proof.Box.verdict (Sim.last o D.1) D.2) true) (fun _ _ => PMF.coe_le_one ..)
      (fun o D f => by rw [avg_map]; exact mean_le _ fun n _ => ends.1 G O D ok f o n)
      (fun x D F f hF => by simp only [avg_map]; exact couples_all plain make batch hand net wave G O D ok f x F hF)
      (fun x D f => keeps_all gate knet kwave G O D ok f x)
      (fun x D f => pays G O D ok f x) (fun x D f => (same G O D ok f x).imp_right (congrArg _))
      (one_le_val (fun x D => stays G O D x) fun o D d => (ends.2 G O D o d).ge) (A ()) .init (gate.1 G O)
    rw [avg_map] at this
    rw [show Duo.plus O Duo.init = fun _ => State.init from funext (plus_init O), Function.comp_def, avg_const] at this
    rw [play, play, pure_bind, pure_bind, fixed_run,
      fixed_run O bothSim (fun o D => Moulin.Proof.Box.verdict (Sim.last o D.1) D.2), one_mul]
    exact this.trans (add_le_add_left le_self_add _)
  have := (@fixes _ _ _ _ _ _ _ Ora.law (pure ((), State.init)) answer (verdict Unmet) A).2.2 _ _ _ 1 _ ENNReal.one_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) unit_ne_top) fix
  rw [game, Moulin.Proof.Box.signs, chance_on, chance_on, play_sim, ← budget_init]
  simpa [lazy_pure] using this
end MoulinUnaided.Box
