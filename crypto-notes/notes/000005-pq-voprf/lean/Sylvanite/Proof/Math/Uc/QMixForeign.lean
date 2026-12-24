import Sylvanite.Proof.Math.Uc.QMixSuites
/-!
Lemmas for simulation when all keys are the adversary's: guarding leaves an environment that makes no keys unchanged,
the cost of the middle game with `u` zero, and the tolls of `QPrf.emptySim`.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge Nizk Quantum Wrap Suite QF Mix
open Sylvanite.Comp hiding pure

theorem guarded_eq {Q Leak α : Type} {R : Q → Type} (S : Scheme Q R Leak) {M : Model Q R} {free}
    {Z : Env M free Leak α} (h : Calls Z (fun | .key _ => 1 | _ => 0) 0) : guarded S Z = Z := by
  have : ∀ c : Channel, c.refs = [] → Prod.fst <$> wrap (Channel.guard S) Z c = Z := by
    unfold Calls at h
    induction Z with
    | pure a => intros; rfl
    | sample p k ih => exact fun c a => congrArg (Comp.sample p) (funext fun x => ih x (h.of_sample x) c a)
    | query x k ih =>
      intro c a
      obtain ⟨h0, hk⟩ := h.of_query
      have hk := fun r => ih r (by simpa using (hk r).mono (Nat.sub_le ..))
      rcases x with x | (_ | _ | _ | _ | _ | _ | _ | (_ | _ | ⟨j, r⟩))
      case inr.key => cases h0
      case inr.cli.finish =>
        have b : c.blocks (free := free) (.cli (.finish j r)) = false := by simp [Channel.blocks, a]
        simp only [wrap_eq, sim_query, wrapH, Channel.guard, b] at hk ⊢
        exact congrArg (Comp.query _) (funext fun r => hk r c a)
      all_goals exact congrArg (Comp.query _) (funext fun r => hk r _ a)
  exact this _ rfl

section Cost
variable {Q O Leak α β : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {S : Scheme Q R Leak} {D : Uc.Dummy S} {W : World Q R O} {Y : Engine M W Leak}
  {w : W.M.E ⊕ (Q ⊕ Point) → ℕ} {y b : ℕ} {p : Prices} (h : Priced Y w y (fun _ => True) b p)
  {out : Y.σ → Site → W.M.Prog (Option O)} {o cLoad cStart cFin u' qH qC qU qE qV qL qS qF : ℕ} {Z : Env (qrom R M) (fun _ => False) Leak α}
  (hD : FrontCosts D cLoad cStart cFin) (ho : ∀ s x, (out s x).Cost w o)
  (hZ : Bound Z qH u' qU qE qV qL qS qF) (hC : Calls Z wCorrupts qC)
include h hD ho hZ hC

theorem mid_zero (v lim) : (mid D Y v out 0 lim Z).Cost w
    (gamePrice p b S.nOut y o cLoad cStart cFin 0 qH qC qU qE qV qL qS qF) :=
  (((h.names _ _ trivial).sim h.access (fun _ e => by cases e)).bind (P' := fun _ => True) fun t e =>
    ((Paid.of (env_price hZ hC)).sim (I := (Ok (fun _ => True) S.nOut ·.2)) (h.step hD ho v _ lim) e).map
      fun _ _ => trivial).1.mono (by simp [gamePrice])

theorem midJ_zero (v lim) {j : List (S.CK × Bytes × List Bytes) → Comp Q R β} {cJ}
    (hj : ∀ l, l.length ≤ qS → (j l).QBound cJ) : (midJ D Y v out 0 lim Z j).Cost w
      (gamePrice p b S.nOut y o cLoad cStart cFin 0 qH qC qU qE qV qL qS qF + cJ * p.hash) := by
  have a := fun made t (e : Ok (fun _ => True) S.nOut t) => (Paid.of (env_price (S := S) (p := p) (y := y)
    (o := o) (cLoad := cLoad) (cStart := cStart) (cFin := cFin) hZ hC)).sim
    (I := (Ok (fun _ => True) S.nOut ·.2)) (h.step hD ho v made lim) (s := ({}, t)) e
  have b := fun made t => Ends.sim_measure (fun (s : Mid D × Mix.Low Y) (_ : Unit) => s.1.asked.length)
    (fun q s => (step_asked (out := out) v made lim q s).mono fun _ e _ => e)
    (Cost.mono_weight (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> exact le_rfl) hZ.start) ({}, t)
  refine (((h.names _ _ trivial).sim h.access (fun _ e => by cases e)).bind (P' := fun _ => True) fun t e =>
    Paid.bind (m := cJ * p.hash) ⟨(a [] t e).1, (a [] t e).2.and' (b [] t)⟩ fun o e =>
      (h.onOracle _ (.of (hj _ (by simpa using e.2 ()))) _ e.1.2).map fun _ _ => trivial).1.mono ?_
  simp [gamePrice]
end Cost

variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : ClientCfg P F} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) (ok : c.Ok)
  {M : Reg Bytes} {α : Type}

theorem empty_tolls : Tolls (QPrf.emptySim T M ℕ) (fun _ => True) 0 1 0 :=
  ⟨fun _ => ⟨.pure _ _, .triv _⟩, fun _ _ => ⟨.pure _ _, .triv _⟩,
    fun q s _ => ⟨((QPrf.emptySim_passes T M ℕ).upQuery q s trivial).1, .triv _⟩,
    fun q s _ => ⟨(QPrf.emptySim_passes T M ℕ).hashCost q s trivial, .triv _⟩, fun _ _ _ _ => ⟨.pure _ _, .triv _⟩⟩

end Sylvanite.Final.Uc
