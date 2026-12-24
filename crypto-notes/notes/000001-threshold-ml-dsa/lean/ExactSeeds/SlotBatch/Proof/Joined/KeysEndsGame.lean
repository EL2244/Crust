import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsTools
/-! # Many keys: the game over the ideal step -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash frontBy sampler)
open scoped ENNReal

namespace Ends
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
variable (S) in
/-- The two simulators over the ideal step. -/
abbrev stacked : Env S.E.Call (Call.Ans S.E) :=
  (Prep.Key.simulated S.π.link S.K.reading S.K.expandA S.π.matching S.X).served
    (frontBy S.X S.π.matching (sampler S.K.tools)) (Bench.start S).sim
variable (S) in
abbrev ideal := Prep.Key.step S.X S.π.matching S.K.reading S.K.expandA

/-- The ideal step as a program for each call. -/
def plain : (c : Ask S) → Prep.Key.State S.E → Prog S.E.Hash (Hash.Ans S.E) (Told S c × Prep.Key.State S.E)
  | .inl c, (s, v) => (fun a => (a.1, a.2, v)) <$> SeedEngine.Setting.user S.X c s
  | .inr c, d => Prep.Key.generating S.π.matching S.K.reading S.K.expandA c d
theorem base_none (k : ℕ) (z : Ask S) (d : Desk S × Tape S) :
    (base none k z d).map (fun r => (r.1, r.2.1.1, r.2.2)) = (ideal S).answer z (d.1.1, d.2) := by
  obtain ⟨⟨⟨s, v⟩, l⟩, T⟩ := d
  refine (under_abs (ro (Hash.law S.E)) (k := stepWith none k) (k' := plain) (fun d : Desk S => d.1) (x := z)
    (s := ((s, v), l)) ?_ T).trans (by rcases z with c | c <;> rfl)
  rcases z with c | c
  · simp only [stepWith, plain, Functor.map_map]
  · simp only [stepWith, plain]
    split
    · rename_i h
      have e : (if l.length = k then update v h.choose none else v) = v := by
        split
        · exact update_eq_self_iff.2 h.choose_spec.2.1.symm
        · rfl
      simp only [e, Functor.map_map]
      exact id_map _
    · simp only [Functor.map_map]
      exact id_map _
theorem stacked_answer (c : S.E.Call) (u : Upper S) (d : Prep.Key.State S.E × Tape S) :
    (stacked S).answer c (u.1, u.2, d) =
      (lawWith (ideal S).answer (layers c u) d).map fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2) := by
  refine Eq.trans ?_ ((congrArg (PMF.map _) (lawWith_serve _ _ _ _)).trans (PMF.map_comp _ _ _)).symm
  refine congrArg (PMF.map _) (congrArg (lawWith · _ _) (?_ : (Prep.Key.simulated S.π.link S.K.reading S.K.expandA
    S.π.matching S.X).answer = _))
  funext x u
  rcases x with x | x <;> rfl

variable (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool)
/-- The state of the game, from the state of the host `left`. -/
def seen (y : Upper S × Ground (worlds S H C cap strong)) : S.Worlds × (stacked S).σ :=
  (y.2.2.1, y.1.1, y.1.2, y.2.1.1.1, y.2.1.2)
theorem down_left (c : S.Down) (y : Upper S × Ground (worlds S H C cap strong)) :
    (under (low (worlds S H C cap strong) none 0) upper c y).map (fun r => (r.1, seen H C cap strong r.2)) =
      under (stacked S).answer (both call (apart H C)) c (seen H C cap strong y) := by
  obtain ⟨u, d, w, hit⟩ := y
  rcases c with c | ⟨kid, key, x⟩
  · have e := upper_engine (low (worlds S H C cap strong) none 0) (·.1) (·.2.1) none 0
      (fun z u => by simp only [low, PMF.map_comp]; rfl) c u (d, w, hit)
    have e' := congrArg (PMF.map fun r => (r.1, ((r.2.2.2, r.2.1.1, r.2.1.2, r.2.2.1.1.1, r.2.2.1.2) :
      S.Worlds × (stacked S).σ))) e
    rw [PMF.map_comp, PMF.map_comp] at e'
    refine e'.trans ?_
    have a := lawWith_abs (h := base none 0) (fun d : Desk S × Tape S => (d.1.1, d.2)) (base_none 0) (layers c u) d
    have b := (stacked_answer c u (d.1.1, d.2)).trans ((congrArg (PMF.map _) a.symm).trans (PMF.map_comp _ _ _))
    simp only [under, both, lawWith_map, lawWith_call, PMF.map_comp]
    refine Eq.symm ((congrArg (PMF.map _) b).trans ((PMF.map_comp _ _ _).trans ?_))
    rfl
  · simp only [under, upper, both, apart, low, Family.call, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp]
    rfl
end Ends
open Ends

theorem gameIs : GameIs := by
  intro Γ G S H C cap strong B
  have s : (stacked S).start = .pure (seen H C cap strong (Left.start (worlds S H C cap strong)).2).2 :=
    (congrArg _ ((congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _)
  refine (Env.law_true _ _).trans ?_
  rw [show _ = _ from s, mean_pure]
  simp only [play, ← serve_host, bind_pure_comp, Functor.map_map]
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)
  have a := lawWith_abs (seen H C cap strong) (down_left H C cap strong) (B.serve (parties C) (memory₀ S))
    (Left.start (worlds S H C cap strong)).2
  refine (congrArg (mean · _) a.symm).trans ((mean_map _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
  rfl
end ExactSeeds.SlotBatch.Joined.Proof.Keys
