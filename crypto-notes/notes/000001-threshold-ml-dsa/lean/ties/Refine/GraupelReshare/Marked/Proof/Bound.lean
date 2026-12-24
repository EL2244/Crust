import Refine.GraupelReshare.Marked.Proof.Move
/-! # The game with the last call: a run, and the bound -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
open Refine.Graupel.Deployment (vector)
open MeasureTheory
namespace Deployment
open Refine.Graupel.Deployment (fixed_map')
variable (D : Deployment) (W : Tables)
theorem act_coupled (hP : Parties) (hR : Participants) (x : D.Acts) (g : D.Marking W) (u : D.Notes × D.Model') (t : D.Tied W g u.1 u.2) :
    Coupled (fun a b => a.1 = b.1 ∧ D.Tied W a.2 b.2.1 b.2.2) 1 0 (D.codeHost W x g) (D.modelHost W x u) := by
  rcases x with (z | ⟨i, r, x⟩ | i | ⟨_, y⟩) | ⟨i, y⟩
  · exact .pure ⟨rfl, t⟩
  · exact step_coupled hP hR t
  · rw [codeHost, respond, fixed_map']
    erw [show Common.fixed W _ = _ from D.hostC_corrupt W i g.1, PMF.pure_map]
    exacts [.pure ⟨rfl, t⟩, nofun]
  · exact y.elim
  · exact finish_coupled hR t y
theorem marked_le (hP : Parties) (hR : Participants) (C : Finset (Seat D.L)) (A : D.Marker) : D.forgeMarked C A W ≤ (Env.fixed W).Pr
    (Last.play (kem := D.M.kem) D.F C (D.relayed A) >>= fun r => Reshare.goal (kem := D.M.kem) D.F .opened r.1 r.2.1) := by
  unfold forgeMarked Env.Pr
  rw [Env.law_fixed, Env.law_fixed]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [← mean_ind_true, ← mean_ind_true]
  let vC (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) : D.τ.Pub × (Seat D.L → Option D.Machine) :=
    (d.1, fun i => if i ∈ C then some (D.machine (d.2.1 i)) else none)
  let gC (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) : D.Marking W :=
    (⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2.1 i), ()⟩, fun _ => none)
  let uM (d : D.τ.Pub × (Seat D.L → D.model.State) × D.model.Shared) : D.Notes × D.Model' :=
    (⟨D.first C d, fun _ _ => 0, fun _ => 0, fun _ => none, fun _ _ => [], fun _ _ => []⟩, ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩, fun _ => none)
  let fC (d) := (lawWith (D.codeHost W) (A (vC d)) (gC d)).bind fun r => Common.fixed W (D.goal (D.step W) .opened r.1 r.2.1)
  let fM (d) := (lawWith (D.modelHost W) (A (vC d)) (uM d)).bind fun r => Common.fixed W (Reshare.goal (kem := D.M.kem) D.F .opened r.1 r.2.2.1)
  have c : Coupled (fun a b : Prop => a → b) 1 0 ((Common.fixed W D.model.setup).bind fC) ((Common.fixed W D.model.setup).bind fM) := by
    have := (Coupled.refl_support (Common.fixed W D.model.setup)).bind (Rel₂ := fun a b : Prop => a → b) (k₂ := 1) (ε₂ := 0)
      (f := fC) (f' := fM) fun d d' hdd => by
      obtain ⟨rfl, hd⟩ := hdd
      have plain (s) (hs : s.1 ≠ 0) : Plain (D.machine (d.2.1 s)) := by
        obtain ⟨-, x, hx⟩ := D.setup_of W hd
        simp [Plain, machine, (hx s).1, cores, hs]
      have first : D.Tied W (gC d) (uM d).1 (uM d).2 := by
        refine ⟨?_, fun s _ z => (plain s z).filed .., fun _ _ _ => nofun, fun _ _ => rfl, fun _ => rfl⟩
        have : (fun s => bare s (D.machine (d.2.1 s))) = fun s => D.machine (d.2.1 s) := funext fun s => by
          by_cases z : s.1 = 0
          exacts [if_pos z, (plain s z).bare]
        simpa only [strip, gC, this] using D.link_first W hd C
      have run := Coupled.run (κ := 1) (δ := 0) (c := fun _ => 0) (Inv := fun _ a (b : D.Notes × D.Model') => D.Tied W a b.1 b.2) le_rfl
        (fun x s t n _ hs => by simpa using D.act_coupled W hP hR x s t hs) (p := A (vC d)) (n := 0)
        (by generalize A (vC d) = p
            induction p with
            | ret a => trivial
            | draw l k ih => exact fun b => ih b
            | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩) first
      have := run.bind (Rel₂ := fun a b : Prop => a → b) (k₂ := 1) (ε₂ := 0)
        (f := fun r => Common.fixed W (D.goal (D.step W) .opened r.1 r.2.1))
        (f' := fun r => Common.fixed W (Reshare.goal (kem := D.M.kem) D.F .opened r.1 r.2.2.1)) fun r r' ⟨e, _, t⟩ => by
          have := D.win_coupled W .opened r'.1 _ _ _ t.link
          rw [goal, fixed_forged] at this
          rw [e, goal, fixed_forged]
          exact this
      simpa using this
    simpa using this
  have le := c (fun a => ind a) (fun b => ind b) (fun a => ind_le_one a) fun a b r => by
    by_cases ha : a
    · simp [ind, ha, r ha]
    · simp [ind, ha]
  rw [one_mul, add_zero] at le
  refine le_of_eq_of_le (congrArg (mean · ind) ?_) (le.trans_eq (congrArg (mean · ind) (Eq.symm ?_)))
  · simp only [Common.Threshold.Witness.fixed_bind, fixed_map', PMF.bind_map, Common.fixed_serve]
    rfl
  · simp only [Last.play, Common.Threshold.Witness.fixed_bind, PMF.bind_bind]
    refine congrArg _ (funext fun d => ?_)
    simp only [fM, relayed, serve_map, serve_serve_pair]
    rw [fixed_map', fixed_map', Common.fixed_serve, PMF.map_comp, PMF.bind_map]
    refine congrArg (fun v => (lawWith (D.modelHost W) v (uM d)).bind _) ?_
    refine congrArg A (Prod.ext rfl (funext fun i => ?_))
    show Option.map _ (if i ∈ C then _ else _) = if i ∈ C then _ else _
    split_ifs <;> rfl
set_option maxRecDepth 8000 in
/-- The relay makes at most one move of the same kind for each move. -/
theorem hosting_calls (o : Bool → Bool) (x : D.Acts) (u : D.Notes) : (D.hosting x u).Calls (fun y => o (Last.Act.isOracle (kem := D.M.kem) D.F y))
    (1 * (o (Sum.elim Move.isOracle (fun _ => false) x)).toNat) := by
  have up {α : Type} {p : Prog (Move D.model) Move.Reply α} {n} (h : p.Calls (fun y => o (Move.isOracle y)) n) :
      (p.via fun z => call (Sum.inl z) : D.Below α).Calls (fun y => o (Last.Act.isOracle (kem := D.M.kem) D.F y)) n := by
    induction p generalizing n with
    | ret => trivial
    | draw l k ih => exact fun b => ih b (h b)
    | ask z k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  rcases x with (z | ⟨i, r, x⟩ | i | ⟨_, y⟩) | ⟨i, b⟩
  · exact Prog.Calls.map (up (D.host_calls o (.oracle z) u.w))
  · exact Prog.Calls.map (up (D.host_calls o (.step i r x) _))
  · exact Prog.Calls.map (up (D.host_calls o (.corrupt i) u.w))
  · exact y.elim
  · unfold hosting
    dsimp only
    split_ifs; · exact calls_pure _ _ _
    cases some' _
    exacts [calls_pure _ _ _, calls_map_call _ _ _ _ (by simp [Last.Act.isOracle])]
end Deployment
theorem unforgeableMarked_of (hP : Parties) (hR : Participants) : UnforgeableMarked := by
  intro D C ε A qH M hC hε hE hA F B
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  refine ⟨_, Integrable.of_bound (Refine.Tables.measurable_pr _).aestronglyMeasurable 1 (.of_forall fun O => ?_), fun W => D.marked_le W hP hR C A,
    (Refine.Tables.integral_pr Oracles.dist _).trans_le (Last.unforgeable D.E D.L D.M.kem D.F C ε _ qH M hC hε hE fun x => ⟨?_, ?_⟩)⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
  · exact (Prog.Calls.map (by simpa using Prog.Calls.serve (D.hosting_calls id) (hA _).1 _)).law
  · exact (Prog.Calls.map (by simpa using Prog.Calls.serve (D.hosting_calls (!·)) (hA _).2 _)).law
end Refine.GraupelReshare
