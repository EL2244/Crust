import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Final.AverageRom
/-! The lazily sampled oracle is an average over fixed functions; models built from such models are too. -/
open ENNReal MeasureTheory
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β : Type}

section ro
variable [∀ q, Countable (R q)] (D : ∀ q, PMF (R q))
section meas
variable [∀ q, MeasurableSpace (R q)] [∀ q, MeasurableSingletonClass (R q)]

variable [DecidableEq Q]

omit [∀ q, Countable (R q)] [DecidableEq Q] [∀ q, MeasurableSpace (R q)]
  [∀ q, MeasurableSingletonClass (R q)] in
theorem clip_mem (H : Fns R) (q : Q) : clip D H q ∈ (D q).support := by
  unfold clip; split_ifs with h
  exacts [h, (D q).support_nonempty.some_mem]

end meas
variable [DecidableEq Q]

/-- A comparison under every function that extends the tables holds for lazy sampling. -/
theorem out_le_add {γ : Type} {c : Comp Q R α} {c' : Comp Q R β} {c'' : Comp Q R γ} {E E' E''}
    {L : Log Q R} {ε : ℝ≥0∞} (h : ∀ F : ∀ q, R q, (∀ q, F q ∈ (D q).support) →
      Pr (c.eval (L.overlay F)) E ≤
        Pr (c'.eval (L.overlay F)) E' + Pr (c''.eval (L.overlay F)) E'' + ε) :
    Pr (out D c L) E ≤ Pr (out D c' L) E' + Pr (out D c'' L) E'' + ε := by
  let _ : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  simp only [lintegral_out]
  refine (lintegral_mono fun H => h _ (clip_mem D H)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_add_right _ (measurable_pr_overlay D _ _ L)]

theorem ro_le_of_eval {c : Comp Q R α} {c' : Comp Q R β} {E E'}
    (h : ∀ F : ∀ q, R q, (∀ q, F q ∈ (D q).support) → Pr (c.eval F) E ≤ Pr (c'.eval F) E') :
    Pr (out D c []) E ≤ Pr (out D c' []) E' := by
  let _ : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  simp only [lintegral_out]
  exact lintegral_mono fun H => h _ (clip_mem D H)

theorem ro_eq_of_eval {c c' : Comp Q R α}
    (h : ∀ F : ∀ q, R q, (∀ q, F q ∈ (D q).support) → c.eval F = c'.eval F) :
    out D c [] = out D c' [] :=
  close_zero fun E => ⟨by simpa using ro_le_of_eval D fun F hF => by rw [h F hF],
    by simpa using ro_le_of_eval D fun F hF => by rw [h F hF]⟩
end ro

namespace Model
attribute [local instance] Average.prob
variable {M : Model Q R} {ok : (∀ q, R q) → Prop}

section rom
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem rom_at_run (H) {τ} (e) (t : τ) (c : (rom Q R).Prog α) :
    ((rom Q R).at H e t).run c = (plain c).eval H :=
  (PMF.pure_bind ..).trans ((congrArg _ ((run_plain ..).trans (eval_eq_run H _ t))).trans
    (by rw [PMF.map_comp]; exact PMF.map_id _))

noncomputable def Average.rom : (rom Q R).Average fun _ => True :=
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  { Ω := .of (Fns R)
    μ := fnLaw (unif R)
    prob := inferInstanceAs (IsProbabilityMeasure (fnLaw _))
    H := clip (unif R)
    hok := fun _ => trivial
    τ := Unit
    e := fun _ x => x.elim
    t := fun _ => ()
    meas := fun c E => by
      simp only [rom_at_run]
      exact measurable_pr_overlay (unif R) _ E []
    avg := fun c E => by simp only [rom_at_run, rom_run, lintegral_out]; rfl }

theorem Pointwise.rom : (rom Q R).Pointwise fun _ => True := ⟨.rom⟩
end rom

noncomputable def Average.fixed (H : ∀ q, R q) : (fixed H).Average (· = H) where
  Ω := .of Unit
  μ := Measure.dirac ()
  prob := Measure.dirac.isProbabilityMeasure
  H _ := H
  hok _ := rfl
  τ := Unit
  e _ x := x.elim
  t _ := ()
  meas _ _ := measurable_const
  avg c E := by
    rw [lintegral_const, measure_univ, mul_one]
    have : (Final.fixed H).step = ((Final.fixed H).at H (fun x => x.elim) ()).step := by
      funext q u; rcases q with x | q
      exacts [x.elim, rfl]
    exact congrArg (fun st => Pr ((PMF.pure ()).bind fun s => (c.run st s).map Prod.fst) E) this

theorem Pointwise.fixed (H : ∀ q, R q) : (fixed H).Pointwise (· = H) := ⟨.fixed H⟩

/-- Running an honest program in the game runs it against the game's hash step. -/
private theorem hon_run (c : Comp Q R α) (t : M.σ) :
    (hon c : M.Prog α).run M.step t = c.run (fun q => M.step (.inr q)) t := by
  rw [hon, run_subst]; congr 1; funext q s; exact run_ask (R := SumR M.RE R) M.step (.inr q) s

section extend
variable {E τ : Type} {RE : E → Type} (h : ∀ e, τ → Comp Q R (RE e × τ)) (t₀ : τ) (cost : E → ℕ)

theorem extend_at_run (H) {τ'} (e) (t : τ') (c : (M.extend h t₀ cost).Prog α) :
    ((M.extend h t₀ cost).at H (fun x s => (h x s).eval H) t₀).run c =
      (M.at H e t).run (inward h t₀ M.RE c) := by
  refine Eq.trans ?_ (extend_run (M := M.at H e t) h t₀ cost c)
  refine (PMF.pure_bind ..).trans (Eq.trans ?_ ((PMF.bind_map ..).trans (PMF.pure_bind ..)).symm)
  refine run_fst_eq (fun s s' => s' = (s, t)) ?_ c rfl
  rintro (x | q) s _ rfl
  · refine Lift.of_map_eq (u := fun o => (o.1, o.2, t)) ?_ |>.mono ?_ le_rfl
    · show ((h x s).eval H).map (fun o => (o.1, o.2, t)) =
        ((h x s).run (fun q s => PMF.pure (H q, s)) t).map fun o => (o.1.1, o.1.2, o.2)
      rw [eval_eq_run, PMF.map_comp]; rfl
    · rintro a _ rfl; exact ⟨rfl, rfl⟩
  · refine Lift.of_map_eq (u := fun o => (o.1, o.2, t)) ?_ |>.mono ?_ le_rfl
    · show (PMF.pure (H q, s)).map (fun o => (o.1, o.2, t)) =
        (PMF.pure (H q, t)).map fun o => (o.1, s, o.2)
      rw [PMF.pure_map, PMF.pure_map]
    · rintro a _ rfl; exact ⟨rfl, rfl⟩

noncomputable def Average.extend (A : M.Average ok) : (M.extend h t₀ cost).Average ok where
  Ω := A.Ω
  μ := A.μ
  prob := A.prob
  H := A.H
  hok := A.hok
  τ := τ
  e ω x s := (h x s).eval (A.H ω)
  t _ := t₀
  meas c E := by
    simp only [fun ω => extend_at_run h t₀ cost (A.H ω) (A.e ω) (A.t ω) c]; exact A.meas _ _
  avg c E := by
    simp only [fun ω => extend_at_run h t₀ cost (A.H ω) (A.e ω) (A.t ω) c, extend_run]
    exact A.avg _ _

theorem Pointwise.extend (p : M.Pointwise ok) : (M.extend h t₀ cost).Pointwise ok :=
  p.map (·.extend h t₀ cost)
end extend

section via
variable (ι : ∀ q, Comp Q R (R' q))

/-- A game over `Q'` with its hash queries answered by `ι`. -/
def downE {E : Type} {RE : E → Type} (c : Comp (E ⊕ Q') (SumR RE R') α) :
    Comp (E ⊕ Q) (SumR RE R) α :=
  c.subst fun
    | .inl x => ask (Q := E ⊕ Q) (R := SumR RE R) (.inl x)
    | .inr q => (ι q).subst fun q => ask (Q := E ⊕ Q) (R := SumR RE R) (.inr q)

theorem via_run_down (c : (M.via ι).Prog α) (s : M.σ) :
    c.run (M.via ι).step s = (downE ι (RE := M.RE) c).run M.step s := by
  rw [downE, run_subst]; congr 1; funext q s
  rcases q with x | q
  exacts [(run_ask (R := SumR M.RE R) M.step (.inl x) s).symm, (hon_run ..).symm]

theorem via_run (c : (M.via ι).Prog α) : (M.via ι).run c = M.run (downE ι (RE := M.RE) c) :=
  congrArg M.init.bind (funext fun s => congrArg _ (via_run_down ι c s))

theorem via_at_run {H H'} (hH : ∀ q, (ι q).eval H = PMF.pure (H' q)) {τ} (e) (t : τ)
    (c : (M.via ι).Prog α) : ((M.via ι).at H' e t).run c = (M.at H e t).run (downE ι (RE := M.RE) c) := by
  refine Eq.trans ?_ (via_run (M := M.at H e t) ι c)
  refine congrArg (PMF.pure t).bind (funext fun s => congrArg _ ?_)
  congr 1; funext q s
  rcases q with x | q
  · rfl
  · exact ((eval_eq_run H (ι q) s).trans (by rw [hH, PMF.pure_map])).symm

noncomputable def Average.via (A : M.Average ok)
    (hι : ∀ H, ok H → ∀ q, ∃ r, (ι q).eval H = PMF.pure r) :
    (M.via ι).Average fun H' => ∃ H, ok H ∧ ∀ q, (ι q).eval H = PMF.pure (H' q) where
  Ω := A.Ω
  μ := A.μ
  prob := A.prob
  H ω q := (hι _ (A.hok ω) q).choose
  hok ω := ⟨_, A.hok ω, fun q => (hι _ (A.hok ω) q).choose_spec⟩
  τ := A.τ
  e := A.e
  t := A.t
  meas c E := by
    simp only [fun ω => via_at_run ι (fun q => (hι _ (A.hok ω) q).choose_spec) (A.e ω) (A.t ω) c]
    exact A.meas _ _
  avg c E := by
    simp only [fun ω => via_at_run ι (fun q => (hι _ (A.hok ω) q).choose_spec) (A.e ω) (A.t ω) c,
      via_run]
    exact A.avg _ _

theorem Pointwise.via (p : M.Pointwise ok) (hι : ∀ H, ok H → ∀ q, ∃ r, (ι q).eval H = PMF.pure r) :
    (M.via ι).Pointwise fun H' => ∃ H, ok H ∧ ∀ q, (ι q).eval H = PMF.pure (H' q) :=
  p.map (·.via ι hι)

end via

end Model
end Sylvanite.Final
