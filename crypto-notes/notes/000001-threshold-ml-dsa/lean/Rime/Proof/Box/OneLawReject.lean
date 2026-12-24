import Rime.Proof.Box.LoopBase
import Rime.Proof.Box.OneLawBase
open Common Common.Hop Common.Hop.Moment Rime.Constants
noncomputable section
namespace Rime.Core
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Constants (wide xiLaw onCoset Picked pickLaw)
open scoped ENNReal
theorem picked_of {g : Table} {hidden key mu C o} {p : Pick} (h : pickOn g hidden key mu C o = some p) : Picked p.c := by
  simp only [pickOn, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  have a := choose_admissible hj
  simp only [pickAt]
  exact ⟨⟨g (B.take 48 (o j)), rfl⟩, a⟩
theorem avg_pickOn (g : Table) (hidden key mu C) (f : Challenge → ℝ≥0∞) :
    Common.avg (unif (Fin 8 → Out)) (fun o => (pickOn g hidden key mu C o).elim 0 fun p => f p.c) =
      Constants.avg (pickLaw g hidden key C) (·.elim 0 f) := by
  change _ = Common.avg _ _
  rw [pickLaw, avg_map, ← avg_take]
  refine congrArg _ (funext fun o => ?_)
  simp only [pickOn]
  generalize choose hidden key C _ = j
  cases j <;> simp [pickAt]
theorem Mom.two {Z β γ δ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {a : ℝ} (ha : 1 < a) {P : PMF β} {U : PMF γ}
    {f : β → γ → δ} {Q : PMF δ} {c : ℝ≥0∞} (h : Hop.moment a (P.bind fun x => U.map (f x)) Q 1 ≤ c) :
    Mom ν a (Common.sample P >>= fun x => Common.sample U >>= fun o => Pure.pure (f x o)) (Common.sample Q) 1 c := fun T => by
  have := Mom.sample (ν := ν) ha h T
  simp only [lazyT_bind, lazyT_sample, lazyT_pure, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] at this ⊢
  exact this
theorem reorder {X A₁ A₂ A₃ W O K F D : Type} (L : PMF X) (a₁ : PMF A₁) (a₂ : PMF A₂) (a₃ : PMF A₃) (U : PMF O) (f : X → W)
    (pick : W → O → Option K) (res : K → X → A₁ → A₂ → A₃ → F) (out : K → F → D) :
    ((L.bind fun x => a₁.bind fun y₁ => a₂.bind fun y₂ => a₃.bind fun y₃ => .pure (x, y₁, y₂, y₃)).bind fun x => U.map fun o =>
      (f x.1, o, (pick (f x.1) o).map fun p => out p (res p x.1 x.2.1 x.2.2.1 x.2.2.2))) =
    (L.map f).bind fun w => U.bind fun o => (pick w o).elim (.pure (w, o, none)) fun p => ((given L (f · = w)).bind fun x =>
      a₁.bind fun y₁ => a₂.bind fun y₂ => a₃.bind fun y₃ => .pure (res p x y₁ y₂ y₃)).map fun r => (w, o, some (out p r)) := by
  let G (w : W) (o : O) (x : X) : PMF (W × O × Option D) := a₁.bind fun y₁ => a₂.bind fun y₂ => a₃.bind fun y₃ =>
    .pure (w, o, (pick w o).map fun p => out p (res p x y₁ y₂ y₃))
  calc _ = L.bind fun x => U.bind fun o => G (f x) o x := by
        simp only [PMF.bind_bind, PMF.pure_bind, G]
        refine congrArg _ (funext fun x => Eq.trans ?_ (PMF.bind_comm ..))
        refine congrArg _ (funext fun y₁ => Eq.trans ?_ (PMF.bind_comm ..))
        exact congrArg _ (funext fun y₂ => PMF.bind_comm ..)
    _ = _ := by
        refine (split_at L f fun w x => U.bind fun o => G w o x).trans
          (congrArg _ (funext fun w => (PMF.bind_comm ..).trans (congrArg _ (funext fun o => ?_))))
        cases h : pick w o <;> simp [G, h, PMF.map_bind, PMF.pure_map]
theorem each_zip {α β γ : Type} {n : ℕ} (P : Fin n → PMF α) (U : Fin n → PMF β) (f : Fin n → α → β → γ) :
    ((each n P).bind fun x => (each n U).map fun o m => f m (x m) (o m)) = each n fun m => (P m).bind fun a => (U m).map (f m a) :=
  ((each_bind P _).trans (congrArg _ (funext fun x => each_pmf_map U fun m => f m (x m)))).symm
namespace Single
abbrev Drawn := Vec 6 Fq × (Fin 8 → Out) × Option (Pick × Tries.Result)
variable (P : Place) (A : Mat) (s : Pair) (pick : Vec 6 Fq → (Fin 8 → Out) → Option Pick)
def kept (x : Pair × ℤ × B 8 × B 8) (o : Fin 8 → Out) : Drawn := (image A x.1, o,
  (pick (image A x.1) o).map fun p => (p, Tries.result P p.c (scaled s) x.1 x.2.1 x.2.2.1 x.2.2.2))
def staged (L : PMF (Vec 6 Fq)) (step : Challenge → Vec 6 Fq → PMF Fate) : PMF Drawn := L.bind fun w => (unif (Fin 8 → Out)).bind fun o =>
  (pick w o).elim (pure (w, o, none)) fun p => (fun r => (w, o, some (p, Fate.result r))) <$> step p.c w
def fate (c : Challenge) (x : Pair) (U : B 8) : Verdict → Fate | .accept => .accept (shift c s x) | .excuse => .excuse U | .mark => .mark
theorem result_eq : Tries.result = fun P c N x xi U R => match floorRule P c N x xi (le U) (le R) with
    | .accept => .accept (x.1 + scale c N.1) | .excuse => .excuse U | .mark => .mark := rfl
theorem realStep_eq : realStep = fun P A s c w => (onCoset A (wide 1 P.V 0) w).bind fun x => xiLaw.bind fun xi =>
    (unif (B 8)).bind fun U => (unif (B 8)).bind fun R => .pure (match floorRule P c (scaled s) x xi (le U) (le R) with
      | .accept => .accept (shift c s x) | .excuse => .excuse U | .mark => .mark) := rfl
theorem result_fate (c : Challenge) (x : Pair) (xi : ℤ) (U R : B 8) : Tries.result P c (scaled s) x xi U R =
    Fate.result (fate s c x U (floorRule P c (scaled s) x xi (le U) (le R))) := by
  rw [result_eq]; beta_reduce
  generalize floorRule P c (scaled s) x xi (le U) (le R) = v
  cases v <;> simp only [fate, Fate.result, shift, scaled]
theorem realStep_fate (c : Challenge) (w : Vec 6 Fq) : realStep P A s c w = (onCoset A (wide 1 P.V 0) w).bind fun x => xiLaw.bind
    fun xi => (unif (B 8)).bind fun U => (unif (B 8)).bind fun R => .pure (fate s c x U (floorRule P c (scaled s) x xi (le U) (le R))) := by
  rw [realStep_eq]; beta_reduce
  refine congrArg _ (funext fun x => congrArg _ (funext fun xi => congrArg _ (funext fun U => congrArg _ (funext fun R => ?_))))
  generalize floorRule P c (scaled s) x xi (le U) (le R) = v
  cases v <;> rfl
theorem real_staged : ((do pure (← wide 1 P.V 0, ← xiLaw, ← unif (B 8), ← unif (B 8)) : PMF (Pair × ℤ × B 8 × B 8)).bind
    fun x => (unif (Fin 8 → Out)).map (kept P A s pick x)) =
    staged pick ((wide 1 P.V 0).map (image A)) fun c w => realStep P A s c w := by
  unfold kept staged
  simp only [result_fate, realStep_fate]
  exact reorder (wide 1 P.V 0) xiLaw (unif (B 8)) (unif (B 8)) (unif (Fin 8 → Out)) (image A) pick
    (fun p x xi U R => fate s p.c x U (floorRule P p.c (scaled s) x xi (le U) (le R))) fun p r => (p, Fate.result r)
variable {pick}
theorem staged_moment {a e fF mean : ℝ} (ha : 1 < a) (he : 1 ≤ e) (hF : 0 ≤ fF) (hm : 0 ≤ mean) {L : PMF (Vec 6 Fq)}
    (hL : ∀ w, L w ≤ .ofReal e * unif (Vec 6 Fq) w) {step step' : Challenge → Vec 6 Fq → PMF Fate} {charge : Challenge → ℝ}
    (hs : ∀ w o p, pick w o = some p → Hop.moment a (step p.c w) (step' p.c w) 1 ≤ .ofReal (1 + fF + charge p.c))
    (hc : ∀ w, Common.avg (unif (Fin 8 → Out)) (fun o => (pick w o).elim 0 fun p => .ofReal (charge p.c)) ≤ .ofReal mean) :
    Hop.moment a (staged pick L step) (staged pick (unif _) step') 1 ≤ xp (mean + fF + a * Real.log e) := by
  rw [add_comm, xp_add]
  refine moment_bind_le ha ((moment_of_le ha he hL 1).trans_eq (by rw [show Common.avg (unif (Vec 6 Fq)) 1 = 1 from avg_const _ 1, mul_one]))
    fun w => (moment_bind ha ..).trans ?_
  rw [moment_self ha]
  refine (avg_le_avg (F' := fun o => .ofReal (1 + fF) + (pick w o).elim 0 fun p => .ofReal (charge p.c)) fun o _ => ?_).trans ?_
  · cases h : pick w o with
    | none => exact (moment_one ha _).trans (le_add_right (ENNReal.one_le_ofReal.2 (by linarith)))
    | some p => exact (moment_map ha ..).trans ((hs w o p h).trans ENNReal.ofReal_add_le)
  · rw [avg_eq_mean, mean_add, ← avg_eq_mean, avg_const]
    refine (add_le_add_right (hc w) _).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) hm]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (ofReal_le_xp _)
theorem rejects (T : Tools) : Rejects := fun ℓ W φ dither least mark B weak H => by
  obtain ⟨-, -, -, -, -, f0, m0⟩ := H.common.signs
  have ha : 1 < φ.a := by linarith [H.common.order]
  have l0 := Real.log_nonneg H.common.e.1
  refine (renyi_stages T ha .fresh .ideal weak B (c := ℓ.K * (φ.mean + φ.fF + φ.a * Real.log φ.e)) (Λ₀ := 0) (by positivity)
    (by simp) (xp_zero ▸ moment_one ha _) fun k key j s mu pick off good even ck => ?_).trans
    (le_of_eq (by unfold lam; congr 3; ring))
  obtain ⟨charge, -, step, mean⟩ := H.step j s ck
  let pk (m : Fin ℓ.K) (w : Vec 6 Fq) := pickOn k.g ℓ.hidden key mu (cellsAt k.A (.carry ℓ.t) ℓ.hidden (off m) w)
  have e : draws ℓ mark .fresh k key (ℓ.place j) s mu pick off = sample (nonces ℓ true (ℓ.place j) pick) >>= fun x =>
      sample (unif (Fin ℓ.K → Fin 8 → Out)) >>= fun o => pure fun m => kept (ℓ.place j) k.A s (pk m) (x m) (o m) := by
    simp only [draws, kept, pk, reduceCtorEq, if_false, if_true, ne_eq, not_false_eq_true, decide_true]
  have e' : draws ℓ mark .ideal k key (ℓ.place j) s mu pick off = sample (each ℓ.K fun m => staged (pk m) (unif _)
      fun c w => idealStep (ℓ.place j) (mark (ℓ.place j)) k.A (w + scale c (image k.A s))) := by
    simp only [draws, staged, pk, if_true]; rfl
  rw [e, e']
  refine Mom.two ha ?_
  simp only [unif_each ℓ.K, nonces, if_true]
  rw [each_zip _ _ fun m => kept (ℓ.place j) k.A s (pk m)]
  refine moment_each_xp ha fun m => ?_
  rw [real_staged]
  exact staged_moment (pick := pk m) (charge := charge)
    (step' := fun c w => idealStep (ℓ.place j) (mark (ℓ.place j)) k.A (w + scale c (image k.A s))) ha H.common.e.1 f0 m0
    (fun w => (H.common.flat _ good _ ⟨j, rfl⟩ 1 le_rfl 0 w).1)
    (fun w o p h => fig_moment _ _ ▸ step _ good _ (picked_of h) w)
    fun w => (avg_pickOn _ _ _ _ _ fun c => .ofReal (charge c)).trans_le (mean _ even ..)
end Single
end Rime.Core
