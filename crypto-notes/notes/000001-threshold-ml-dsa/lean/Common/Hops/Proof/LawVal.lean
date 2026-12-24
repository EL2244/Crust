import Common.Hops.Proof.LawPlay
import Common.Hops.Proof.LawSim
import Common.Hops.Statement.Boxes
/-! # Valued, Fixes and Splits -/
noncomputable section
namespace Common.Hop
open Classical Function MeasureTheory
open scoped ENNReal
variable {I Q α Z β σ : Type} {R : Q → Type} {V : Z → Type}

theorem bind_true (p : PMF β) (f : β → PMF Bool) : p.bind f true = avg p fun b => f b true := PMF.bind_apply ..
/-- A run on lazy tables is a mean under the host on states and tables. -/
theorem lazy_run (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (p : Prog Q R α) (s : σ) (T : Tab V) : lazy ν (p.serve h s >>= fun r => l r.1 r.2) T true =
      val (fun x (s : σ × Tab V) => (lazyT ν (h x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
        (fun a s => lazy ν (l a s.1) s.2 true) p (s, T) := by
  induction p generalizing s T with
  | ret a => rw [val_ret]; rfl
  | draw q k ih => rw [val_draw]; exact (bind_true _ _).trans (congrArg _ (funext fun b => ih b s T))
  | ask x k ih =>
    rw [val_ask, avg_map]
    refine (congrArg (fun t => lazy ν t T true) (Law.bind_assoc (h x s) _ _)).trans ?_
    refine (congrArg (· true) (lazy_bind (h x s) _ T)).trans ((bind_true _ _).trans ?_)
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
theorem ofReal_chance (Γ : Game I R α) (A : I → Prog Q R α) :
    ENNReal.ofReal (Γ.chance A) = lazy Γ.ν (Γ.play A) (fun _ => none) true := by
  rw [chance_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
theorem valued : Valued := fun _ _ _ _ Γ A => by
  rw [ofReal_chance, Game.play, play, lazy_bind, bind_true]
  exact congrArg _ (funext fun y => lazy_run Γ.ν (fun x s => raise (Γ.host x s)) (fun a s => raise (Γ.last a s)) ..)
theorem fixed_run (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (p : Prog Q R α) (s : σ) : fixed g (p.serve h s >>= fun r => l r.1 r.2) true =
      val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s := by
  induction p generalizing s with
  | ret a => rw [val_ret]; rfl
  | draw q k ih => rw [val_draw]; exact (bind_true _ _).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih =>
    rw [val_ask]
    refine (congrArg (fun t => fixed g t true) (Law.bind_assoc (h x s) _ _)).trans ?_
    refine (congrArg (· true) (fixed_bind g (h x s) _)).trans ((bind_true _ _).trans ?_)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem play_on (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) : (Game.on ν f h l).play A = play f h l A := by
  simp only [Game.play, Game.on, raise_lower]
theorem chance_on (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (lazy ν (play f h l A) (fun _ => none) true).toReal := by
  rw [chance_eq, play_on]; rfl
/-- A bound at each fixed table holds for drawn tables. -/
theorem lazy_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p' p'' : Prog Z V Bool) (c d : ℝ≥0∞)
    (h : ∀ g, fixed g p true ≤ c * fixed g p' true + fixed g p'' true + d) :
    lazy ν p (fun _ => none) true ≤ c * lazy ν p' (fun _ => none) true + lazy ν p'' (fun _ => none) true + d := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, e] at h ⊢
  refine (lintegral_mono h).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (measurable_fixed p'' indB),
    lintegral_const_mul _ (measurable_fixed p' indB), lintegral_const, measure_univ, mul_one]
theorem fixes : Fixes := fun _ _ _ _ _ _ _ ν f h l A => by
  refine ⟨fun g => ?_, chance_on .., fun p p' p'' c d hc hd e => ?_⟩
  · rw [play, fixed_bind, bind_true]; exact congrArg _ (funext fun y => fixed_run ..)
  · have a := PMF.apply_ne_top (lazy ν p' fun _ => none) true
    have b := PMF.apply_ne_top (lazy ν p'' fun _ => none) true
    have m := ENNReal.mul_ne_top hc a
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_add m b, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨m, b⟩) hd]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨m, b⟩, hd⟩) (lazy_le ν p p' p'' c d e)
theorem map_true (p : PMF β) (E : β → Bool) : p.map E true = avg p fun b => indB (E b) := by
  rw [← avg_true, avg_map]; rfl
theorem play_map (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V β) {γ : Type}
    (E : β → γ) (A : I → Prog Q R α) : play f h (fun a s => E <$> l a s) A = E <$> play f h l A :=
  ((Law.bind_assoc f _ _).trans (congrArg _ (funext fun _ => Law.bind_assoc ..))).symm
theorem splits : Splits := fun I Q α R Γ A β l E E₁ E₂ h => by
  let q := lazy Γ.ν (play (raise (Γ.first ())) (fun x s => raise (Γ.host x s)) (fun a s => raise (l a s)) A) fun _ => none
  have e (E : β → Bool) : Game.chance ({ Γ with last := fun a s => E <$> l a s } : Game I R α) A =
      (avg q fun b => indB (E b)).toReal := by
    rw [chance_eq, ← map_true, ← lazy_map, ← play_map]
    simp only [Game.play, raise_map]
  have fin (E : β → Bool) : (avg q fun b => indB (E b)) ≠ ⊤ := map_true q E ▸ PMF.apply_ne_top _ _
  intro by'
  simp only [by', e]
  rw [← ENNReal.toReal_add (fin _) (fin _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩) ?_
  unfold avg
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  have one (x y z : Bool) (h : x → y ∨ z) : indB x ≤ indB y + indB z := by
    revert h; cases x <;> cases y <;> cases z <;> simp [indB]
  exact one _ _ _ (h b)
end Common.Hop
