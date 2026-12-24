import Common.Hops.Proof.On
import Common.Tools.Law
import Graupel.LockHides.Proof.Each
/-! # Hosts on coins that are drawn at the start -/
noncomputable section
namespace Graupel.Reshare.Moves.Views
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Q α σ τ Ω Ω' : Type} {R : Q → Type}

/-- The replies of a host with no draw to a list of calls. -/
def replies (h : (x : Q) → σ → R x × σ) : List Q → σ → List (Σ x, R x)
  | [], _ => []
  | x :: l, s => ⟨x, (h x s).1⟩ :: replies h l (h x s).2
theorem views_weighted (μ : PMF Ω) (μ' : PMF Ω') (h : Ω → (x : Q) → σ → R x × σ) (h' : Ω' → (x : Q) → τ → R x × τ)
    (fin : α → ℝ≥0∞) (p : Prog Q R α) : ∀ (s : Ω → σ) (s' : Ω' → τ) (W : Ω → ℝ≥0∞) (W' : Ω' → ℝ≥0∞),
    (∀ l (G : List (Σ x, R x) → ℝ≥0∞), mean μ (fun ω => W ω * G (replies (h ω) l (s ω))) =
      mean μ' fun ω => W' ω * G (replies (h' ω) l (s' ω))) →
    mean μ (fun ω => W ω * val (fun x t => .pure (h ω x t)) (fun a _ => fin a) p (s ω)) =
      mean μ' fun ω => W' ω * val (fun x t => .pure (h' ω x t)) (fun a _ => fin a) p (s' ω) := by
  induction p with
  | ret a => intro s s' W W' same; simpa only [val_ret] using same [] fun _ => fin a
  | draw d k ih =>
    intro s s' W W' same
    simp only [val_draw, Hop.avg_eq_mean, ← mean_mul]
    rw [mean_comm μ, mean_comm μ']
    exact congrArg _ (funext fun b => ih b s s' W W' same)
  | ask x k ih =>
    intro s s' W W' same
    have split {Ω σ : Type} (μ : PMF Ω) (h : Ω → (x : Q) → σ → R x × σ) (s : Ω → σ) (W : Ω → ℝ≥0∞) :
        mean μ (fun ω => W ω * val (fun x t => .pure (h ω x t)) (fun a _ => fin a) (.ask x k) (s ω)) = ∑' r, mean μ fun ω =>
          W ω * ind ((h ω x (s ω)).1 = r) * val (fun x t => .pure (h ω x t)) (fun a _ => fin a) (k r) (h ω x (s ω)).2 := by
      unfold mean
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun ω => ?_
      beta_reduce
      rw [val_ask, avg_pure, tsum_eq_single (h ω x (s ω)).1 fun r n => by rw [ind_neg n.symm]; simp, ind_pos rfl, mul_one]
    rw [split, split]
    refine tsum_congr fun r => ih r _ _ _ _ fun l G => ?_
    simpa only [replies, List.head?_cons, List.tail_cons, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, mul_assoc] using
      same (x :: l) fun u => ind (u.head? = some ⟨x, r⟩) * G u.tail
/-- If each list of calls, fixed ahead, has a map of coins that keeps their law and all replies, then each caller has one
chance under both hosts. -/
theorem views (μ : PMF Ω) (μ' : PMF Ω') (h : Ω → (x : Q) → σ → R x × σ) (h' : Ω' → (x : Q) → τ → R x × τ) (s : Ω → σ) (s' : Ω' → τ)
    (same : ∀ l : List Q, ∃ φ : Ω' → Ω, (∀ F, mean μ' (fun ω => F (φ ω)) = mean μ F) ∧
      ∀ ω, replies (h (φ ω)) l (s (φ ω)) = replies (h' ω) l (s' ω)) (fin : α → ℝ≥0∞) (p : Prog Q R α) :
    mean μ (fun ω => val (fun x t => .pure (h ω x t)) (fun a _ => fin a) p (s ω)) =
      mean μ' fun ω => val (fun x t => .pure (h' ω x t)) (fun a _ => fin a) p (s' ω) := by
  simpa only [one_mul] using views_weighted μ μ' h h' fin p s s' (fun _ => 1) (fun _ => 1) fun l G => by
    obtain ⟨φ, law, e⟩ := same l
    simp only [← law, e]
theorem mean_redraw {K A : Type} [Fintype K] [DecidableEq K] [Fintype A] [Nonempty A] (k : K) (F : (K → A) → ℝ≥0∞) :
    mean (unif (K → A)) F = mean (unif A) fun a => mean (unif (K → A)) fun V => F (update V k a) := by
  let e : Equiv.Perm (A × (K → A)) :=
    ⟨fun z => (z.2 k, update z.2 k z.1), fun z => (z.2 k, update z.2 k z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_congr e fun z => F z.2
  simp only [unif_prod, mean_bind, mean_map, mean_const] at h
  exact h.symm
/-- A host that draws at most once for each key may read its draws from a table that is drawn at the start. -/
theorem early {K A : Type} [Fintype K] [DecidableEq K] [Fintype A] [Nonempty A] (h : (x : Q) → σ → PMF (R x × σ))
    (h' : (K → A) → (x : Q) → σ → R x × σ) (Used : σ → K → Prop) (stays : ∀ V x s k, Used s k → Used (h' V x s).2 k)
    (step : ∀ x s, (∀ V, h x s = .pure (h' V x s)) ∨ ∃ (k : K) (f : A → R x × σ), ¬ Used s k ∧ h x s = (unif A).map f ∧
      (∀ V, h' V x s = f (V k)) ∧ ∀ a, Used (f a).2 k) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h fin p s = mean (unif (K → A)) fun V => val (fun x t => .pure (h' V x t)) fin p s := by
  have one {x s} (e : ∀ V, h x s = .pure (h' V x s)) (V V') : h' V x s = h' V' x s :=
    (PMF.mem_support_pure_iff ..).1 (((e V).symm.trans (e V')) ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have dead (V k a) (p : Prog Q R α) : ∀ s, Used s k →
      val (fun x t => .pure (h' (update V k a) x t)) fin p s = val (fun x t => .pure (h' V x t)) fin p s := by
    induction p with
    | ret b => exact fun _ _ => rfl
    | draw d f ih => exact fun s u => by simp only [val_draw, ih _ s u]
    | ask x f ih =>
      intro s u
      have e : h' (update V k a) x s = h' V x s := by
        rcases step x s with e | ⟨k', g, new, -, e, -⟩
        · exact one e ..
        · rw [e, e, update_of_ne fun n : k' = k => new (n ▸ u)]
      rw [val_ask, val_ask, avg_pure, avg_pure, e, ih _ _ (stays V x s k u)]
  induction p generalizing s with
  | ret b => simp only [val_ret, mean_const]
  | draw d f ih => simp only [val_draw, ih, Hop.avg_eq_mean]; exact mean_comm ..
  | ask x f ih =>
    simp only [val_ask, ih, avg_pure]
    rcases step x s with e | ⟨k, g, -, law, e, used⟩
    · obtain ⟨V₀⟩ : Nonempty (K → A) := inferInstance
      rw [e V₀, avg_pure]
      exact congrArg _ (funext fun V => by rw [one e V V₀])
    · rw [law, Hop.avg_eq_mean, mean_map, mean_redraw k fun V => val _ fin (f (h' V x s).1) (h' V x s).2]
      exact congrArg _ (funext fun a => congrArg _ (funext fun V => by rw [e, update_self, dead _ _ _ _ _ (used a)]))
/-- Distinct places of a uniform table are a uniform table. -/
theorem mean_pick {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X] {f : J → I}
    (inj : Injective f) (F : (J → X) → ℝ≥0∞) : mean (unif (I → X)) (fun V => F fun j => V (f j)) = mean (unif (J → X)) F := by
  have h := mean_unif_congr ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) fun _ => X).trans
    (((Equiv.ofInjective f inj).symm.arrowCongr (.refl X)).prodCongr (.refl _))) fun z => F z.1
  simp only [unif_prod, mean_bind, mean_map, mean_const] at h
  exact h
/-- The first n places of a uniform table, and the next one. -/
theorem first_places {X β : Type} [Fintype X] [Nonempty X] {n : ℕ} (hn : n < 128) (F : (Fin n → X) → X → β) :
    ((each n fun _ => unif X).bind fun u => (unif X).map (F u)) =
      (unif (Fin 128 → X)).map fun a => F (fun i => a (.ofNat 128 i)) (a (.ofNat 128 n)) := ext_mean fun g => by
  have inj : Injective fun o : Option (Fin n) => Fin.ofNat 128 (o.elim n (·.val)) := by
    rintro (_ | i) (_ | j) e <;> simp only [Option.elim, Fin.ext_iff, Fin.val_ofNat, Option.some.injEq, reduceCtorEq] at e ⊢ <;> omega
  have h := mean_unif_congr (Equiv.piOptionEquivProd (β := fun _ : Option (Fin n) => X)) fun z => g (F z.2 z.1)
  simp only [unif_prod, mean_bind, mean_map] at h
  rw [mean_map, mean_bind, ← Lock.unif_each]
  simp only [mean_map]
  refine .trans ?_ (mean_pick inj fun V => g (F (fun i => V (some i)) (V none))).symm
  exact (mean_comm ..).trans h.symm
end Graupel.Reshare.Moves.Views
