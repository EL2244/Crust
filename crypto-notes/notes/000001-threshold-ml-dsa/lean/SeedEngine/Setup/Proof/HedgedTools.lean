import SeedEngine.Setup.Proof.MarksTools
import SeedEngine.Setup.Proof.Through
/-! General tools for derived draws: values drawn ahead, loops of draws, and loops of new points of a random oracle. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Hedge
open Finset Classical Common Common.Hop
open Function hiding eval
open GyreHelped.Links (eachOf)
open scoped ENNReal
variable {Q Q' Z σ τ α β ι X : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

section Ahead
variable [Fintype ι] [Fintype X] [Nonempty X] {h : (x : Q) → σ → PMF (R x × σ)} {h' : (ι → X) → (x : Q) → σ → PMF (R x × σ)}
  {Used : σ → ι → Prop} (stays : ∀ u x s m, Used s m → ∀ r ∈ (h' u x s).support, Used r.2 m)
  (step : ∀ x s, (∀ u, h' u x s = h x s) ∨ ∃ (m : ι) (k : X → PMF (R x × σ)), ¬ Used s m ∧ h x s = (unif X).bind k ∧
    (∀ u, h' u x s = k (u m)) ∧ ∀ v, ∀ r ∈ (k v).support, Used r.2 m)
include stays step

omit [Fintype ι] in
theorem used_update (p : Prog Q R α) {s m} (hs : Used s m) (u v) : lawWith (h' (update u m v)) p s = lawWith (h' u) p s := by
  refine lawWith_congr (Inv := fun s => Used s m) (fun x s i => ?_) (fun x s i => stays _ x s m i) p hs
  rcases step x s with e | ⟨n, k, a, -, e, -⟩
  · rw [e, e]
  · rw [e, e, update_of_ne fun c : n = m => a (c ▸ i)]

/-- Values that are drawn once for each index may be drawn at the start. -/
theorem drawn_ahead (p : Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h p s) φ = mean (unif (ι → X)) fun u => mean (lawWith (h' u) p s) φ := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind, ih]; exact mean_comm ..
  | ask x k ih =>
    simp only [lawWith, mean_bind, ih]
    rcases step x s with e | ⟨m, f, -, a, e, d⟩
    · simp only [e]; exact mean_comm ..
    · rw [a, mean_bind, mean_update (V := fun _ : ι => X) m]
      refine mean_congr _ fun v _ => (mean_comm ..).trans (mean_congr _ fun u _ => ?_)
      rw [e, update_self]
      exact mean_congr _ fun r hr => by rw [used_update stays step _ (d v r hr)]
end Ahead

/-- A loop of draws that leave the state as it is. -/
theorem lawWith_draws [Fintype ι] {h : (x : Q) → σ → PMF (R x × σ)} {f : ι → Prog Q R α} {μ : ι → PMF α} {s : σ}
    (e : ∀ i, lawWith h (f i) s = (μ i).map (·, s)) : lawWith h (eachOf f) s = (eachOf μ).map (·, s) := by
  have k {n : ℕ} (j : Fin n → ι) : lawWith h (each n fun i => f (j i)) s = (each n fun i => μ (j i)).map (·, s) := by
    induction n with
    | zero => exact (PMF.pure_map (·, s) _).symm
    | succ n ih =>
      rw [each_succ, each_succ, lawWith_seq, e, PMF.bind_map]
      simp only [comp_def, lawWith_seq, ih fun i => j i.succ, PMF.bind_map, lawWith_pure]
      simp only [Bind.bind, PMF.map_bind, Pure.pure, PMF.pure_map]
  rw [eachOf, eachOf, lawWith_map, k]
  exact (PMF.map_comp ..).trans (PMF.map_comp _ _ (·, s)).symm

/-- A loop over distinct new points of a random oracle draws independent values, and changes the table at these points only. -/
theorem fresh_loop [Fintype ι] (ν : (z : Z) → PMF (V z)) (P : ι → Prop) [DecidablePred P] (pt : ι → Z) (hp : Injective pt)
    (g : (i : ι) → V (pt i) → α) (v : α) {T : Tab V} (hT : ∀ i, T (pt i) = none) :
    Coupled (fun r w => r.1 = w ∧ ∀ z, (∀ i, z ≠ pt i) → r.2 z = T z) 1 0
      (lawWith (ro ν) (eachOf fun i => if P i then .ask (pt i) fun c => pure (g i c) else pure v) T)
      (eachOf fun i => if P i then (ν (pt i)).map (g i) else pure v) := by
  have k {n : ℕ} (j : Fin n → ι) (hj : Injective j) {T : Tab V} (hT : ∀ i, T (pt (j i)) = none) :
      Coupled (fun r w => r.1 = w ∧ ∀ z, (∀ i, z ≠ pt i) → r.2 z = T z) 1 0
        (lawWith (ro ν) (each n fun i => if P (j i) then .ask (pt (j i)) fun c => pure (g _ c) else pure v) T)
        (each n fun i => if P (j i) then (ν (pt (j i))).map (g _) else pure v) := by
    induction n generalizing T with
    | zero => exact .pure ⟨rfl, fun _ _ => rfl⟩
    | succ n ih =>
      have one : Coupled (fun r w => r.1 = w ∧ ∀ z, z ≠ pt (j 0) → r.2 z = T z) 1 0
          (lawWith (ro ν) (if P (j 0) then .ask (pt (j 0)) fun c => pure (g _ c) else pure v) T)
          (if P (j 0) then (ν (pt (j 0))).map (g _) else pure v) := by
        split_ifs
        · rw [lawWith, ro_none ν (hT 0), PMF.bind_map]
          simp only [comp_def, lawWith_pure]
          refine Coupled.map (p := ν _) (p' := ν _) ((Coupled.refl _).mono ?_ le_rfl le_rfl)
          rintro a _ rfl
          exact ⟨rfl, fun z hz => update_of_ne hz ..⟩
        · exact .pure ⟨rfl, fun _ _ => rfl⟩
      rw [each_succ, each_succ, lawWith_seq]
      refine (one.bind (k₂ := 1) (ε₂ := 0) fun r w e => ?_).mono (fun _ _ => id) (by simp) (by simp)
      rw [lawWith_seq]
      refine ((ih (fun i => j i.succ) (hj.comp (Fin.succ_injective _)) fun i =>
        (e.2 _ fun c => Fin.succ_ne_zero i (hj (hp c))).trans (hT _)).bind (k₂ := 1) (ε₂ := 0) fun r' w' e' => .pure ?_).mono
        (fun _ _ => id) (by simp) (by simp)
      exact ⟨by rw [e.1, e'.1], fun z hz => (e'.2 z hz).trans (e.2 z (hz _))⟩
  rw [eachOf, eachOf, lawWith_map]
  exact Coupled.map ((k _ (Fintype.equivFin ι).symm.injective fun _ => hT _).mono (fun _ _ e => ⟨by rw [← e.1], e.2⟩) le_rfl le_rfl)

theorem leaves_via {E : α → Prop} {p : Prog Q R α} (h : Leaves E p) (g : (x : Q) → Prog Q' R' (R x)) : Leaves E (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have all (q : Prog Q' R' (R x)) : Leaves (fun _ => True) q := by
      induction q with
      | ret => trivial
      | draw _ _ ih | ask _ _ ih => exact ih
    exact Marking.leaves_bind (all _) fun b _ => ih b (h b)

/-- Uniform values meet a set of `q` values, or each other, seldom. -/
theorem values_rare [Fintype ι] [Fintype X] [Nonempty X] (S : Set X) {q : ℕ} (hS : S.encard ≤ q) :
    mean (unif (ι → X)) (fun u => ind ((∃ m, u m ∈ S) ∨ ¬ Injective u)) ≤
      ((q + Fintype.card ι) * Fintype.card ι : ℕ) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have one (m : ι) (B : (ι → X) → Set X) (hB : ∀ u v, B (update u m v) = B u) {k : ℕ} (hk : ∀ u, (B u).encard ≤ k) :
      mean (unif (ι → X)) (fun u => ind (u m ∈ B u)) ≤ k * (Fintype.card X : ℝ≥0∞)⁻¹ := by
    rw [mean_update (V := fun _ : ι => X) m, mean_comm]
    refine mean_le _ fun u _ => ?_
    simp only [update_self, hB]
    exact mean_ind_mem_le _ (fun a => (unif_apply a).le) _ k (hk u)
  refine (mean_ind_mono _ (E' := fun u => ∃ m ∈ (univ : Finset ι), u m ∈ S ∪ u '' {m}ᶜ) ?_).trans ((mean_ind_exists_le ..).trans
    ((sum_le_card_nsmul _ _ _ fun m _ => one m (fun u => S ∪ u '' {m}ᶜ) (fun u v => ?_) (k := q + Fintype.card ι) fun u => ?_).trans_eq ?_))
  · rintro u - (⟨m, a⟩ | a)
    · exact ⟨m, mem_univ _, .inl a⟩
    · obtain ⟨m, m', e, n⟩ : ∃ m m', u m = u m' ∧ m ≠ m' := by simpa [Injective] using a
      exact ⟨m, mem_univ _, .inr ⟨m', Ne.symm n, e.symm⟩⟩
  · exact congrArg _ (Set.image_congr fun a ha => update_of_ne ha ..)
  · refine (Set.encard_union_le ..).trans ?_
    push_cast
    exact add_le_add hS ((Set.encard_image_le ..).trans ((Set.encard_le_card).trans_eq (ENat.card_eq_coe_fintype_card)))
  · rw [card_univ, nsmul_eq_mul]; push_cast; ring

end SeedEngine.Setup.Proof.Hedge
