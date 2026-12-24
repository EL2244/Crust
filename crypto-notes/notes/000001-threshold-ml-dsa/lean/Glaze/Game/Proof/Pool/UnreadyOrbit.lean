import Common.Tools.Law
/-! # Runs along the orbits of a group of shifts

A finite group shifts the states of a host. The shifts in a subgroup that the state names change no answer given so far. A potential
that pays, in the mean over the subgroup, for an event at each call bounds the chance that the event occurs in a run. -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common Function Classical
open scoped ENNReal
variable {A B Q α σ : Type} {R : Q → Type} [AddCommGroup A] [Finite A]

/-- A uniform element of the subgroup `G`. -/
@[irreducible] def orbit (G : AddSubgroup A) : PMF A := (@PMF.uniformOfFintype G (Fintype.ofFinite G) ⟨0⟩).map Subtype.val
theorem mem_orbit {G : AddSubgroup A} {a : A} (h : a ∈ (orbit G).support) : a ∈ G := by
  unfold orbit at h; obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact b.2
theorem orbit_add {G : AddSubgroup A} {b : A} (hb : b ∈ G) (φ : A → ℝ≥0∞) :
    mean (orbit G) (fun a => φ (b + a)) = mean (orbit G) φ := by
  unfold orbit; rw [mean_map, mean_map]
  exact @mean_unif_equiv G (Fintype.ofFinite G) ⟨0⟩ (Equiv.addLeft ⟨b, hb⟩) fun a => φ a
theorem orbit_split {G G' : AddSubgroup A} (le : G' ≤ G) (φ : A → ℝ≥0∞) :
    mean (orbit G) φ = mean (orbit G) fun a => mean (orbit G') fun b => φ (b + a) := by
  rw [mean_comm, ← mean_const (orbit G') (mean (orbit G) φ)]
  exact mean_congr _ fun b hb => (orbit_add (le (mem_orbit hb)) φ).symm
/-- A homomorphism that is onto on `G` maps the uniform draw to the uniform draw. -/
theorem orbit_onto [AddCommGroup B] [Fintype B] {G : AddSubgroup A} (f : A → B) (add : ∀ a b, f (a + b) = f a + f b)
    (onto : ∀ y, ∃ a ∈ G, f a = y) (c : B) : mean (orbit G) (fun a => ind (c + f a = 0)) = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  calc _ = mean (unif B) fun y => mean (orbit G) fun a => ind (y = -(c + f a)) := by
        rw [← mean_const (unif B) (mean (orbit G) _)]
        refine mean_congr _ fun y _ => ?_
        obtain ⟨b, hb, rfl⟩ := onto y
        rw [← orbit_add hb]
        refine mean_congr _ fun a _ => ind_congr ?_
        rw [add, eq_neg_iff_add_eq_zero, add_left_comm]
    _ = _ := by rw [mean_comm]; simp only [mean_ind_eq, unif_apply, mean_const]

/-- The host `h` with a flag for the event `E`, which is read before each call. -/
def flagged (h : (x : Q) → σ → PMF (R x × σ)) (E : Q → σ → Prop) (x : Q) (s : σ × Prop) : PMF (R x × σ × Prop) :=
  (h x s.1).map fun r => (r.1, r.2, s.2 ∨ E x s.1)
theorem orbit_potential {h : (x : Q) → σ → PMF (R x × σ)} {E : Q → σ → Prop} {act : A → σ → σ} {G : σ → AddSubgroup A} {Inv : σ → Prop}
    {Φ : σ → ℝ≥0∞} (keeps : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (moves : ∀ a s, Inv s → Inv (act a s))
    (add : ∀ a b s, Inv s → act b (act a s) = act (b + a) s)
    (commutes : ∀ x s, Inv s → ∃ G' ≤ G s, ∀ a, (∀ r ∈ (h x (act a s)).support, G r.2 = G') ∧
      ∀ b ∈ G', h x (act b (act a s)) = (h x (act a s)).map fun r => (r.1, act b r.2))
    (falls : ∀ x s, Inv s → mean (orbit (G s)) (fun a => ind (E x (act a s)) + mean (h x (act a s)) fun r => Φ r.2) ≤ Φ s)
    (p : Prog Q R α) {s : σ} (hs : Inv s) (f : Prop) :
    mean (orbit (G s)) (fun a => mean (lawWith (flagged h E) p (act a s, f)) fun r => ind r.2.2) ≤ ind f + Φ s := by
  induction p generalizing s with
  | ret a => exact mean_le _ fun a _ => (mean_pure _ _).le.trans le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact mean_le _ fun b _ => ih b hs
  | ask x k ih =>
    obtain ⟨G', le, H⟩ := commutes x s hs
    simp only [lawWith, mean_bind, flagged, mean_map]
    calc _ ≤ mean (orbit (G s)) fun a => ind (E x (act a s)) + mean (h x (act a s)) fun r =>
          mean (lawWith (flagged h E) (k r.1) (r.2, f)) fun r => ind r.2.2 := mean_mono _ fun a _ => by
          by_cases e : E x (act a s)
          · rw [ind_pos e]; exact (mean_le_one _ fun _ => mean_ind_le_one ..).trans le_self_add
          · simp only [e, or_false, ind_false, zero_add, le_refl]
      _ ≤ mean (orbit (G s)) fun a => ind (E x (act a s)) + mean (h x (act a s)) fun r => ind f + Φ r.2 := by
          rw [mean_add, mean_add, orbit_split le fun a => mean (h x (act a s)) _]
          refine add_le_add_right (mean_mono _ fun a _ => ?_) _
          calc _ = mean (orbit G') fun b => mean (h x (act a s)) fun r =>
                mean (lawWith (flagged h E) (k r.1) (act b r.2, f)) fun r => ind r.2.2 :=
                mean_congr _ fun b hb => by rw [← add a b s hs, (H a).2 b (mem_orbit hb), mean_map]
            _ ≤ _ := by
                rw [mean_comm]
                refine mean_mono _ fun r hr => ?_
                rw [← (H a).1 r hr]; exact ih r.1 (keeps x _ (moves a s hs) r hr)
      _ ≤ _ := by
          refine le_trans (le_of_eq ?_) (add_le_add_right (falls x s hs) _)
          simp only [mean_add, mean_const]; ring

end Glaze.Game.Hybrid.Links
