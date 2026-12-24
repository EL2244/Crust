import Ml87.Glaze.Centred.Proof.Seeds.Near
-- A copy of `Glaze.Centred.Proof.Runs.SeededReach` at the constants of ML-DSA-87.
/-! # A path with private draws gives a path with reads under new names -/
noncomputable section
namespace Glaze.Game.Generated.Secret.Path
open Common Classical Function Finset
open scoped ENNReal
variable {Z Ω Ω' α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (name : Z → Option Dig) (W : ℕ)

theorem mean_ne {l : PMF α} {f : α → ℝ≥0∞} : mean l f ≠ 0 ↔ ∃ a ∈ l.support, f a ≠ 0 := by simp [mean, ENNReal.tsum_eq_zero, PMF.mem_support_iff]
/-- With `n` new names to come, the first side can end true if the second can. -/
def Reach (I : World Ω V → Prop) (n : ℕ) (d : Ω → Prog Z V Prop) (d' : Prog Z V Prop) : Prop :=
  W + 1 < Fintype.card Dig → ∀ w T', Fits name W I n T' w → val ν d' T' ≠ 0 → val ν (d w.1) w.2.2 ≠ 0
variable {ν name W} {I J : World Ω V → Prop} {I' : World Ω' V → Prop} {n m : ℕ} {d e : Ω → Prog Z V Prop} {d' e' : Prog Z V Prop}
namespace Reach
theorem mono (h : Reach ν name W J m d d') (i : ∀ w, I w → J w) (l : m ≤ n) : Reach ν name W I n d d' := fun s w T' f =>
  h s w T' ⟨i w f.inv, f.agree, let ⟨F, p, q⟩ := f.cover; ⟨F, by omega, q⟩⟩
theorem congr (h : Reach ν name W I n d d') (a : ∀ w, I w → val ν (e w.1) w.2.2 = val ν (d w.1) w.2.2) (b : val ν e' = val ν d') :
    Reach ν name W I n e e' := fun s w T' f p => (a w f.inv).trans_ne (h s w T' f (b ▸ p))
theorem right (b : val ν e' = val ν d') (h : Reach ν name W I n d d') : Reach ν name W I n d e' := h.congr (fun _ _ => rfl) b
theorem of_eq (a : ∀ ω, e ω = d ω) (b : e' = d') (h : Reach ν name W I n d d') : Reach ν name W I n e e' := funext a ▸ b ▸ h
theorem pure (a : Prop) : Reach ν name W I n (fun _ => pure a) (pure a) := fun _ _ _ _ p => by simpa only [val, mean_lawWith_pure] using p
/-- A read on both sides, at a point with no name. -/
theorem read (z : Z) {k : V z → Ω → Prog Z V Prop} {k' : V z → Prog Z V Prop} (free : name z = none)
    (keep : ∀ w v, I w → (∀ u, w.2.2 z = some u → v = u) → I (w.1, w.2.1, put w.2.2 z v))
    (h : ∀ v, Reach ν name W I n (k v) (k' v)) : Reach ν name W I n (fun ω => call z >>= (k · ω)) (call z >>= k') := fun s w T' f p => by
  have e := f.agree z (by simp [free])
  obtain ⟨r, hr, p⟩ := mean_ne.1 (val_call ν z k' T' ▸ p)
  obtain ⟨F, c, sub, t⟩ := f.cover
  refine (val_call ..).trans_ne (mean_ne.2 ⟨(r.1, put w.2.2 z r.1), ?_, h r.1 s (w.1, w.2.1, put w.2.2 z r.1) r.2
    ⟨keep w _ f.inv fun u hu => (mem_ro ν hr).2 u (e.symm.trans hu), fun y hy => ?_, F, c, sub, fun y hy x hx => ?_⟩ p⟩)
  · rcases t : T' z with _ | v
    · rw [ro_none ν t] at hr
      obtain ⟨v, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ro_none ν (e.trans t) ▸ (PMF.mem_support_map_iff ..).2 ⟨v, m, rfl⟩
    · rw [ro_some ν (e.trans t), (mem_ro ν hr).2 v t, put, ← e.trans t, update_eq_self]; exact (PMF.mem_support_pure_iff ..).2 rfl
  · rw [(mem_ro ν hr).1]
    by_cases u : y = z
    · subst u; simp [put]
    · simpa [put, update_of_ne u] using f.agree y hy
  · by_cases u : y = z
    · subst u; cases free.symm.trans hx
    · exact t y (put_ne (T := w.2.2) u ▸ hy) x hx
/-- The first side reads at new points under hidden names, and the second draws. -/
theorem look {k : β → Ω' → Prog Z V Prop} {k' : β → Prog Z V Prop} {J : β → World Ω' V → Prop} (l : PMF β) (f : Ω → β → Ω') (τ : World Ω V → β → Tab V)
    (run : ∀ w, I w → val ν (d w.1) w.2.2 = mean l fun v => val ν (k v (f w.1 v)) (τ w v))
    (own : ∀ w v z, I w → τ w v z ≠ w.2.2 z → ∃ x ∈ name z, x ∈ w.2.1) (inv : ∀ w v, I w → J v (f w.1 v, w.2.1, τ w v))
    (h : ∀ v ∈ l.support, Reach ν name W (J v) n (k v) (k' v)) : Reach ν name W I n d (sample l >>= k') := fun s w T' a p => by
  obtain ⟨v, m, p⟩ := mean_ne.1 (val_sample ν l k' T' ▸ p)
  obtain ⟨F, c, sub, t⟩ := a.cover
  refine (run w a.inv).trans_ne (mean_ne.2 ⟨v, m, h v m s (f w.1 v, w.2.1, τ w v) T'
    ⟨inv w v a.inv, fun z hz => .trans (by_contra fun q => ?_) (a.agree z hz), F, c, sub, fun z hz x hx => ?_⟩ p⟩)
  · obtain ⟨x, b, c⟩ := own w v z a.inv q; exact hz x b c
  · by_cases q : τ w v z = w.2.2 z
    · exact t z (q ▸ hz) x hx
    · obtain ⟨y, b, c⟩ := own w v z a.inv q
      cases Option.mem_unique hx b; exact sub c
/-- The hidden values may be set anew. -/
theorem move {k : Ω' → Prog Z V Prop} (f : Ω → Ω') (inv : ∀ w, I w → I' (f w.1, w.2)) (h : Reach ν name W I' n k d') : Reach ν name W I n (fun ω => k (f ω)) d' :=
  fun s w T' a => h s (f w.1, w.2) T' ⟨inv w a.inv, a.agree, a.cover⟩
/-- The first side alone gets a uniform value, and it can be a new name. -/
theorem born {k : Ω' → Prog Z V Prop} (f : Ω → Dig → Ω') (τ : World Ω V → Dig → Tab V)
    (run : ∀ w, I w → ∃ φ : Dig → ℝ≥0∞, val ν (d w.1) w.2.2 = mean (unif Dig) φ ∧
      ∀ v ≠ 0, (∀ z, name z = some v → w.2.2 z = none) → φ v = val ν (k (f w.1 v)) (τ w v))
    (own : ∀ w v z, I w → τ w v z ≠ w.2.2 z → ∃ x ∈ name z, x ∈ w.2.1)
    (inv : ∀ w v, I w → v ∉ w.2.1 → (∀ z, name z = some v → w.2.2 z = none) → I' (f w.1 v, insert v w.2.1, τ w v))
    (h : Reach ν name W I' n k d') : Reach ν name W I (n + 1) d d' := fun s w T' a p => by
  obtain ⟨F, c, sub, t⟩ := a.cover
  obtain ⟨v, -, out⟩ := exists_mem_notMem_of_card_lt_card (s := insert 0 F) (t := univ)
    ((card_insert_le ..).trans_lt ((by omega : #F + 1 ≤ W + 1).trans_lt s))
  have new (z) (q : name z = some v) : w.2.2 z = none := by_contra fun u => out (mem_insert_of_mem (t z u v q))
  obtain ⟨φ, e, good⟩ := run w a.inv
  refine e.trans_ne (mean_ne.2 ⟨v, PMF.mem_support_uniformOfFintype v, (good v (fun q => out (q ▸ mem_insert_self ..)) new).trans_ne
    (h s (f w.1 v, insert v w.2.1, τ w v) T' ⟨inv w v a.inv (fun q => out (mem_insert_of_mem (sub q))) new, fun z hz => ?_, insert v F,
      by have := card_insert_le v F; omega, insert_subset_insert _ sub, fun z hz x hx => ?_⟩ p)⟩)
  · have hz' : ∀ d ∈ name z, d ∉ w.2.1 := fun d b c => hz d b (mem_insert_of_mem c)
    refine .trans (by_contra fun q => ?_) (a.agree z hz')
    obtain ⟨x, b, c⟩ := own w v z a.inv q; exact hz' x b c
  · refine mem_insert_of_mem ?_
    by_cases q : τ w v z = w.2.2 z
    · exact t z (q ▸ hz) x hx
    · obtain ⟨y, b, c⟩ := own w v z a.inv q
      cases Option.mem_unique hx b; exact sub c
end Reach

end Glaze.Game.Generated.Secret.Path
