import RimeCapped.Proof.Rejection.Claims
/-! # Hosts that touch one record at a call -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Common
open scoped ENNReal
variable {Q α G β β' : Type} {R : Q → Type} {touch : Q → G → ℕ} {step : (x : Q) → G → Option β → PMF (R x × G × Option β)}

theorem mean_atOne (x : Q) (s : G × (ℕ → Option β)) (φ : R x × G × (ℕ → Option β) → ℝ≥0∞) : mean (atOne touch step x s) φ =
    mean (step x s.1 (s.2 (touch x s.1))) fun r => φ (r.1, r.2.1, update s.2 (touch x s.1) r.2.2) := mean_map ..
theorem mem_atOne {x : Q} {s : G × (ℕ → Option β)} {r : R x × G × (ℕ → Option β)} : r ∈ (atOne touch step x s).support ↔
    ∃ v ∈ (step x s.1 (s.2 (touch x s.1))).support, (v.1, v.2.1, update s.2 (touch x s.1) v.2.2) = r := PMF.mem_support_map_iff ..
/-- A property of records that each step keeps holds of all records. -/
theorem atOne_keeps {Ok : Option β → Prop} (h : ∀ x t u, Ok u → ∀ r ∈ (step x t u).support, Ok r.2.2) (x : Q) (s : G × (ℕ → Option β))
    (hs : ∀ j, Ok (s.2 j)) : ∀ r ∈ (atOne touch step x s).support, ∀ j, Ok (r.2.2 j) := by
  intro r hr j
  obtain ⟨v, hv, rfl⟩ := mem_atOne.1 hr
  by_cases e : j = touch x s.1
  · subst e; simpa using h x _ _ (hs _) v hv
  · simpa [e] using hs j

/-! ## Sums over the records -/
/-- The sum of φ over all records but the one with the number j. -/
def others (φ : Option β → ℝ≥0∞) (a : ℕ → Option β) (j : ℕ) : ℝ≥0∞ := ∑' i, if i = j then 0 else φ (a i)
theorem tsum_update (φ : Option β → ℝ≥0∞) (a : ℕ → Option β) (j : ℕ) (u : Option β) :
    ∑' i, φ (update a j u i) = φ u + others φ a j := by
  rw [ENNReal.tsum_eq_add_tsum_ite j, update_self]
  exact congrArg _ (tsum_congr fun i => by split_ifs with e <;> simp [e])
theorem tsum_records (φ : Option β → ℝ≥0∞) (a : ℕ → Option β) (j : ℕ) : ∑' i, φ (a i) = φ (a j) + others φ a j := by
  simpa using tsum_update φ a j (a j)
/-- A potential that is a sum over the common state and the records. -/
theorem atOne_sum (Γ : G → ℝ≥0∞) (φ : Option β → ℝ≥0∞) (h0 : φ none = 0)
    (h : ∀ x t u, mean (step x t u) (fun r => Γ r.2.1 + φ r.2.2) ≤ Γ t + φ u) (p : Prog Q R α) (t : G) :
    mean (lawWith (atOne touch step) p (t, fun _ => none)) (fun r => Γ r.2.1) ≤ Γ t := by
  have := mean_lawWith_le_potential (h := atOne touch step) (Ψ := fun s => Γ s.1 + ∑' i, φ (s.2 i)) (fun x s => by
    rw [mean_atOne, tsum_records φ s.2 (touch x s.1)]
    simp only [tsum_update, ← add_assoc, mean_add_const]
    exact add_le_add_left (h ..) _) p (t, fun _ => none)
  exact (mean_mono _ fun r _ => le_self_add).trans (by simpa [h0] using this)
/-- A potential that is a product over the common state and the records. -/
theorem atOne_prod (Γ : G → ℝ≥0∞) (φ : Option β → ℝ≥0∞) (h0 : φ none = 1) (h1 : ∀ u, 1 ≤ φ u)
    (h : ∀ x t u, mean (step x t u) (fun r => Γ r.2.1 * φ r.2.2) ≤ Γ t * φ u) (p : Prog Q R α) (t : G) :
    mean (lawWith (atOne touch step) p (t, fun _ => none)) (fun r => Γ r.2.1) ≤ Γ t := by
  suffices H : ∀ (s : G × (ℕ → Option β)) (S : Finset ℕ), (∀ j ∉ S, s.2 j = none) →
      mean (lawWith (atOne touch step) p s) (fun r => Γ r.2.1) ≤ Γ s.1 * ∏ j ∈ S, φ (s.2 j) by simpa using H (t, fun _ => none) ∅ (by simp)
  induction p with
  | ret a => exact fun s S _ => (mean_pure ..).le.trans (le_mul_of_one_le_right' (one_le_prod' fun j _ => h1 _))
  | draw l k ih => exact fun s S hS => (mean_bind ..).le.trans (mean_le _ fun b _ => ih b s S hS)
  | ask x k ih =>
    intro s S hS
    set j := touch x s.1 with hj
    have e (u : Option β) : ∏ i ∈ insert j S, φ (update s.2 j u i) = φ u * ∏ i ∈ S.erase j, φ (s.2 i) := by
      rw [← mul_prod_erase _ _ (mem_insert_self j S), update_self, erase_insert_eq_erase]
      exact congrArg _ (prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
    have e' : ∏ i ∈ S, φ (s.2 i) = φ (s.2 j) * ∏ i ∈ S.erase j, φ (s.2 i) := by
      by_cases c : j ∈ S
      · exact (mul_prod_erase _ _ c).symm
      · rw [hS j c, h0, one_mul, erase_eq_of_notMem c]
    refine (mean_bind ..).le.trans ?_
    rw [mean_atOne, e', ← mul_assoc]
    refine (mean_mono _ fun r _ => ih r.1 _ (insert j S) fun i hi => ?_).trans ?_
    · rw [mem_insert, not_or] at hi
      exact (update_of_ne hi.1 ..).trans (hS i hi.2)
    · simp only [← hj, e, ← mul_assoc, mean_mul_const]
      exact mul_le_mul_left (h ..) _

/-! ## Hidden records drawn late -/
/-- Independent draws of the records with the numbers in S. -/
def spread (post : Option β' → PMF (Option β)) (a : ℕ → Option β') : List ℕ → PMF (ℕ → Option β)
  | [] => .pure fun _ => none
  | j :: S => (post (a j)).bind fun b => (spread post a S).map (update · j b)
variable {post : Option β' → PMF (Option β)}
theorem spread_update (a : ℕ → Option β') (j : ℕ) (u : Option β') : ∀ (S : List ℕ) (φ : (ℕ → Option β) → ℝ≥0∞),
    (∀ s b, φ (update s j b) = φ s) → mean (spread post (update a j u) S) φ = mean (spread post a S) φ
  | [], _, _ => rfl
  | i :: S, φ, h => by
    simp only [spread, mean_bind, mean_map]
    by_cases e : i = j
    · subst e; simp only [h, mean_const]; exact spread_update a i u S φ h
    · rw [update_of_ne e]
      exact congrArg _ (funext fun b => spread_update a j u S _ fun s c => by rw [update_comm (Ne.symm e), h])
theorem spread_again (h0 : post none = .pure none) (a : ℕ → Option β') (j : ℕ) : ∀ (S : List ℕ), j ∈ S ∨ a j = none →
    ∀ φ : (ℕ → Option β) → ℝ≥0∞, mean (spread post a S) φ = mean (post (a j)) fun b => mean (spread post a S) fun s => φ (update s j b)
  | [], h, φ => by
    have : update (fun _ : ℕ => (none : Option β)) j none = fun _ => none := update_eq_self j _
    simp [spread, h.resolve_left (by simp), h0, this]
  | i :: S, h, φ => by
    simp only [spread, mean_bind, mean_map]
    by_cases e : i = j
    · subst e; simp only [update_idem, mean_const]
    · rw [mean_comm (post (a j))]
      refine congrArg _ (funext fun b => ?_)
      rw [spread_again h0 a j S (h.imp_left fun m => (List.mem_cons.1 m).resolve_left (Ne.symm e))]
      simp only [update_comm e]
/-- If post gives the law of a record of the first host given that of the second, and each step keeps this reading, then both hosts give one law of result
and common state. -/
theorem atOne_late {step' : (x : Q) → G → Option β' → PMF (R x × G × Option β')} {Ok : Option β' → Prop} (h0 : post none = .pure none) (o0 : Ok none)
    (comm : ∀ x t u, Ok u → (post u).bind (step x t) = (step' x t u).bind fun r => (post r.2.2).map (r.1, r.2.1, ·))
    (keep : ∀ x t u, Ok u → ∀ r ∈ (step' x t u).support, Ok r.2.2) (φ : α → G → ℝ≥0∞) (p : Prog Q R α) (t : G) :
    mean (lawWith (atOne touch step) p (t, fun _ => none)) (fun r => φ r.1 r.2.1) =
      mean (lawWith (atOne touch step') p (t, fun _ => none)) fun r => φ r.1 r.2.1 := by
  suffices H : ∀ (t : G) (a : ℕ → Option β') (S : List ℕ), (∀ j, j ∈ S ∨ a j = none) → (∀ j, Ok (a j)) →
      mean (spread post a S) (fun s => mean (lawWith (atOne touch step) p (t, s)) fun r => φ r.1 r.2.1) =
        mean (lawWith (atOne touch step') p (t, a)) fun r => φ r.1 r.2.1 by
    simpa [spread] using H t (fun _ => none) [] (by simp) fun _ => o0
  induction p with
  | ret b => intro t a S _ _; simp [lawWith]
  | draw l k ih =>
    intro t a S hS ok
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b t a S hS ok)
  | ask x k ih =>
    intro t a S hS ok
    set j := touch x t with hj
    let V : R x → G → (ℕ → Option β) → ℝ≥0∞ := fun y t s => mean (lawWith (atOne touch step) (k y) (t, s)) fun r => φ r.1 r.2.1
    calc _ = mean (post (a j)) fun b => mean (step x t b) fun r => mean (spread post a S) fun s => V r.1 r.2.1 (update s j r.2.2) := by
          simp only [lawWith, mean_bind, mean_atOne]
          rw [spread_again h0 a j S (hS j)]
          simp only [← hj, update_self, update_idem]
          exact congrArg _ (funext fun b => mean_comm ..)
      _ = mean (step' x t (a j)) fun r => mean (post r.2.2) fun b => mean (spread post a S) fun s => V r.1 r.2.1 (update s j b) := by
          have := congrArg (mean · fun r => mean (spread post a S) fun s => V r.1 r.2.1 (update s j r.2.2)) (comm x t (a j) (ok j))
          simpa only [mean_bind, mean_map] using this
      _ = _ := by
          simp only [lawWith, mean_bind, mean_atOne]
          refine mean_congr _ fun r hr => ?_
          rw [← ih r.1 r.2.1 (update a j r.2.2) (j :: S) (fun i => ?_) fun i => ?_]
          · simp only [spread, mean_bind, mean_map, update_self]
            exact congrArg _ (funext fun b => (spread_update a j _ S _ fun s c => by rw [update_idem]).symm)
          · by_cases e : i = j
            · simp [e]
            · simpa [e] using hS i
          · by_cases e : i = j
            · subst e; simpa using keep x t _ (ok _) r hr
            · simpa [e] using ok i
end RimeCapped.Reject
