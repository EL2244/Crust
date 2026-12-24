import Common.Tools.OracleTable
/-! A value that a random oracle gives at a point with fresh bytes is a new draw until a call holds these bytes. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common
open scoped ENNReal
variable {Z B Fr W α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- A value at a new point shows only in runs that call this point. -/
theorem realSalts_unseen (p : Prog Z V α) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) (x : Z) (T : Tab V) (w : Option (V x)) :
    mean (lawWith (ro ν) p (update T x w)) (fun r => φ r.1) ≤
      mean (lawWith (ro ν) p T) (fun r => φ r.1 + ind (r.2 x ≠ none)) + ind (T x ≠ none) := by
  have one (q : Prog Z V α) (T : Tab V) : mean (lawWith (ro ν) q T) (fun r => φ r.1) ≤ 1 := mean_le_one _ fun _ => hφ _
  by_cases hT : T x = none
  swap
  · rw [ind_pos hT]; exact le_add_left (one _ _)
  refine le_add_right ?_
  induction p using Prog.induction_do generalizing T with
  | hp a => simp only [mean_lawWith_pure]; exact le_self_add
  | hs β l k ih =>
    simp only [mean_lawWith_sample_seq]
    exact mean_mono _ fun b _ => ih b T hT
  | hc z k ih =>
    simp only [mean_lawWith_call_seq]
    by_cases e : z = x
    · subst e
      refine (mean_le_one _ fun _ => one _ _).trans (le_mean _ fun r hr => le_mean _ fun u hu => le_add_left (ind_pos ?_).ge)
      refine lawWith_inv (Inv := fun T : Tab V => T z ≠ none) (fun y T i u hu => ?_) _ ?_ u hu
      · rw [(mem_ro ν hu).1]
        by_cases c : z = y
        · subst c; simp
        · rwa [update_of_ne c]
      · rw [(mem_ro ν hr).1]; simp
    · have e' : update T x w z = T z := update_of_ne e ..
      cases c : T z with
      | some v =>
        rw [ro_some ν (e'.trans c), ro_some ν c, mean_pure, mean_pure]
        exact ih v T hT
      | none =>
        rw [ro_none ν (e'.trans c), ro_none ν c, mean_map, mean_map]
        refine mean_mono _ fun v _ => ?_
        rw [update_comm (Ne.symm e)]
        exact ih v _ ((update_of_ne (Ne.symm e) ..).trans hT)

/-- The number of marked points at which the table holds a value. -/
def realSaltsHeld (o : Z → Bool) (T : Tab V) : ℕ∞ := {z | o z ∧ T z ≠ none}.encard

theorem realSalts_held {o : Z → Bool} (z : Z) (T : Tab V) (r : V z × Tab V) (hr : r ∈ (ro ν z T).support) :
    realSaltsHeld o r.2 ≤ realSaltsHeld o T + (1 * (o z).toNat : ℕ) := by
  rw [(mem_ro ν hr).1]
  unfold realSaltsHeld
  cases e : o z with
  | true =>
    refine (Set.encard_le_encard (t := insert z {z | o z ∧ T z ≠ none}) fun y hy => ?_).trans ((Set.encard_insert_le _ _).trans (by simp))
    by_cases c : y = z
    exacts [.inl c, .inr ⟨hy.1, by simpa [c] using hy.2⟩]
  | false =>
    refine le_add_right (Set.encard_le_encard fun y hy => ⟨hy.1, ?_⟩)
    have c : y ≠ z := fun c => by have := hy.1; rw [c, e] at this; cases this
    simpa [c] using hy.2

variable [Fintype Fr] [Nonempty Fr] (pt : Fr → B → Z) (out : (b : Fr) → (z : B) → V (pt b z) → W) (μ : PMF W)

/-- An honest draw hashes fresh bytes. -/
def realSaltsHashed : (c : Z ⊕ B) → Prog Z V (Two V (fun _ => W) c)
  | .inl z => call z
  | .inr z => sample (unif Fr) >>= fun b => out b z <$> call (pt b z)

/-- An honest draw is a new draw. -/
def realSaltsDrawn : (c : Z ⊕ B) → Prog Z V (Two V (fun _ => W) c)
  | .inl z => call z
  | .inr _ => sample μ

variable {ν pt out μ} {o : Z → Bool}

theorem realSalts_guess (ho : ∀ b z, o (pt b z)) (inj : ∀ z, Injective (pt · z)) (z : B) {T : Tab V} {q : ℕ}
    (hT : realSaltsHeld o T ≤ q) : mean (unif Fr) (fun b => ind (T (pt b z) ≠ none)) ≤ q / Fintype.card Fr := by
  refine mean_unif_set {b | T (pt b z) ≠ none} q (le_trans ?_ hT)
  rw [← (inj z).encard_image]
  exact Set.encard_le_encard fun _ ⟨b, hb, e⟩ => e ▸ ⟨ho b z, hb⟩

theorem realSalts_run (ho : ∀ b z, o (pt b z)) (inj : ∀ z, Injective (pt · z)) (law : ∀ b z, (ν (pt b z)).map (out b z) = μ)
    {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) {D : Prog (Z ⊕ B) (Two V fun _ => W) α} {p s q : ℕ}
    (hp : D.Calls (Sum.elim o fun _ => false) p) (hs : D.Calls Sum.isRight s) {T : Tab V}
    (hT : realSaltsHeld o T + (p + s : ℕ) ≤ q) :
    mean (lawWith (ro ν) (D.via (realSaltsHashed pt out)) T) (fun r => φ r.1) ≤
      mean (lawWith (ro ν) (D.via (realSaltsDrawn μ)) T) (fun r => φ r.1) + s * (q / Fintype.card Fr) := by
  induction D using Prog.induction_do generalizing p s T with
  | hp a => exact le_self_add
  | hs β l k ih =>
    simp only [via_bind, via_sample, mean_lawWith_sample_seq]
    rw [← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hp b) (hs b) hT
  | hc c k ih =>
    rcases c with z | z
    · simp only [via_bind, via_call, realSaltsHashed, realSaltsDrawn, mean_lawWith_call_seq]
      rw [← mean_add_const]
      refine mean_mono _ fun r hr => ih r.1 (hp.2 r.1) (hs.2 r.1) (le_trans ?_ hT)
      refine (add_le_add_left (realSalts_held ν z T r hr) _).trans (le_of_eq ?_)
      have : (o z).toNat ≤ p := hp.1
      rw [add_assoc, ← Nat.cast_add]
      congr 2
      simp only [Sum.elim_inl, Sum.isRight_inl, Bool.toNat_false]
      omega
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s from hs.1)
      have hp' (a) : (k a).Calls (Sum.elim o fun _ => false) p := hp.2 a
      have hs' (a) : (k a).Calls Sum.isRight s := hs.2 a
      let right (a : W) := lawWith (ro ν) ((k a).via (realSaltsDrawn μ)) T
      have one (b : Fr) : mean (ro ν (pt b z) T) (fun r =>
          mean (lawWith (ro ν) ((k (out b z r.1)).via (realSaltsHashed pt out)) r.2) fun u => φ u.1) ≤
            mean μ (fun a => mean (right a) fun u => φ u.1 + ind (u.2 (pt b z) ≠ none)) + s * (q / Fintype.card Fr) := by
        cases e : T (pt b z) with
        | some v =>
          refine le_add_right ((mean_le_one _ fun _ => mean_le_one _ fun _ => hφ _).trans
            (le_mean _ fun a _ => le_mean _ fun u hu => le_add_left (ind_pos ?_).ge))
          refine lawWith_inv (Inv := fun T : Tab V => T (pt b z) ≠ none) (fun y T i u hu => ?_) _ (by simp [e]) u hu
          rw [(mem_ro ν hu).1]
          by_cases c : pt b z = y
          · subst c; simp
          · rwa [update_of_ne c]
        | none =>
          rw [ro_none ν e, mean_map, ← law b z, mean_map, ← mean_add_const]
          refine mean_mono _ fun v hv => (ih _ (hp' _) (hs' _) (le_trans ?_ hT)).trans (add_le_add_left ?_ _)
          · have := realSalts_held ν (o := o) (pt b z) T (v, update T (pt b z) (some v))
              (by rw [ro_none ν e]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨v, hv, rfl⟩)
            refine (add_le_add_left this _).trans (le_of_eq ?_)
            rw [ho, add_assoc, ← Nat.cast_add]
            congr 2
            simp only [Bool.toNat_true]
            omega
          · simpa only [ind_neg (not_not.2 e), add_zero] using realSalts_unseen ν _ hφ (pt b z) T (some v)
      simp only [via_bind, via_call, realSaltsHashed, realSaltsDrawn, bind_assoc, bind_map_left, mean_lawWith_sample_seq,
        mean_lawWith_call_seq]
      refine (mean_mono _ fun b _ => one b).trans ?_
      rw [mean_add_const, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
      refine add_le_add_left ?_ _
      rw [mean_comm, ← mean_add_const]
      refine mean_mono _ fun a _ => ?_
      rw [mean_comm, ← mean_add_const]
      refine mean_mono _ fun u hu => ?_
      rw [mean_add, mean_const]
      refine add_le_add_right (realSalts_guess ho inj z ?_) _
      have calls : ((k a).via (realSaltsDrawn μ)).Calls o (1 * p) := Prog.Calls.via (fun c => by
        rcases c with y | y
        exacts [(Prog.Calls.call y).mono (one_mul _).ge, .sample _ _]) (hp' a)
      refine (lawWith_grows (k := 1) (realSalts_held ν) calls.law T u hu).trans (le_trans (add_le_add_right ?_ _) hT)
      exact Nat.cast_le.2 (by omega)

end SeedEngine.Specified.Proof
