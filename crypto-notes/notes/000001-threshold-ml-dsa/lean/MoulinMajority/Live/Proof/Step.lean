import MoulinMajority.Live.Proof.FreshPick
/-! # One batch's step in the potential of liveness

A batch's first commit draws its attempt's values. If, at every table that the earlier batches' checks can leave, the
new attempt fails with mean chance at most 1 - p + ε, the chance that no batch is good falls by that factor. The new
attempt's failure is bounded by the one-attempt chance on fresh answers and by the chance that its pick's points are
not new. -/
noncomputable section
namespace MoulinMajority.Live
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

theorem fail_step {β : Type} (D : PMF β) (old : X Bool) (bad : β → X Bool) (T : Tab Ora.Ans) (q : ℝ≥0∞)
    (h : ∀ T', (∃ r ∈ (lazyT Ora.law old T).support, r.2 = T') → ∑' a, D a * lazy Ora.law (bad a) T' true ≤ q) :
    ∑' a, D a * lazy Ora.law (old >>= fun b => if b then bad a else pure false) T true ≤ q * lazy Ora.law old T true := by
  simp only [lazy_bind, PMF.bind_apply]
  calc ∑' a, D a * ∑' r, lazyT Ora.law old T r * lazy Ora.law (if r.1 then bad a else pure false) r.2 true
      = ∑' r, lazyT Ora.law old T r * ∑' a, D a * lazy Ora.law (if r.1 then bad a else pure false) r.2 true := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        congr 1; funext r; congr 1; funext a; ring
    _ ≤ ∑' r, lazyT Ora.law old T r * (if r.1 then q else 0) := by
        refine ENNReal.tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ (lazyT Ora.law old T).support
        · gcongr
          cases hb : r.1
          · simp [lazy_pure, PMF.pure_apply]
          · simp only [if_true]
            exact h r.2 ⟨r, hr, rfl⟩
        · rw [(PMF.apply_eq_zero_iff _ _).2 hr, zero_mul, zero_mul]
    _ = q * lazy Ora.law old T true := by
        rw [lazy_eq_map, PMF.map_apply, ← ENNReal.tsum_mul_left]
        congr 1; funext r
        by_cases hb : r.1 = true
        · simp [hb, mul_comm]
        · simp [hb]

variable (r : Row)
def failsNew {β : Type} (dig : X Bytes) (A : Mat) (wt : β → Digits) (goodOf : β → Option Pick → Bool) (a : β) : X Bool :=
  dig >>= fun mu => pickOffset r (fun y => (call (Ora.h y) : X Out)) A mu (wt a) >>= fun q => pure (!goodOf a q)
def NewAt (A : Mat) (mu : Bytes) (wt : Digits) (T : Tab Ora.Ans) : Prop :=
  Injective (points r A mu wt) ∧ ∀ j, T (.h (points r A mu wt j)) = none

/-- The new attempt fails with mean chance at most u₀ + ε, where u₀ bounds the one-attempt chance on fresh answers and ε the chance
that its points are not new or clash. -/
theorem good_step {β : Type} (D : PMF β) (dig : X Bytes) (A : Mat) (wt : β → Digits) (goodOf : β → Option Pick → Bool)
    (T : Tab Ora.Ans) (u₀ ε : ℝ≥0∞) (Tabs : Tab Ora.Ans → Prop) (hT : ∀ u ∈ (lazyT Ora.law dig T).support, Tabs u.2)
    (one : ∑' a, D a * ∑' o, (each 16 fun _ => (unif Out : PMF Out)) o * ∑' o', (each 16 fun _ => (unif Out : PMF Out)) o' *
      (if goodOf a (pickOf r A (wt a) o o') then 0 else 1) ≤ u₀)
    (fresh : ∀ mu T', Tabs T' → ∑' a, D a * ((if NewAt r A mu (wt a) T' then 0 else 1) +
      ∑' o, (each 16 fun _ => (unif Out : PMF Out)) o * (if Clash r A mu (wt a) T' o then 1 else 0)) ≤ ε) :
    ∑' a, D a * lazy Ora.law (failsNew r dig A wt goodOf a) T true ≤ u₀ + ε := by
  unfold failsNew
  simp only [lazy_bind, PMF.bind_apply]
  have inner (a : β) (mu : Bytes) (T' : Tab Ora.Ans) :
      ∑' q, lazyT Ora.law (pickOffset r (fun y => (call (Ora.h y) : X Out)) A mu (wt a)) T' q * lazy Ora.law (pure (!goodOf a q.1)) q.2 true ≤
        (∑' o, (each 16 fun _ => (unif Out : PMF Out)) o * ∑' o', (each 16 fun _ => (unif Out : PMF Out)) o' *
          (if goodOf a (pickOf r A (wt a) o o') then 0 else 1)) +
        ((if NewAt r A mu (wt a) T' then 0 else 1) +
          ∑' o, (each 16 fun _ => (unif Out : PMF Out)) o * (if Clash r A mu (wt a) T' o then 1 else 0)) := by
    have hF : ∀ q : Option Pick, (fun q => if goodOf a q then (0 : ℝ≥0∞) else 1) q ≤ 1 := fun q => by dsimp only; split_ifs <;> simp
    have e : ∀ q : Option Pick × Tab Ora.Ans, lazy Ora.law (pure (!goodOf a q.1)) q.2 true = (fun q => if goodOf a q then (0 : ℝ≥0∞) else 1) q.1 := fun q => by
      rw [lazy_pure, PMF.pure_apply]; cases h : goodOf a q.1 <;> simp [h]
    simp only [e]
    by_cases hn : NewAt r A mu (wt a) T'
    · rw [if_pos hn, zero_add]
      exact steer_fresh r A mu (wt a) T' hn.1 hn.2 _ hF
    · rw [if_neg hn]
      refine (ex_le_one (lazyT Ora.law (pickOffset r (fun y => (call (Ora.h y) : X Out)) A mu (wt a)) T')
        (fun q => if goodOf a q.1 then (0 : ℝ≥0∞) else 1) fun q => hF q.1).trans ?_
      exact le_add_left (le_add_right le_rfl)
  let Ag (a : β) : ℝ≥0∞ := ∑' o, (each 16 fun _ => (unif Out : PMF Out)) o * ∑' o', (each 16 fun _ => (unif Out : PMF Out)) o' *
    (if goodOf a (pickOf r A (wt a) o o') then 0 else 1)
  let Bg (a : β) (u : Bytes × Tab Ora.Ans) : ℝ≥0∞ := (if NewAt r A u.1 (wt a) u.2 then 0 else 1) +
    ∑' o, (each 16 fun _ => (unif Out : PMF Out)) o * (if Clash r A u.1 (wt a) u.2 o then 1 else 0)
  calc ∑' a, D a * ∑' u, lazyT Ora.law dig T u * ∑' (q : Option Pick × Tab Ora.Ans),
        lazyT Ora.law (pickOffset r (fun y => (call (Ora.h y) : X Out)) A u.1 (wt a)) u.2 q * lazy Ora.law (pure (!goodOf a q.1)) q.2 true
      ≤ ∑' a, D a * ∑' u, lazyT Ora.law dig T u * (Ag a + Bg a u) := by
        gcongr with a u; exact inner a u.1 u.2
    _ = ∑' u, lazyT Ora.law dig T u * ∑' a, D a * (Ag a + Bg a u) := by
        simp only [← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]; congr 1; funext u; congr 1; funext a; ring
    _ ≤ ∑' u, lazyT Ora.law dig T u * (u₀ + ε) := by
        refine ENNReal.tsum_le_tsum fun u => ?_
        by_cases hu : u ∈ (lazyT Ora.law dig T).support
        swap; · rw [(PMF.apply_eq_zero_iff _ _).2 hu, zero_mul, zero_mul]
        gcongr
        rw [show ∑' a, D a * (Ag a + Bg a u) = ∑' a, D a * Ag a + ∑' a, D a * Bg a u by
          rw [← ENNReal.tsum_add]; congr 1; funext a; ring]
        exact add_le_add one (fresh u.1 u.2 (hT u hu))
    _ = u₀ + ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

def listFail {β : Type} (bad : β → X Bool) : List β → X Bool
  | [] => pure true
  | b :: l => do if ← listFail bad l then bad b else pure false

/-- A step that may pass one batch keeps the potential when the new attempt fails with mean chance at most 1 - p'. -/
theorem pot_step {β Ξ : Type} (bad : β → X Bool) (p' : ℝ≥0∞) (hp : p' < 1) (vs : List β) (T : Tab Ora.Ans)
    (M : PMF (Option Ξ)) (L : Ξ → PMF β) (Tabs : Tab Ora.Ans → Prop)
    (hT : ∀ u ∈ (lazyT Ora.law (listFail bad vs) T).support, Tabs u.2)
    (new : ∀ ξ ∈ M.support, ∀ ξ', ξ = some ξ' → ∀ T', Tabs T' → ∑' a, L ξ' a * lazy Ora.law (bad a) T' true ≤ 1 - p')
 :
    ∑' ξ, M ξ * (match ξ with
        | none => (1 - p')⁻¹ ^ vs.length * lazy Ora.law (listFail bad vs) T true
        | some ξ => (1 - p')⁻¹ ^ (vs.length + 1) * ∑' a, L ξ a * lazy Ora.law (listFail bad (a :: vs)) T true) ≤
      (1 - p')⁻¹ ^ vs.length * lazy Ora.law (listFail bad vs) T true := by
  have one (ξ : Ξ) (hξ : some ξ ∈ M.support) : (1 - p')⁻¹ ^ (vs.length + 1) * ∑' a, L ξ a * lazy Ora.law (listFail bad (a :: vs)) T true ≤
      (1 - p')⁻¹ ^ vs.length * lazy Ora.law (listFail bad vs) T true := by
    have h := fail_step (L ξ) (listFail bad vs) bad T (1 - p') fun T' ⟨u, hu, e⟩ => new (some ξ) hξ ξ rfl T' (e ▸ hT u hu)
    simp only [listFail] at h ⊢
    have ne : (1 - p') ≠ 0 := (tsub_pos_of_lt hp).ne'
    have nt : (1 - p') ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    calc (1 - p')⁻¹ ^ (vs.length + 1) * ∑' a, L ξ a * lazy Ora.law (listFail bad vs >>= fun b => if b then bad a else pure false) T true
        ≤ (1 - p')⁻¹ ^ (vs.length + 1) * ((1 - p') * lazy Ora.law (listFail bad vs) T true) := by gcongr
      _ = (1 - p')⁻¹ ^ vs.length * lazy Ora.law (listFail bad vs) T true := by
        rw [pow_succ, mul_assoc, ← mul_assoc (1 - p')⁻¹, ENNReal.inv_mul_cancel ne nt, one_mul]
  calc _ ≤ ∑' ξ, M ξ * ((1 - p')⁻¹ ^ vs.length * lazy Ora.law (listFail bad vs) T true) := by
        refine ENNReal.tsum_le_tsum fun ξ => ?_
        by_cases hξ : ξ ∈ M.support
        swap; · rw [(PMF.apply_eq_zero_iff _ _).2 hξ, zero_mul, zero_mul]
        gcongr
        cases ξ with
        | none => exact le_rfl
        | some ξ => exact one ξ hξ
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end MoulinMajority.Live
