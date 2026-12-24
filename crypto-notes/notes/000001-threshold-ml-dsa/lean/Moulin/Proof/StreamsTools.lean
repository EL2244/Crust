import Common.Tools.Mean
/-! # Mask streams: tools on uniform noise -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function
open scoped ENNReal

/-- A part of a value that can be read and written. -/
structure Lens (A B : Type) where
  get : A → B
  set : A → B → A
  get_set : ∀ a b, get (set a b) = b
  set_get : ∀ a, set a (get a) = a
  set_set : ∀ a b b', set (set a b) b' = set a b'
variable {A B ι κ X : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
theorem Lens.redraw (L : Lens A B) (F : A → ℝ≥0∞) :
    mean (unif A) F = mean (unif A) fun a => mean (unif B) fun b => F (L.set a b) := by
  let e : A × B ≃ A × B :=
    { toFun := fun x => (L.set x.1 x.2, L.get x.1), invFun := fun x => (L.set x.1 x.2, L.get x.1)
      left_inv := fun x => by simp only [L.set_set, L.set_get, L.get_set]
      right_inv := fun x => by simp only [L.set_set, L.set_get, L.get_set] }
  have h := mean_unif_equiv e fun x => F x.1
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const] at h
  exact h.symm

/-- The function `g` with the values `v k` at the points `e k` for which `S k` holds. -/
def patch (g : ι → X) (e : κ → ι) (S : κ → Prop) (v : κ → X) (x : ι) : X :=
  if h : ∃ k, S k ∧ e k = x then v h.choose else g x
theorem patch_at {g : ι → X} {e : κ → ι} (he : Injective e) {S : κ → Prop} (v : κ → X) {k : κ} (hk : S k) :
    patch g e S v (e k) = v k := by
  have h : ∃ k', S k' ∧ e k' = e k := ⟨k, hk, rfl⟩
  rw [patch, dif_pos h, he h.choose_spec.2]
theorem patch_off {g : ι → X} {e : κ → ι} {S : κ → Prop} (v : κ → X) {x : ι} (h : ∀ k, S k → e k ≠ x) :
    patch g e S v x = g x := dif_neg fun ⟨k, a, b⟩ => h k a b
variable [Fintype ι] [Fintype κ] [Fintype X] [Nonempty X]
theorem mean_patch [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : Injective e) (S : κ → Prop) (F : (ι → X) → ℝ≥0∞) :
    mean (unif (ι → X)) F = mean (unif (κ → X)) fun v => mean (unif (ι → X)) fun g => F (patch g e S v) := by
  let sw (g : ι → X) (v : κ → X) : κ → X := fun k => if S k then g (e k) else v k
  have inv (x : (κ → X) × (ι → X)) : (sw (patch x.2 e S x.1) (sw x.2 x.1), patch (patch x.2 e S x.1) e S (sw x.2 x.1)) = x := by
    refine Prod.ext (funext fun k => ?_) (funext fun y => ?_)
    · by_cases h : S k
      · simp only [sw, if_pos h, patch_at he _ h]
      · simp only [sw, if_neg h]
    · by_cases h : ∃ k, S k ∧ e k = y
      · obtain ⟨k, hk, rfl⟩ := h
        simp only [patch_at he _ hk, sw, if_pos hk]
      · push Not at h
        simp only [patch_off _ h]
  let E : (κ → X) × (ι → X) ≃ (κ → X) × (ι → X) :=
    { toFun := fun x => (sw x.2 x.1, patch x.2 e S x.1), invFun := fun x => (sw x.2 x.1, patch x.2 e S x.1)
      left_inv := inv, right_inv := inv }
  have h := mean_unif_equiv E fun x => F x.2
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const] at h
  exact h.symm
/-- Some values of a uniform function inside the noise may be drawn first, at points that depend on the rest. -/
theorem Lens.resample [DecidableEq ι] [DecidableEq κ] (L : Lens A (ι → X)) (e : A → κ → ι) (he : ∀ a, Injective (e a)) (hs : ∀ a g, e (L.set a g) = e a)
    (S : κ → Prop) (G : A → ℝ≥0∞) :
    mean (unif A) G = mean (unif (κ → X)) fun v => mean (unif A) fun a => G (L.set a (patch (L.get a) (e a) S v)) := by
  rw [L.redraw G, mean_comm (unif (κ → X)), L.redraw fun a => mean (unif (κ → X)) fun v => G (L.set a (patch (L.get a) (e a) S v))]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_patch (he a) S, mean_comm]
  simp only [L.set_set, L.get_set, hs]
/-- One value. -/
theorem mean_fun_unit (F : X → ℝ≥0∞) : mean (unif (Unit → X)) (fun v => F (v ())) = mean (unif X) F :=
  mean_unif_congr (Equiv.funUnique Unit X) F
theorem mean_update [DecidableEq ι] (i : ι) (F : (ι → X) → ℝ≥0∞) :
    mean (unif (ι → X)) F = mean (unif X) fun s => mean (unif (ι → X)) fun g => F (update g i s) := by
  rw [Lens.redraw ⟨fun g => g i, fun g s => update g i s, fun _ _ => update_self .., fun _ => update_eq_self ..,
    fun _ _ _ => update_idem ..⟩ F, mean_comm]

/-! ## Values with a given sum -/
section Fill
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq ι] [Nonempty ι]
/-- The value at `p` makes the sum over `U` equal to `C`. -/
def fixAt (p : ι) (U : Finset ι) (C : G) (τ : ι → G) : ι → G := update τ p (C - ∑ k ∈ U.erase p, τ k)
omit [Fintype G] [Fintype ι] [Nonempty ι] in
theorem sum_update_erase (U : Finset ι) {p q : ι} (hq : q ∈ U) (hne : q ≠ p) (τ : ι → G) (s : G) :
    ∑ k ∈ U.erase p, update τ q s k = s + ∑ k ∈ (U.erase p).erase q, τ k := by
  rw [sum_update_of_mem (mem_erase.2 ⟨hne, hq⟩), sdiff_singleton_eq_erase]
omit [Nonempty ι] in
theorem mean_pivot {U : Finset ι} {p q : ι} (hp : p ∈ U) (hq : q ∈ U) (C : G) (F : (ι → G) → ℝ≥0∞) :
    mean (unif (ι → G)) (fun τ => F (fixAt p U C τ)) = mean (unif (ι → G)) fun τ => F (fixAt q U C τ) := by
  by_cases e : p = q
  · rw [e]
  have key {p q : ι} (hp : p ∈ U) (hq : q ∈ U) (e : p ≠ q) (τ : ι → G) :
      fixAt q U C (update (fixAt p U C τ) q (τ p)) = fixAt p U C τ := by
    have : ∑ k ∈ U.erase q, update (fixAt p U C τ) q (τ p) k = C - τ q := by
      rw [sum_congr rfl fun k hk => update_of_ne (ne_of_mem_erase hk) .., fixAt, sum_update_erase U hp e,
        ← add_sum_erase (U.erase p) τ (mem_erase.2 ⟨Ne.symm e, hq⟩), erase_right_comm]
      abel
    rw [fixAt, this, update_idem, sub_sub_cancel]
    refine update_eq_self_iff.2 ?_
    rw [fixAt, update_of_ne (Ne.symm e)]
  have back {p q : ι} (hp : p ∈ U) (hq : q ∈ U) (e : p ≠ q) (τ : ι → G) :
      update (fixAt q U C (update (fixAt p U C τ) q (τ p))) p (update (fixAt p U C τ) q (τ p) q) = τ := by
    rw [key hp hq e, update_self, fixAt, update_idem, update_eq_self]
  let E : (ι → G) ≃ (ι → G) :=
    { toFun := fun τ => update (fixAt p U C τ) q (τ p), invFun := fun τ => update (fixAt q U C τ) p (τ q)
      left_inv := back hp hq e, right_inv := back hq hp (Ne.symm e) }
  rw [← mean_unif_equiv E fun τ => F (fixAt q U C τ)]
  exact congrArg _ (funext fun τ => congrArg F (key hp hq e τ).symm)
def piv (U : Finset ι) : ι := Classical.epsilon (· ∈ U)
omit [Fintype ι] [DecidableEq ι] in
theorem piv_mem {U : Finset ι} (h : U.Nonempty) : piv U ∈ U := Classical.epsilon_spec (p := (· ∈ U)) h
/-- The stored values off `U`, and on `U` the noise with the sum `C`. -/
def fill (U : Finset ι) (C : G) (st : ι → Option G) (τ : ι → G) (k : ι) : G :=
  if k ∈ U then fixAt (piv U) U C τ k else (st k).getD 0
theorem mean_fill {U : Finset ι} {i : ι} (hi : i ∈ U) (hU : (U.erase i).Nonempty) (C : G) (st : ι → Option G)
    (F : (ι → G) → ℝ≥0∞) : mean (unif (ι → G)) (fun τ => F (fill U C st τ)) =
      mean (unif G) fun s => mean (unif (ι → G)) fun τ => F (fill (U.erase i) (C - s) (update st i (some s)) τ) := by
  have hq := piv_mem hU
  refine (mean_pivot (piv_mem ⟨i, hi⟩) (mem_of_mem_erase hq) C fun g => F fun k => if k ∈ U then g k else (st k).getD 0).trans ?_
  rw [mean_update i]
  refine congrArg _ (funext fun s => congrArg _ (funext fun τ => congrArg F (funext fun k => ?_)))
  by_cases e : k = i
  · subst e
    rw [if_pos hi, fill, if_neg (notMem_erase _ _), update_self, fixAt, update_of_ne (ne_of_mem_erase hq).symm, update_self]; rfl
  · by_cases hk : k ∈ U
    · rw [if_pos hk, fill, if_pos (mem_erase.2 ⟨e, hk⟩), fixAt, fixAt]
      by_cases c : k = piv (U.erase i)
      · rw [c, update_self, update_self, sum_update_erase U hi (ne_of_mem_erase hq).symm, erase_right_comm, sub_sub]
      · rw [update_of_ne c, update_of_ne c, update_of_ne e]
    · rw [if_neg hk, fill, if_neg fun h => hk (mem_of_mem_erase h), update_of_ne e]
theorem mean_fill_new {U : Finset ι} (hU : U.Nonempty) (Z : G) (st : ι → Option G) (F : G → (ι → G) → ℝ≥0∞) :
    mean (unif (ι → G)) (fun s => F (Z + ∑ k ∈ U, s k) fun k => if k ∈ U then s k else (st k).getD 0) =
      mean (unif G) fun Y => mean (unif (ι → G)) fun τ => F Y (fill U (Y - Z) st τ) := by
  have hp := piv_mem hU
  rw [mean_update (piv U), mean_comm, mean_comm (unif G)]
  refine congrArg _ (funext fun τ => ?_)
  rw [← mean_unif_equiv (Equiv.subRight (Z + ∑ k ∈ U.erase (piv U), τ k))]
  refine congrArg _ (funext fun Y => ?_)
  rw [sum_update_of_mem hp, sdiff_singleton_eq_erase, Equiv.subRight_apply, ← sub_sub]
  congr 1
  abel
omit [Fintype G] [Fintype ι] in
theorem fill_single (i : ι) (C : G) (st : ι → Option G) (τ : ι → G) : fill {i} C st τ i = C := by
  have : piv ({i} : Finset ι) = i := mem_singleton.1 (piv_mem (singleton_nonempty i))
  simp [fill, fixAt, this]
end Fill

/-- A uniform value lies in a finite set with chance at most its size over the size of the type. -/
theorem mean_mem (S : Finset X) : mean (unif X) (fun x => ind (x ∈ S)) ≤ #S * (Fintype.card X : ℝ≥0∞)⁻¹ :=
  mean_ind_mem_le _ (fun a => (unif_apply a).le) (S : Set X) #S (Set.encard_coe_eq_coe_finsetCard S).le
end Moulin.Streams
