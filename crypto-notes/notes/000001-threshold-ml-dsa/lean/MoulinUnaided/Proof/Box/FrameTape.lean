import MoulinUnaided.Proof.Box.FrameMean
import MoulinUnaided.Proof.Box.LawPlan
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {S S' α α' β β' : Type}

def Program.Takes : Program S α → ℕ → Prop
  | ret _, _ => True
  | fresh ι _ k, m | mul ι _ _ _ k, m => Fintype.card ι ≤ m ∧ ∀ v, (k v).Takes (m - Fintype.card ι)
  | tell _ _ _ k, m => ∀ v, (k v).Takes m
  | need _ k, m => k.Takes m
def Program.places (view : ℕ → Fp) : Program Unit β → ℕ → ℕ
  | ret _, _ => 0
  | fresh ι _ k, w | mul ι _ _ _ k, w => Fintype.card ι + (k fun _ => ()).places view w
  | tell ι _ _ k, w => (k (since ι view w)).places view (w + Fintype.card ι)
  | need _ k, w => k.places view w
abbrev Program.Image (φ : S → S') (ψ : α → α') : Program S α → Program S' α' → Prop := Maps φ fun a a' => ψ a = a'

theorem Program.Takes.mono {c : Program S α} : ∀ {m m'}, c.Takes m → m ≤ m' → c.Takes m' := by
  induction c with
  | ret a => exact fun _ _ => trivial
  | fresh ι i k ih => exact fun h hm => ⟨h.1.trans hm, fun v => ih v (h.2 v) (by omega)⟩
  | mul ι i x y k ih => exact fun h hm => ⟨h.1.trans hm, fun v => ih v (h.2 v) (by omega)⟩
  | tell ι i x k ih => exact fun h hm v => ih v (h v) hm
  | need p k ih => exact fun h hm => ih h hm
theorem Program.Takes.bind {c : Program S α} {f : α → Program S β} {m' : ℕ} (hf : ∀ a, (f a).Takes m') :
    ∀ {m}, c.Takes m → (c >>= f).Takes (m + m') := by
  induction c with
  | ret a => exact fun _ => (hf a).mono (by omega)
  | fresh ι i k ih => exact fun h => ⟨h.1.trans (by omega), fun v => (ih v (h.2 v)).mono (by have := h.1; omega)⟩
  | mul ι i x y k ih => exact fun h => ⟨h.1.trans (by omega), fun v => (ih v (h.2 v)).mono (by have := h.1; omega)⟩
  | tell ι i x k ih => exact fun h v => ih v (h v)
  | need p k ih => exact fun h => ih h
theorem Program.Maps.bind {φ : S → S'} {R : α → α' → Prop} {R' : β → β' → Prop} {c : Program S α} {c' : Program S' α'}
    {f : α → Program S β} {f' : α' → Program S' β'} (h : Maps φ R c c') (hf : ∀ a a', R a a' → Maps φ R' (f a) (f' a')) :
    Maps φ R' (c >>= f) (c' >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | fresh _ ih => exact .fresh ih
  | mul _ ih => exact .mul ih
  | tell _ ih => exact .tell ih
  | need _ ih => exact .need ih
theorem Program.Image.out {φ : S → S'} {ψ : α → α'} {c : Program S α} {c' : Program S' α'} (h : Image φ ψ c c') (sup : ℕ → S)
    (view : ℕ → Fp) : ∀ u w, c'.out (φ ∘ sup) view u w = (c.out sup view u w).map ψ := by
  induction h with
  | ret h => exact fun _ _ => congrArg some h.symm
  | fresh _ ih => exact fun _ _ => ih _ _ _
  | mul _ ih => exact fun _ _ => ih _ _ _
  | tell _ ih => exact fun _ _ => ih _ _ _
  | need _ ih => intro u w; simp only [Program.out]; split_ifs; exacts [ih u w, rfl]
theorem Program.Maps.exact [AddCommGroup S] [Module Fp S] {φ : S →ₗ[Fp] Fp} {R : α → α' → Prop} {c : Program S α}
    {c' : Program Fp α'} (h : Maps φ R c c') (sup : ℕ → S) (view : ℕ → Fp) :
    ∀ u w, c.Exact φ sup view u w ↔ c'.Exact .id (φ ∘ sup) view u w := by
  induction h with
  | ret h => exact fun _ _ => Iff.rfl
  | fresh _ ih => exact fun _ _ => ih _ _ _
  | mul _ ih => exact fun _ _ => and_congr Iff.rfl (ih _ _ _)
  | tell _ ih => exact fun _ _ => and_congr Iff.rfl (ih _ _ _)
  | need _ ih => exact ih

theorem since_congr (ι : Type) [Fintype ι] {x x' : ℕ → α} {u : ℕ} (e : ∀ w, u ≤ w → x w = x' w) :
    since ι x u = since ι x' u := funext fun _ => e _ (Nat.le_add_right _ _)
theorem Program.late {sup sup' view : ℕ → Fp} (c : Program Fp α) : ∀ u w, (∀ z, u ≤ z → sup z = sup' z) →
    c.out sup view u w = c.out sup' view u w ∧ (c.Exact .id sup view u w ↔ c.Exact .id sup' view u w) := by
  induction c with
  | ret a => exact fun _ _ _ => ⟨rfl, Iff.rfl⟩
  | fresh ι i k ih =>
    intro u w e
    simp only [out, Exact, since_congr ι e]
    exact ih _ _ _ fun z hz => e z (by omega)
  | mul ι i x y k ih =>
    intro u w e
    simp only [out, Exact, since_congr ι e]
    exact (ih _ _ _ fun z hz => e z (by omega)).imp id (and_congr Iff.rfl)
  | tell ι i x k ih => exact fun u w e => (ih _ _ _ e).imp id (and_congr Iff.rfl)
  | need p k ih => intro u w e; simp only [out, Exact, (ih u w e).1]; exact ⟨trivial, (ih u w e).2⟩

theorem mean_block {N u : ℕ} (ι : Type) [Fintype ι] (h : u + Fintype.card ι ≤ N) (F : (ι → Fp) → (Fin N → Fp) → ℝ≥0∞)
    (hF : ∀ v τ τ', (∀ z, u + Fintype.card ι ≤ z → nth τ z = nth τ' z) → F v τ = F v τ') :
    avg (unif (Fin N → Fp)) (fun τ => F (since ι (nth τ) u) τ) =
      avg (unif (ι → Fp)) fun v => avg (unif (Fin N → Fp)) (F v) := by
  set n := Fintype.card ι
  let e := Fintype.equivFin ι
  let laid (v : ι → Fp) (τ : Fin N → Fp) : Fin N → Fp := fun z =>
    if hz : u ≤ z ∧ z < u + n then v (e.symm ⟨z - u, by omega⟩) else τ z
  have read (v τ) : since ι (nth (laid v τ)) u = v := funext fun i => by
    have := (e i).2
    show nth _ (u + e i) = _
    rw [nth, dif_pos (by omega)]
    simp only [laid, Nat.add_sub_cancel_left]
    rw [dif_pos (by omega), Fin.eta, e.symm_apply_apply]
  let swap (p : (ι → Fp) × (Fin N → Fp)) : (ι → Fp) × (Fin N → Fp) := (since ι (nth p.2) u, laid p.1 p.2)
  have twice : Involutive swap := fun p => by
    refine Prod.ext (read _ _) (funext fun z => ?_)
    simp only [swap, laid]
    split_ifs with hz
    · show nth _ (u + e _) = _
      rw [e.apply_symm_apply, nth, dif_pos (by simp only; omega)]
      exact congrArg p.2 (Fin.ext (by simp only; omega))
    · rfl
  rw [← mean_const (unif (ι → Fp)) (avg _ _),
    ← mean_unif_prod fun p : (ι → Fp) × (Fin N → Fp) => F (since ι (nth p.2) u) p.2,
    ← mean_unif_prod fun p : (ι → Fp) × (Fin N → Fp) => F p.1 p.2, ← mean_unif_equiv twice.toPerm]
  refine congrArg _ (funext fun p => ?_)
  show F (since ι (nth (laid p.1 p.2)) u) (laid p.1 p.2) = _
  rw [read]
  refine hF _ _ _ fun z hz => ?_
  unfold nth
  split_ifs with hN
  · exact dif_neg (by simp only; omega)
  · rfl

theorem card_fun (ι : Type) [Fintype ι] : (Fintype.card (ι → Fp) : ℝ≥0∞)⁻¹ = (Fintype.card Fp : ℝ≥0∞)⁻¹ ^ Fintype.card ι := by
  rw [Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
theorem tape_total {N : ℕ} {c : Program Fp α} {c₀ : Program Unit β} {R : α → β → Prop} (h : Program.Maps (fun _ => ()) R c c₀)
    (view : ℕ → Fp) (F : α → ℝ≥0∞) : ∀ u w, u ≤ N → c.Takes (N - u) →
    avg (unif (Fin N → Fp)) (fun τ => if c.Exact .id (nth τ) view u w then (c.out (nth τ) view u w).elim 0 F else 0) =
      (Fintype.card Fp : ℝ≥0∞)⁻¹ ^ c₀.places view w * c.total view w fun a _ => F a := by
  induction h with
  | ret _ => intro u w _ _; simp [Program.Exact, Program.out, Program.places, Program.total]
  | @fresh ι i k k' _ ih =>
    intro u w hu ht
    have h1 := ht.1
    replace ih (v : ι → Fp) (u w) (hu ht) : _ = _ ^ (k' fun _ => ()).places view w * _ := ih v u w hu ht
    refine (mean_block (N := N) (u := u) ι (by omega) (fun v τ => if (k v).Exact .id (nth τ) view (u + Fintype.card ι) w then
      ((k v).out (nth τ) view (u + Fintype.card ι) w).elim 0 F else 0) fun v τ τ' e => by
        rw [((k v).late _ w e).1, if_congr ((k v).late _ w e).2 rfl rfl]).trans ?_
    rw [mean_congr _ fun v _ => ih v _ w (by omega) (by rw [← Nat.sub_sub]; exact ht.2 v), mean_mul, mean_unif,
      card_fun, Program.places, pow_add, ← mul_assoc, mul_comm (_ ^ _)]
    rfl
  | @mul ι i x y k k' _ ih =>
    intro u w hu ht
    have h1 := ht.1
    replace ih (v : ι → Fp) (u w) (hu ht) : _ = _ ^ (k' fun _ => ()).places view w * _ := ih v u w hu ht
    refine Eq.trans (mean_congr _ fun τ _ => ?_) <| (mean_block (N := N) (u := u) ι (by omega) (fun v τ => if (∀ i, v i = x i * y i) ∧
      (k v).Exact .id (nth τ) view (u + Fintype.card ι) w then
      ((k v).out (nth τ) view (u + Fintype.card ι) w).elim 0 F else 0) fun v τ τ' e => by
        rw [((k v).late _ w e).1, if_congr (and_congr Iff.rfl ((k v).late _ w e).2) rfl rfl]).trans ?_
    · exact if_congr Iff.rfl rfl rfl
    have one (v : ι → Fp) := ih v _ w (show u + Fintype.card ι ≤ N by omega) (by rw [← Nat.sub_sub]; exact ht.2 v)
    simp only [ite_and, mean_ite, one, ← funext_iff, eq_comm (b := fun i => x i * y i)]
    rw [mean_unif, sum_pin, card_fun, Program.places, pow_add, mul_assoc]
    rfl
  | @tell ι i x k k' _ ih =>
    intro u w hu ht
    simp only [Program.Exact, Program.out, Program.total, Program.places, ite_and, mean_ite, ih _ u _ hu (ht _), LinearMap.id_apply,
      ← funext_iff]
    split_ifs with e
    · rw [show since ι view w = x from e]
    · exact (mul_zero _).symm
  | @need p k k' _ ih =>
    intro u w hu ht
    by_cases hp : p
    · simp only [Program.Exact, Program.out, Program.total, Program.places, if_pos hp, ih u w hu ht]
    · simp [Program.out, Program.total, if_neg hp]
end MoulinUnaided.Box
