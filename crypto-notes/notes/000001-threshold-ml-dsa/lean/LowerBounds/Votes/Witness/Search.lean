import LowerBounds.Votes.Proof.Cert.Hops
/-! Search for a hidden point of a random oracle. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

namespace Adv
variable {Party S P Y C : Type}

def asked (st : Party → S) (G : P → Y) : Adv Party S P Y C → List P
  | out _ => []
  | rd i k => asked st G (k (st i))
  | call p k => p :: asked st G (k (G p))

theorem run_congr (st : Party → S) (G G' : P → Y) : ∀ T : Adv Party S P Y C,
    (∀ v ∈ asked st G T, G v = G' v) → run st G T = run st G' T ∧ asked st G T = asked st G' T := by
  intro T
  induction T with
  | out c => intro _; exact ⟨rfl, rfl⟩
  | rd i k ih => intro h; exact ih _ h
  | call p k ih =>
    intro h
    have hp : G p = G' p := h p (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := ih (G p) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [run, asked, ← hp]
    exact ⟨h1, by rw [h2]⟩

theorem asked_length (st : Party → S) (G : P → Y) : ∀ (T : Adv Party S P Y C) (q r : ℕ), T.Bnd q r →
    (asked st G T).length ≤ q := by
  intro T
  induction T with
  | out c => intros; simp [asked]
  | rd i k ih => intro q r h; exact ih _ q (r - 1) (h.2 _)
  | call p k ih =>
    intro q r h
    have := ih (G p) (q - 1) r (h.2 _)
    have hq : 0 < q := h.1
    simp only [asked, List.length_cons]; omega

def hit (st : Party → S) (pt : C → P) (p : Y) (G : P → Y) : Adv Party S P Y C → Prop
  | out c => G (pt c) = p
  | rd i k => hit st pt p G (k (st i))
  | call v k => G v = p ∨ hit st pt p G (k (G v))

theorem hit_of_run (st : Party → S) (pt : C → P) (p : Y) (G : P → Y) : ∀ T : Adv Party S P Y C,
    G (pt (run st G T)) = p → hit st pt p G T := by
  intro T
  induction T with
  | out c => exact id
  | rd i k ih => exact ih _
  | call v k ih => intro h; exact Or.inr (ih _ h)

end Adv

def ext {P Y : Type} (D : Finset P) (φ : P → Y) (F : P → Y) : Prop := ∀ v ∈ D, F v = φ v

theorem fiber_ext {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P] (D : Finset P) (φ : P → Y) {v : P} (hv : v ∉ D)
    (y0 : Y) : ((univ.filter fun F : P → Y => ext D φ F ∧ F v = y0).card : ℝ) * Fintype.card Y =
      (univ.filter fun F : P → Y => ext D φ F).card := by
  have heq : ∀ y1 : Y, (univ.filter fun F : P → Y => ext D φ F ∧ F v = y1).card =
      (univ.filter fun F : P → Y => ext D φ F ∧ F v = y0).card := by
    intro y1
    let σ := Equiv.swap y0 y1
    let e : (P → Y) ≃ (P → Y) :=
      { toFun := fun F => Function.update F v (σ (F v))
        invFun := fun F => Function.update F v (σ (F v))
        left_inv := fun F => by
          funext z; by_cases hz : z = v
          · subst hz; simp [σ]
          · simp [hz]
        right_inv := fun F => by
          funext z; by_cases hz : z = v
          · subst hz; simp [σ]
          · simp [hz] }
    apply card_equiv e
    intro F
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    change (ext D φ F ∧ F v = y1) ↔
      (ext D φ (Function.update F v (σ (F v))) ∧ Function.update F v (σ (F v)) v = y0)
    rw [Function.update_self]
    simp only [ext, σ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => ?_, by rw [h2, Equiv.swap_apply_right]⟩
      rw [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))]; exact h1 u hu
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => ?_, ?_⟩
      · have := h1 u hu; rwa [Function.update_of_ne (fun h : u = v => hv (h ▸ hu))] at this
      · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h2; exact h2
  have htot : ∑ y1 : Y, (univ.filter fun F : P → Y => ext D φ F ∧ F v = y1).card =
      (univ.filter fun F : P → Y => ext D φ F).card := by
    rw [card_eq_sum_card_fiberwise (f := fun F : P → Y => F v) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl; intro y _; congr 1; ext F; simp
  rw [← htot]; simp only [heq, sum_const, card_univ, smul_eq_mul]; push_cast; ring

end
end LowerBounds.Votes.Cert
