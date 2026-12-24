import Gyre.Party.Proof.SeedLazy
/-! # Lazily: the runs -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed)

theorem fresh_m (x : Move) (u : Lazy p) (w) : (freshStep κ g H E Ends wide ids links x u w).2.m = u.m + 1 := rfl
theorem fresh_dead (x : Move) (u : Lazy p) (w) : u.dead → (freshStep κ g H E Ends wide ids links x u w).2.dead := .inl
theorem hash_m (t : Pt → Seed32) (y) (u : Lazy p) : (hashAt g t y u).2.m = u.m := rfl
theorem hash_dead (t : Pt → Seed32) (y) (u : Lazy p) : (hashAt g t y u).2.dead = u.dead := rfl
/-- The outcomes of a move of `zero`. -/
theorem zero_support {x : Move} {u : Lazy p} {r} (hr : r ∈ (zero κ g H E Ends wide ids links x u).support) :
    (∃ y t, x = .hash y ∧ r.2.m = u.m ∧ r.2.dead = u.dead ∧ r.2 = (hashAt g t y u).2) ∨ (∀ y, x ≠ .hash y) ∧ ∃ w, r.2 = (freshStep κ g H E Ends wide ids links x u w).2 := by
  cases x with
  | hash y => obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl ⟨y, fill u.τ t, rfl, rfl, rfl, rfl⟩
  | _ => obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inr ⟨fun _ => by simp, w, rfl⟩
theorem left_support {a : ℕ} {k : Early p a} {x : Move} {u : Lazy p} {r} (hr : r ∈ (lazyLeft κ g H E Ends wide ids links k x u).support) :
    (∃ y, x = .hash y ∧ r.2.m = u.m) ∨ (∀ y, x ≠ .hash y) ∧ r.2.m = u.m + 1 := by
  cases x with
  | hash y => obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl ⟨y, rfl, rfl⟩
  | _ => obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inr ⟨fun _ => by simp, rfl⟩
theorem zero_dead (x : Move) (u : Lazy p) (h : u.dead) : ∀ r ∈ (zero κ g H E Ends wide ids links x u).support, r.2.dead := by
  intro r hr
  rcases zero_support κ g H E Ends wide ids links hr with ⟨y, t, -, -, e, -⟩ | ⟨-, w, e⟩
  · rw [e]; exact h
  · rw [e]; exact fresh_dead κ g H E Ends wide ids links x u w h
theorem mlazy_zero (x : Move) (u : Lazy p) (_ : ¬ u.dead) :
    Coupled (fun r r' => r = r' ∨ r'.2.dead) 1 0 (mlazy κ g H E Ends wide ids links x u) (zero κ g H E Ends wide ids links x u) := by
  cases x with
  | hash y => simp only [mlazy, zero, both]; exact (Coupled.refl _).mono (fun _ _ e => .inl e) le_rfl le_rfl
  | link i a => exact step_couple κ g H E Ends wide ids links (.link i a) u
  | record c => exact step_couple κ g H E Ends wide ids links (.record c) u
  | join i j => exact step_couple κ g H E Ends wide ids links (.join i j) u
  | deliver n b => exact step_couple κ g H E Ends wide ids links (.deliver n b) u
  | approve n c m => exact step_couple κ g H E Ends wide ids links (.approve n c m) u
  | endorse i n m => exact step_couple κ g H E Ends wide ids links (.endorse i n m) u
theorem mlazy_le {α} (𝒜 : Prog Move Move.Reply α) (u : Lazy p) (φ : α → Drawn.State p → Prop) :
    mean (lawWith (mlazy κ g H E Ends wide ids links) 𝒜 u) (fun r => ind (φ r.1 r.2.st ∨ r.2.dead)) ≤
      mean (lawWith (zero κ g H E Ends wide ids links) 𝒜 u) fun r => ind (φ r.1 r.2.st ∨ r.2.dead) := by
  by_cases d : u.dead
  · calc _ ≤ 1 := mean_le_one _ fun _ => ind_le_one _
      _ = _ := by
        refine ((mean_congr _ fun r hr => ind_pos (.inr (lawWith_inv (Inv := fun u : Lazy p => u.dead)
          (fun x t d r hr => zero_dead κ g H E Ends wide ids links x t d r hr) 𝒜 d r hr))).trans (by simp)).symm
  refine mean_le_of_coupled (runs_dead (Dead := fun u : Lazy p => u.dead) (fun x t d r hr => zero_dead κ g H E Ends wide ids links x t d r hr)
    (fun x s d => mlazy_zero κ g H E Ends wide ids links x s d) 𝒜 (.inl rfl)) (fun _ => ind_le_one _) fun a b h => ?_
  rcases h with rfl | h
  · exact le_rfl
  · exact (ind_le_one _).trans (ind_pos (.inr h)).symm.le
/-- The draws of early moves may be drawn at the start. -/
theorem zero_early {α} {a : ℕ} (𝒜 : Prog Move Move.Reply α) (u : Lazy p) (F : α × Lazy p → ℝ≥0∞) :
    mean (lawWith (zero κ g H E Ends wide ids links) 𝒜 u) F =
      mean (unif (Early p a)) fun k => mean (lawWith (lazyLeft κ g H E Ends wide ids links k) 𝒜 u) F := by
  have tid (k : Early p a) (m : ℕ) (h : ¬ m < a) : timed k m = id := funext fun w => dif_neg h
  have same (k : Early p a) (x : Move) (u : Lazy p) (h : ¬ u.m < a) : lazyLeft κ g H E Ends wide ids links k x u = zero κ g H E Ends wide ids links x u := by
    have e : (fun w => freshStep κ g H E Ends wide ids links x u (timed k u.m w)) = freshStep κ g H E Ends wide ids links x u := by rw [tid k u.m h]; rfl
    cases x with
    | hash y => simp only [lazyLeft, zero, both]
    | link i b => exact congrArg (PMF.map · _) e
    | record c => exact congrArg (PMF.map · _) e
    | join i j => exact congrArg (PMF.map · _) e
    | deliver n b => exact congrArg (PMF.map · _) e
    | approve n c m => exact congrArg (PMF.map · _) e
    | endorse i n m => exact congrArg (PMF.map · _) e
  have agree (k k' : Early p a) (x : Move) (u : Lazy p) (h : ∀ i : Fin a, u.m = i.val → k i = k' i) :
      lazyLeft κ g H E Ends wide ids links k x u = lazyLeft κ g H E Ends wide ids links k' x u := by
    by_cases hm : u.m < a
    · have e : timed k u.m = timed k' u.m := by funext w; simp only [timed, dif_pos hm, h ⟨u.m, hm⟩ rfl]
      have e' : (fun w => freshStep κ g H E Ends wide ids links x u (timed k u.m w)) = fun w => freshStep κ g H E Ends wide ids links x u (timed k' u.m w) := by rw [e]
      cases x with
      | hash y => simp only [lazyLeft, both]
      | link i b => exact congrArg (PMF.map · _) e'
      | record c => exact congrArg (PMF.map · _) e'
      | join i j => exact congrArg (PMF.map · _) e'
      | deliver n b => exact congrArg (PMF.map · _) e'
      | approve n c m => exact congrArg (PMF.map · _) e'
      | endorse i n m => exact congrArg (PMF.map · _) e'
    · rw [same k x u hm, same k' x u hm]
  refine Gyre.Links.drawn_late (fun k => lazyLeft κ g H E Ends wide ids links k) (fun u => {i : Fin a | i.val < u.m}) _ ?_ ?_ ?_ ?_ F 𝒜 u
  · intro k x s r hr i hi
    have : r.2.m = s.m ∨ r.2.m = s.m + 1 := (left_support κ g H E Ends wide ids links hr).imp (fun h => h.choose_spec.2) (·.2)
    simp only [Set.mem_ofPred_eq] at hi ⊢; omega
  · intro k k' x s e; exact agree k k' x s fun i hi => e i (by simp [hi])
  · intro k k' x s r e
    by_cases h : ∀ i : Fin a, s.m = i.val → k i = k' i
    · rw [agree k k' x s h]
    · push Not at h; obtain ⟨i, hi, ne⟩ := h
      by_cases hx : ∃ y, x = .hash y
      · obtain ⟨y, rfl⟩ := hx; simp only [lazyLeft, both]
      by_contra c
      have z (k : Early p a) (h0 : lazyLeft κ g H E Ends wide ids links k x s r ≠ 0) : r.2.m = s.m + 1 :=
        (left_support κ g H E Ends wide ids links ((PMF.mem_support_iff ..).2 h0)).elim (fun h => absurd ⟨_, h.choose_spec.1⟩ hx) (·.2)
      have : r.2.m = s.m + 1 := by
        by_cases h0 : lazyLeft κ g H E Ends wide ids links k x s r = 0
        · exact z k' fun h => c (h0.trans h.symm)
        · exact z k h0
      exact ne (e i (by simp [this, ← hi]))
  · intro x s
    have mix (x : Move) : (unif (Seed × Draw p)).map (freshStep κ g H E Ends wide ids links x s) =
        (unif (Early p a)).bind fun k => (unif (Seed × Draw p)).map fun w => freshStep κ g H E Ends wide ids links x s (timed k s.m w) := by
      by_cases hm : s.m < a
      · refine ext_mean fun φ => ?_
        simp only [mean_map, mean_bind]
        have tk (k : Early p a) : timed k s.m = fun _ => k ⟨s.m, hm⟩ := funext fun w => dif_pos hm
        simp only [tk, mean_const]
        exact (mean_unif_eval (P := Fin a) (V := Seed × Draw p) ⟨s.m, hm⟩ fun w => φ (freshStep κ g H E Ends wide ids links x s w)).symm
      · simp only [tid _ _ hm]; exact (PMF.bind_const _ _).symm
    cases x with
    | hash y => simp only [zero, lazyLeft, both]; exact (PMF.bind_const _ _).symm
    | link i b => simp only [zero, lazyLeft, both]; exact mix (.link i b)
    | record c => simp only [zero, lazyLeft, both]; exact mix (.record c)
    | join i j => simp only [zero, lazyLeft, both]; exact mix (.join i j)
    | deliver n b => simp only [zero, lazyLeft, both]; exact mix (.deliver n b)
    | approve n c m => simp only [zero, lazyLeft, both]; exact mix (.approve n c m)
    | endorse i n m => simp only [zero, lazyLeft, both]; exact mix (.endorse i n m)
end Gyre.Party.Seeds
