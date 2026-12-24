import MoulinUnaided.Proof.Box.Base
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {A B J α β γ : Type} {G : Setup}

theorem mean_join {iA : Fintype A} {nA : Nonempty A} {iB : Fintype B} {nB : Nonempty B} (g : A → B → ℝ≥0∞) :
    avg (@unif A iA nA) (fun a => avg (@unif B iB nB) fun b => g a b) =
      avg (@unif (A × B) (instFintypeProd A B) inferInstance) fun p => g p.1 p.2 :=
  (mean_unif_prod fun p : A × B => g p.1 p.2).symm
theorem mean_via {iA : Fintype A} {nA : Nonempty A} {iB : Fintype B} {nB : Nonempty B} [Fintype J] [Nonempty J]
    (e : A ≃ B × J) {g : A → ℝ≥0∞} {g' : B → ℝ≥0∞} (h : ∀ a, g' (e a).1 = g a) :
    avg (@unif B iB nB) g' = avg (@unif A iA nA) g := by
  rw [← funext h, mean_unif_equiv e fun p => g' p.1, mean_unif_prod]
  simp only [mean_const]
theorem mean_swap {iA : Fintype A} {nA : Nonempty A} [Fintype B] [Nonempty B] (f : A × B → A × B) (hf : Involutive f)
    (g : A → ℝ≥0∞) : avg (@unif A iA nA) g = avg (@unif A iA nA) fun a => avg (unif B) fun b => g (f (a, b)).1 := by
  rw [mean_join, mean_via hf.toPerm fun _ => rfl]
  rfl
theorem pull3 (p : PMF α) (p' : PMF β) (p'' : PMF γ) (g : α → β → γ → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => avg p'' fun c => g a b c) = avg p'' fun c => avg p fun a => avg p' fun b => g a b c :=
  (congrArg (avg p) (funext fun a => mean_comm p' p'' (g a))).trans (mean_comm _ _ _)
theorem mean_zero {p : PMF α} {g : α → ℝ≥0∞} (h : avg p g = 0) : ∀ a ∈ p.support, g a = 0 := fun a ha =>
  (mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h a)).resolve_left ha
theorem each_redraw : ∀ (n : ℕ) (μ : Fin n → PMF α) (h : Fin n) (g : (Fin n → α) → ℝ≥0∞),
    avg (each n μ) g = avg (each n μ) fun v => avg (μ h) fun a => g (update v h a)
  | n + 1, μ, h, g => by
    simp only [each, mean_bind', mean_pure']
    cases h using Fin.cases with
    | zero => simp only [Fin.update_cons_zero, mean_comm (each n _), mean_const]
    | succ i =>
      refine congrArg _ (funext fun a => ?_)
      rw [each_redraw n _ i]
      simp only [Fin.cons_update]

abbrev Rest := (Fin 127 → Auth Fp) × (Fin 127 → Vec 5 Fq) × (Ln → Moulin.F) × (Fin 982 → Moulin.F) × Moulin.F × (Tn → Keys × Moulin.F)
instance : Fintype Rest := inferInstance
def setTk (n : Noises G) (of : ℕ) (tk : Fin 3 → Fp) : Noises G := fun i => (if i.val = of then tk else (n i).1, (n i).2)
def setRest (n : Noises G) (r : ℕ) (y : Rest) : Noises G := fun i => ((n i).1, if i.val = r then y else (n i).2)
section
variable (n : Noises G) {r i : ℕ}
theorem setTk_tk (h : r < G.runs) (tk : Fin 3 → Fp) : (nth (setTk n r tk) r).1 = tk := by simp [nth, setTk, h]
theorem setTk_ne (h : i ≠ r) (tk : Fin 3 → Fp) : (nth (setTk n r tk) i).1 = (nth n i).1 := by
  unfold nth; split_ifs <;> simp [setTk, h]
theorem setTk_rest (tk : Fin 3 → Fp) : (nth (setTk n r tk) i).2 = (nth n i).2 := by unfold nth; split_ifs <;> rfl
theorem setRest_rest (h : r < G.runs) (y : Rest) : (nth (setRest n r y) r).2 = y := by simp [nth, setRest, h]
theorem setRest_ne (h : i ≠ r) (y : Rest) : (nth (setRest n r y) i).2 = (nth n i).2 := by
  unfold nth; split_ifs <;> simp [setRest, h]
theorem setRest_tk (y : Rest) : (nth (setRest n r y) i).1 = (nth n i).1 := by unfold nth; split_ifs <;> rfl
end
theorem redraw_tk {r : ℕ} (h : r < G.runs) {i : Fintype (Noises G)} {i' : Nonempty (Noises G)} (g : Noises G → ℝ≥0∞) :
    avg (@unif _ i i') g = avg (@unif _ i i') fun n => avg (unif (Fin 3 → Fp)) fun tk => g (setTk n r tk) :=
  mean_swap (fun x : Noises G × (Fin 3 → Fp) => (setTk x.1 r x.2, (nth x.1 r).1)) (fun x => Prod.ext
    (funext fun i => Prod.ext (by
      by_cases e : i.val = r
      · subst e; simp [setTk, nth]
      · simp [setTk, e]) rfl) (setTk_tk _ h _)) g
theorem redraw_rest {r : ℕ} (h : r < G.runs) {i : Fintype (Noises G)} {i' : Nonempty (Noises G)} (g : Noises G → ℝ≥0∞) :
    avg (@unif _ i i') g = avg (@unif _ i i') fun n => avg (unif Rest) fun y => g (setRest n r y) :=
  mean_swap (fun x : Noises G × Rest => (setRest x.1 r x.2, (nth x.1 r).2)) (fun x => Prod.ext
    (funext fun i => Prod.ext rfl (by
      by_cases e : i.val = r
      · subst e; simp [setRest, nth]
      · simp [setRest, e])) (setRest_rest _ h _)) g

section
variable {V : Type} [AddCommGroup V]
theorem pad_add (π π' : Streams G V) (P : Finset (Party G)) (j : Party G) : pad (π + π') P j = pad π P j + pad π' P j := by
  rw [pad, pad, pad, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [Pi.add_apply, neg_add, add_zero]
def fan (h : Party G) (c : Party G → V) : Streams G V := fun i j => if i = h then c j else 0
theorem pad_fan {P : Finset (Party G)} {h : Party G} (e : lead P = some h) {c : Party G → V} {k : V}
    (hc : ∑ j ∈ P \ G.C, c j = k) {j : Party G} (hj : j ∈ P \ G.C) :
    c j + pad (fan h c) P j = if j = h then k else 0 := by
  unfold pad fan
  split_ifs with hh
  · subst hh
    rw [← hc, ← add_sum_erase _ _ hj, ← add_sum_erase _ c hj, if_neg (lt_irrefl _), if_neg (lt_irrefl _), zero_add]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [if_pos (lt_of_le_of_ne (lead_le e i (mem_of_mem_erase hi)) (ne_of_mem_erase hi).symm)]
  · have hl := lt_of_le_of_ne (lead_le e j hj) (Ne.symm hh)
    rw [sum_eq_single h, if_neg hl.not_gt, if_pos hl, if_pos rfl, add_neg_cancel]
    · intro i _ hi
      simp only [if_neg hi, neg_zero, ite_self]
    · exact fun hn => absurd (lead_mem e) hn
end

section
variable {F V W : Type} [CommRing F] [Inv F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
theorem curve_plus (ρ : ℕ) (k k' : V) (ψ ψ' : Fin 127 → V) (j : Party G) :
    curve F ρ k ψ j + curve F ρ k' ψ' j = curve F ρ (k + k') (ψ + ψ') j := by
  simp only [curve, Pi.add_apply, smul_add, sum_add_distrib]
  abel
theorem map_curve (f : V →ₗ[F] W) (ρ : ℕ) (k : V) (ψ : Fin 127 → V) (j : Party G) :
    f (curve F ρ k ψ j) = curve F ρ (f k) (fun e => f (ψ e)) j := by
  simp only [curve, map_smul, map_add, map_sum]
end
def weighing (F : Type) [CommRing F] (g : Weights) : Vec 5 F →ₗ[F] Fin 21 → F where
  toFun := weighed g
  map_add' x y := funext fun l => by simp only [weighed, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c x := funext fun l => by
    simp only [weighed, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]
theorem weighed_cast (F : Type) [CommRing F] (g : Weights) (s : Vec 5 ℤ) (l : Fin 21) :
    weighed g (fun i => (s i : F)) l = (weigh g s l : F) := by
  simp only [weighed, weigh, Int.cast_sum, Int.cast_mul]
end MoulinUnaided.Box.Gate
