import Pins.LatticeRing
/-! The laws of the matrix, of t and of the key, by their point masses. -/
namespace MlDsa.Pins
open Lean.Grind Sig.Polys Problems Lattice Params Skel Skel.Dist Classical
open Sig hiding q
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] List.range

theorem prod_point {J α : Type} [DecidableEq J] (d : J → Dist α) (e₀ : J → α) (p : J → α → Prop) (c : Rat) {u : List J} (hu : u.Nodup)
    (h : ∀ j ∈ u, (d j).Pr (fun x => p j x) = c) : (prodF d e₀ u).Pr (fun e => ∀ j ∈ u, p j (e j)) = c ^ u.length := by
  induction u with
  | nil => simp [prodF, Pr]
  | cons j u ih =>
    have n := List.nodup_cons.1 hu
    have ih := ih n.2 fun i hi => h i (List.mem_cons_of_mem _ hi)
    unfold Pr at *
    simp only [prodF, E_bind, E_map]
    rw [List.length_cons, Rat.pow_succ, ← ih, ← h j List.mem_cons_self, ← E_mul_left]
    refine E_congr _ fun x => ?_
    rw [← E_mul_right]
    refine E_congr _ fun e => ?_
    have : (∀ i ∈ j :: u, p i (setAt e j x i)) ↔ (∀ i ∈ u, p i (e i)) ∧ p j x := by
      rw [List.forall_mem_cons, setAt_self, and_comm]
      exact and_congr_left fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [setAt_ne _ _ fun (z : i = j) => n.1 (z ▸ hi)]
    rw [(@decide_eq_decide _ _ _ inferInstance).2 this]
    by_cases a : ∀ i ∈ u, p i (e i) <;> by_cases b : p j x <;> simp [a, b]
theorem draws_point {α : Type} (d : Dist α) (a : α) (n : Nat) (p : Nat → α → Prop) (c : Rat) (h : ∀ j < n, d.Pr (fun x => p j x) = c)
    (r : (Nat → α) → Bool) (hr : ∀ e, (draws d a n).Supp e → (r e = true ↔ ∀ j < n, p j (e j))) : (draws d a n).Pr r = c ^ n := by
  have := prod_point (fun _ => d) (fun _ => a) p c (List.nodup_range (n := n)) fun j hj => h j (List.mem_range.1 hj)
  rw [List.length_range] at this
  rw [← this]
  refine E_congr_supp fun e he => congrArg ind (Bool.eq_iff_iff.2 ?_)
  rw [hr e he, decide_eq_true_iff]; simp only [List.mem_range]
theorem unif_point {α : Type} {u : List α} (hu : u.Nodup) {a : α} (ha : a ∈ u) (p : α → Prop) (hp : ∀ x ∈ u, p x ↔ x = a) :
    (unif u).Pr (fun x => p x) = 1 / (u.length : Rat) := by
  rw [Pr, E_unif, lsum_congr (g := fun x => if a = x then 1 else 0) fun x hx => ?_, lsum_ite_eq hu ha fun _ => 1, Rat.div_def, Rat.mul_one, Rat.one_mul]
  by_cases e : a = x
  · rw [if_pos e, decide_eq_true ((hp x hx).2 e.symm)]; rfl
  · rw [if_neg e, decide_eq_false fun z => e ((hp x hx).1 z).symm]; rfl
theorem nat_point {n a : Nat} (ha : a < n) (p : Nat → Prop) (hp : ∀ x < n, p x ↔ x = a) : (unifNat n).Pr (fun x => p x) = 1 / (n : Rat) := by
  have := unif_point (List.nodup_range (n := n)) (List.mem_range.2 ha) p fun x hx => hp x (List.mem_range.1 hx)
  rwa [List.length_range] at this
theorem inv_pow (a : Rat) (n : Nat) : (1 / a) ^ n = 1 / a ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero, Rat.div_def, inv_one']
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, ih]; simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]; grind
theorem Pr_map {α β : Type} (f : α → β) (d : Dist α) (p : β → Bool) : (d.map f).Pr p = d.Pr fun x => p (f x) := E_map ..

theorem mat_point (A₀ : Mat) : matLaw.Pr (fun A => ∀ i < k, ∀ m < l, A i m = A₀ i m) = 1 / (q : Rat) ^ (256 * (k * l)) := by
  rw [← inv_pow, matLaw, Pr_map, Nat.mul_comm 256]
  refine draws_point _ _ _ (fun n (x : Nat) => (x : Int) % 8380417 = coef (A₀ (n / 256 / l) (n / 256 % l)) (n % 256)) _ (fun n _ => ?_) _ fun e _ => ?_
  · have := coef_range (A₀ (n / 256 / l) (n / 256 % l)) (n % 256)
    exact nat_point (a := (coef (A₀ (n / 256 / l) (n / 256 % l)) (n % 256)).toNat) (by omega) _ fun x hx => by omega
  · rw [decide_eq_true_iff]
    simp only [k, l]
    refine ⟨fun h n hn => ?_, fun h i hi m hm => ?_⟩
    · rw [← h _ (by omega) _ (by omega), matOf, coef_ofInts _ (by omega)]
      congr 3; omega
    · rw [← ofInts_coef (A₀ i m)]
      refine ofInts_congr fun j hj => ?_
      have r := coef_range (A₀ i m) j
      rw [h _ (by omega), Int.emod_eq_of_lt r.1 r.2]
      congr 2 <;> omega
theorem flat_point (t₀ : List Modular.Fq) (h : t₀.length = 256 * k) : flatT.Pr (· = t₀) = 1 / (q : Rat) ^ (256 * k) := by
  rw [← inv_pow, flatT, Pr_map]
  refine draws_point _ _ _ (fun n x => x % 8380417 = (t₀.getD n 0).val) _ (fun n _ => ?_) _ fun e _ => ?_
  · have : (t₀.getD n 0).val < 8380417 := ZP.val_lt _
    exact nat_point this _ fun x hx => by omega
  · rw [decide_eq_true_iff]
    refine ⟨fun z n hn => ?_, fun z => List.ext_getElem (by rw [h, tab, List.length_map, List.length_range]; rfl) fun n a b => ?_⟩
    · rw [← z, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]; rfl
    · have := z n (by rwa [tab, List.length_map, List.length_range] at a)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b] at this
      simp only [tab, List.getElem_map, List.getElem_range]
      exact ZP.ext this
theorem key_point (s₀ : Nat → Int) (h : Small η (256 * (l + k)) s₀) :
    keyLaw.Pr (fun s => ∀ n < 256 * (l + k), s n = s₀ n) = 1 / (2 * η + 1 : Nat) ^ (256 * (l + k)) := by
  rw [← inv_pow, keyLaw]
  refine draws_point _ _ _ (fun n x => x = s₀ n) _ (fun n hn => ?_) _ fun e _ => decide_eq_true_iff
  have := h n hn
  rw [Pr_map]
  simp only [η] at this ⊢
  exact nat_point (a := (s₀ n + η).toNat) (by simp only [η]; omega) _ fun x hx => by simp only [η]; omega

theorem laws :
    (∀ A₀ : Mat, matLaw.Pr (fun A => ∀ i < k, ∀ m < l, A i m = A₀ i m) = 1 / (q : Rat) ^ (256 * (k * l))) ∧
    (∀ t₀ : List Modular.Fq, t₀.length = 256 * k → flatT.Pr (· = t₀) = 1 / (q : Rat) ^ (256 * k)) ∧
    (∀ s₀, Small η (256 * (l + k)) s₀ → keyLaw.Pr (fun s => ∀ n < 256 * (l + k), s n = s₀ n) = 1 / (2 * η + 1 : Nat) ^ (256 * (l + k))) ∧
    ∀ (α : Type) [FinSum.FinT α] (a : α), (unifT α).Pr (· = a) = 1 / (FinSum.card α : Rat) :=
  ⟨mat_point, flat_point, key_point, fun _ _ a => unif_point FinSum.nodup_univ (FinSum.mem_univ a) _ fun _ _ => Iff.rfl⟩
end MlDsa.Pins
