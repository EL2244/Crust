import Common.Smoothing.Proof.Negacyclic
/-! # Slots of a ring that splits, over any field

The values at 256 distinct roots `ψ i` of `X^256 + 1` fix a ring element, and products act on each value apart. -/
noncomputable section
namespace Glaze.Anchor.Split
open Common Classical Finset Function
open Negacyclic (divNat_pair modNat_pair pair_div_mod shift_pow)
variable {F : Type} [Field F] {n m k : ℕ}

/-- The value at `x` of the polynomial with coefficients `a`. -/
def ev (x : F) (a : Fin 256 → F) : F := ∑ e, a e * x ^ (e : ℕ)
/-- Element `j` of a vector of ring elements. -/
def elt {S : Type} (v : Vec n S) (j : Fin n) : Fin 256 → S := fun e => v (finProdFinEquiv (j, e))
/-- The product of a matrix with a vector. -/
def act {S : Type} [CommRing S] (A : Fin m → Fin k → Fin 256 → S) (ξ : Vec k S) : Vec m S :=
  fun c => ∑ j, ringMul (A c.divNat j) ξ j c.modNat

theorem act_add {S : Type} [CommRing S] (A B : Fin m → Fin k → Fin 256 → S) (v : Vec k S) :
    act (A + B) v = act A v + act B v := by
  funext c
  simp only [act, ringMul, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem act_sub {S : Type} [CommRing S] (A : Fin m → Fin k → Fin 256 → S) (v w : Vec k S) :
    act A (v - w) = act A v - act A w := by
  funext c
  simp only [act, ringMul, Pi.sub_apply, ← sum_sub_distrib, mul_sub]

theorem act_zero {S : Type} [CommRing S] (v : Vec k S) : act (0 : Fin m → Fin k → Fin 256 → S) v = 0 := by
  funext c
  simp [act, ringMul]

theorem ev_ringMul {x : F} (hx : x ^ 256 = -1) (a : Fin 256 → F) (v : Vec n F) (j : Fin n) :
    ev x (fun e => ringMul a v j e) = ev x a * ev x (elt v j) := by
  simp only [ev, ringMul, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin 256 => a m * x ^ (m : ℕ) * (elt v j e * x ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, elt]
  rw [mul_right_comm, shift_pow hx]
  ring

theorem ev_elt_act {x : F} (hx : x ^ 256 = -1) (A : Fin m → Fin k → Fin 256 → F) (v : Vec k F) (r : Fin m) :
    ev x (elt (act A v) r) = ∑ j, ev x (A r j) * ev x (elt v j) := by
  have : elt (act A v) r = fun e => ∑ j, ringMul (A r j) v j e := by
    funext e; simp only [elt, act, divNat_pair, modNat_pair]
  rw [this, ← sum_congr rfl fun j _ => ev_ringMul hx (A r j) v j]
  simp only [ev, sum_mul]
  exact sum_comm

theorem ev_sub (x : F) (a b : Fin 256 → F) : ev x (a - b) = ev x a - ev x b := by
  simp only [ev, Pi.sub_apply, sub_mul, sum_sub_distrib]

variable {ψ : Fin 256 → F}

theorem ev_injective (hψ : Injective ψ) : Injective fun (a : Fin 256 → F) (i : Fin 256) => ev (ψ i) a := by
  intro a b h
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hψ fun i => ?_
  have hi : ev (ψ i) a = ev (ψ i) b := congrFun h i
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.2 hi

theorem ext_ev (hψ : Injective ψ) {v w : Vec n F} (h : ∀ j i, ev (ψ i) (elt v j) = ev (ψ i) (elt w j)) : v = w := by
  funext c
  have := congrFun (ev_injective hψ (funext (h c.divNat))) c.modNat
  simpa only [elt, pair_div_mod] using this

/-- Any coefficients from place `|J|` on extend to a polynomial that vanishes at the roots in `J`. -/
theorem extend_roots (hψ : Injective ψ) (J : Finset (Fin 256)) (x : Fin 256 → F) :
    ∃ f : Fin 256 → F, (∀ i ∈ J, ev (ψ i) f = 0) ∧ ∀ e : Fin 256, #J ≤ e.val → f e = x e := by
  set p := Lagrange.interpolate J ψ fun i => ev (ψ i) x with hp
  have hd : p.degree < #J := Lagrange.degree_interpolate_lt _ hψ.injOn
  have hJ : #J ≤ 256 := by simpa using card_le_univ J
  refine ⟨x - fun e : Fin 256 => p.coeff e, fun i hi => ?_, fun e he => ?_⟩
  · have h1 : p.eval (ψ i) = ev (ψ i) x := Lagrange.eval_interpolate_at_node _ hψ.injOn hi
    have h2 : p.natDegree < 256 := by
      by_cases hz : p = 0
      · simp [hz]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hz).2 (hd.trans_le (by exact_mod_cast hJ))
    rw [ev_sub, ← h1, Polynomial.eval_eq_sum_range' h2, sum_range, sub_eq_zero]
    rfl
  · have : p.coeff e = 0 := Polynomial.coeff_eq_zero_of_degree_lt (hd.trans_le (by exact_mod_cast he))
    simp [this]

/-- The roots at which all elements of `v` vanish. -/
def zeros (ψ : Fin 256 → F) (v : Vec k F) : Finset (Fin 256) := {i | ∀ j, ev (ψ i) (elt v j) = 0}

theorem zeros_ne_univ (hψ : Injective ψ) {v : Vec k F} (hv : v ≠ 0) : zeros ψ v ≠ univ := fun h =>
  hv (ext_ev hψ fun j i => by
    rw [(mem_filter.1 (h ▸ mem_univ i : i ∈ zeros ψ v)).2 j]
    simp [ev, elt])

/-- The image vanishes where the vector does. -/
theorem act_vanishes (hr : ∀ i, ψ i ^ 256 = -1) (A : Fin m → Fin k → Fin 256 → F) (v : Vec k F) (r : Fin m) :
    ∀ i ∈ zeros ψ v, ev (ψ i) (elt (act A v) r) = 0 := fun i hi => by
  simp only [ev_elt_act (hr i), (mem_filter.1 hi).2, mul_zero, sum_const_zero]

/-- Some matrix sends `v` to a vector with any given coefficients from place `|zeros v|` on, in each element. -/
theorem reach [Finite F] (hψ : Injective ψ) (hr : ∀ i, ψ i ^ 256 = -1) (v : Vec k F) (x : Fin m → Fin 256 → F) :
    ∃ B : Fin m → Fin k → Fin 256 → F, ∀ r (e : Fin 256), #(zeros ψ v) ≤ e.val → elt (act B v) r e = x r e := by
  choose f hf hx using fun r => extend_roots hψ (zeros ψ v) (x r)
  choose g hg using (Finite.injective_iff_surjective.1 (ev_injective hψ))
  have hj : ∀ i, i ∉ zeros ψ v → ∃ j, ev (ψ i) (elt v j) ≠ 0 := fun i h => by
    simpa only [zeros, mem_filter, mem_univ, true_and, not_forall] using h
  choose J hJ using hj
  let B : Fin m → Fin k → Fin 256 → F := fun r j => g fun i =>
    if h : i ∉ zeros ψ v then (if j = J i h then ev (ψ i) (f r) / ev (ψ i) (elt v j) else 0) else 0
  refine ⟨B, fun r e he => ?_⟩
  rw [← hx r e he]
  refine congrFun (ev_injective hψ (funext fun i => ?_)) e
  show ev (ψ i) (elt (act B v) r) = ev (ψ i) (f r)
  by_cases h : i ∈ zeros ψ v
  · rw [act_vanishes hr B v r i h, hf r i h]
  · have e : ∀ j, ev (ψ i) (B r j) = if j = J i h then ev (ψ i) (f r) / ev (ψ i) (elt v j) else 0 := fun j =>
      (congrFun (hg _) i).trans (dif_pos h)
    simp only [ev_elt_act (hr i), e, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    exact div_mul_cancel₀ _ (hJ i h)

/-- At most `|F|^(k (256 - |J|))` vectors vanish at the roots in `J`. -/
theorem card_vanishing [Fintype F] (hψ : Injective ψ) (J : Finset (Fin 256)) :
    #{v : Vec k F | zeros ψ v = J} ≤ Fintype.card F ^ (k * (256 - #J)) := by
  have h := card_le_card_of_injOn (s := {v : Vec k F | zeros ψ v = J}) (t := (univ : Finset (Fin k → ↥Jᶜ → F)))
    (fun v j i => ev (ψ i) (elt v j)) (fun _ _ => mem_coe.2 (mem_univ _)) fun v hv w hw e => ext_ev hψ fun j i => by
      by_cases hi : i ∈ J
      · rw [(mem_filter.1 ((mem_filter.1 (mem_coe.1 hv)).2 ▸ hi : i ∈ zeros ψ v)).2 j,
          (mem_filter.1 ((mem_filter.1 (mem_coe.1 hw)).2 ▸ hi : i ∈ zeros ψ w)).2 j]
      · exact congrFun (congrFun e j) ⟨i, mem_compl.2 hi⟩
  rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, mul_comm _ k] at h
  exact h

/-- A nonzero integer polynomial that vanishes modulo `p` at the roots in `J` has a length of at least `p^(|J|/256)`. -/
theorem least_length {p : ℕ} [Fact p.Prime] {ψ : Fin 256 → ZMod p} (hψ : Injective ψ) (hr : ∀ i, ψ i ^ 256 = -1)
    (J : Finset (Fin 256)) (x : Fin 256 → ℤ) (hx : x ≠ 0) (hJ : ∀ i ∈ J, ev (ψ i) (fun e => (x e : ZMod p)) = 0) :
    (p : ℤ) ^ (2 * #J) ≤ (∑ e, x e ^ 2) ^ 256 := by
  have hle : #J ≤ 256 := by simpa using card_le_univ J
  let e := J.equivFin.symm
  have h1 := Smoothing.slots_add_rank_le (j := #J) hle (fun i => (x i : ZMod p)) (fun i => ψ (e i))
    (hψ.comp (Subtype.val_injective.comp e.injective)) (fun i => hr _) fun i => hJ _ (e i).2
  have h2 := Smoothing.pow_corank_le_det p (Smoothing.nega x) (Smoothing.det_nega_ne_zero x hx)
  rw [Smoothing.nega_map, Fintype.card_fin] at h2
  simp only [eq_intCast] at h2
  have h3 : p ^ #J ≤ (Smoothing.nega x).det.natAbs :=
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)).trans h2
  refine le_trans ?_ (Smoothing.det_nega_sq_le x)
  rw [mul_comm, pow_mul, ← sq_abs (Smoothing.nega x).det]
  refine pow_le_pow_left₀ (pow_nonneg (Int.natCast_nonneg p) _) ?_ 2
  rw [Int.abs_eq_natAbs, ← Nat.cast_pow]
  exact Int.ofNat_le.2 h3

end Glaze.Anchor.Split
