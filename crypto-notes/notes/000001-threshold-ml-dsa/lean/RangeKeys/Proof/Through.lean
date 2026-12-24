import RangeKeys.Proof.Agree
import Common.Tools.Ring
/-! # Interpolation through a value at 0 and the points of `f` parties -/
noncomputable section
namespace RangeKeys
open Common ShortLived Classical Finset Function Polynomial
variable {G : Setting} (E : Fin G.f ↪ Party G) {M M' : Type} [AddCommGroup M] [Module Fq M] [AddCommGroup M'] [Module Fq M']

/-- The point of a party. -/
def pointOf (l : Party G) : Fq := ((l.val + 1 : ℕ) : Fq)
/-- The weight of a node at the point of party `l`. -/
def weightAt (o : Option (Fin G.f)) (l : Party G) : Fq :=
  ∏ o' ∈ univ.erase o, (pointOf l - node E o') / (node E o - node E o')
theorem through_eq (v : M) (u : Fin G.f → M) (l : Party G) : through E v u l = ∑ o, weightAt E o l • o.elim v u := rfl
/-- Interpolation commutes with linear maps. -/
theorem through_map (φ : M →ₗ[Fq] M') (v : M) (u : Fin G.f → M) (l : Party G) :
    φ (through E v u l) = through E (φ v) (fun n => φ (u n)) l := by
  simp only [through_eq, map_sum, map_smul]
  exact sum_congr rfl fun o _ => by cases o <;> rfl
theorem through_add (v v' : M) (u u' : Fin G.f → M) (l : Party G) :
    through E (v + v') (fun n => u n + u' n) l = through E v u l + through E v' u' l := by
  simp only [through_eq, ← sum_add_distrib, ← smul_add]
  exact sum_congr rfl fun o _ => by cases o <;> rfl
theorem through_smul (c : Fq) (v : M) (u : Fin G.f → M) (l : Party G) :
    through E (c • v) (fun n => c • u n) l = c • through E v u l :=
  (through_map E (LinearMap.lsmul Fq M c) v u l).symm
theorem through_zero (l : Party G) : through E (0 : M) (fun _ => 0) l = 0 := by
  rw [through_eq]; exact sum_eq_zero fun o _ => by cases o <;> exact smul_zero _
theorem through_sum {ι : Type} (s : Finset ι) (v : ι → M) (u : ι → Fin G.f → M) (l : Party G) :
    through E (∑ i ∈ s, v i) (fun n => ∑ i ∈ s, u i n) l = ∑ i ∈ s, through E (v i) (u i) l := by
  induction s using Finset.induction_on with
  | empty => simpa using through_zero E l
  | insert i s hi ih => simp only [sum_insert hi, ← ih, through_add]
theorem through_fst (v : M × M') (u : Fin G.f → M × M') (l : Party G) :
    (through E v u l).1 = through E v.1 (fun n => (u n).1) l := through_map E (LinearMap.fst Fq M M') v u l
theorem through_snd (v : M × M') (u : Fin G.f → M × M') (l : Party G) :
    (through E v u l).2 = through E v.2 (fun n => (u n).2) l := through_map E (LinearMap.snd Fq M M') v u l
theorem through_pair (v : M) (v' : M') (u : Fin G.f → M × M') (l : Party G) :
    through E (v, v') u l = (through E v (fun n => (u n).1) l, through E v' (fun n => (u n).2) l) :=
  Prod.ext (through_fst E _ u l) (through_snd E _ u l)
/-- The product with a challenge, as a linear map. -/
def scaleLin (n : ℕ) (c : Fin 256 → ℤ) : Vec n Fq →ₗ[Fq] Vec n Fq where
  toFun := scale c
  map_add' := scale_add c
  map_smul' k v := scale_smul c k v
theorem through_scale {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n Fq) (u : Fin G.f → Vec n Fq) (l : Party G) :
    through E (scale c v) (fun k => scale c (u k)) l = scale c (through E v u l) := (through_map E (scaleLin n c) v u l).symm
/-- The share of a response: the nonce's share plus the challenge times the key's share. -/
theorem through_response {n : ℕ} (c : Fin 256 → ℤ) (y s : Vec n Fq) (u u' : Fin G.f → Vec n Fq) (l : Party G) :
    through E (y + scale c s) (fun k => u k + scale c (u' k)) l = through E y u l + scale c (through E s u' l) := by
  rw [through_add, through_scale]

variable {E} {w : ℕ}
theorem pointOf_inj (hN : G.N ≤ 128) : Injective (pointOf (G := G)) := fun l l' e => by
  have h1 := l.isLt; have h2 := l'.isLt
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rw [Nat.mod_eq_of_lt (by unfold q; omega), Nat.mod_eq_of_lt (by unfold q; omega)] at this
  exact Fin.ext (by omega)
theorem pointOf_ne_zero (hN : G.N ≤ 128) (l : Party G) : pointOf l ≠ 0 := fun e => by
  have h1 := l.isLt
  have := (ZMod.natCast_eq_zero_iff _ _).1 e
  have := Nat.le_of_dvd (Nat.succ_pos _) this
  unfold q at this; omega
theorem node_inj (hN : G.N ≤ 128) : Injective (node E) := by
  rintro (_ | k) (_ | k') e
  · rfl
  · exact absurd e.symm (pointOf_ne_zero hN (E k'))
  · exact absurd e (pointOf_ne_zero hN (E k))
  · exact congrArg some (E.injective (pointOf_inj hN e))
theorem weightAt_eval (o : Option (Fin G.f)) (l : Party G) :
    weightAt E o l = (Lagrange.basis univ (node E) o).eval (pointOf l) := by
  simp only [weightAt, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  exact prod_congr rfl fun o' _ => by rw [div_eq_inv_mul]
theorem basis_at_node (hN : G.N ≤ 128) (o o' : Option (Fin G.f)) :
    (Lagrange.basis univ (node E) o).eval (node E o') = if o = o' then 1 else 0 := by
  split
  · rename_i e; subst e; exact Lagrange.eval_basis_self (node_inj hN).injOn (mem_univ _)
  · rename_i e; exact Lagrange.eval_basis_of_ne e (mem_univ _)
/-- At a party of `E` the value is that party's point, whatever the value at 0. -/
theorem through_at (hN : G.N ≤ 128) (v : M) (u : Fin G.f → M) (k : Fin G.f) : through E v u (E k) = u k := by
  rw [through_eq, sum_eq_single (some k)]
  · rw [weightAt_eval, show pointOf (E k) = node E (some k) from rfl, basis_at_node hN, if_pos rfl, one_smul]; rfl
  · intro o _ ho
    rw [weightAt_eval, show pointOf (E k) = node E (some k) from rfl, basis_at_node hN, if_neg ho, zero_smul]
  · exact fun h => absurd (mem_univ _) h
theorem Setting.Fit.through_corrupt (hG : G.Fit E w) (v v' : M) (u : Fin G.f → M) {j : Party G} (hj : j ∈ G.C) :
    through E v u j = through E v' u j := by
  obtain ⟨k, rfl⟩ := hG.corrupt j hj
  rw [through_at hG.size.2, through_at hG.size.2]
variable (E) in
/-- The coefficients of degree 1 to `f` of the polynomial through `v` and `u`. -/
def coefOf (v : M) (u : Fin G.f → M) : Fin G.f → M :=
  fun k => ∑ o, (Lagrange.basis univ (node E) o).coeff (k.val + 1) • o.elim v u
theorem through_coef (hN : G.N ≤ 128) (v : M) (u : Fin G.f → M) (l : Party G) :
    v + ∑ k, pointOf l ^ (k.val + 1) • coefOf E v u k = through E v u l := by
  have deg (o : Option (Fin G.f)) : (Lagrange.basis univ (node E) o).natDegree < G.f + 1 := by
    rw [Lagrange.natDegree_basis (node_inj hN).injOn (mem_univ _)]; simp
  have zero : ∑ o, (Lagrange.basis univ (node E) o).coeff 0 • o.elim v u = v := by
    rw [sum_eq_single none]
    · rw [coeff_zero_eq_eval_zero, show (0 : Fq) = node E none from rfl, basis_at_node hN, if_pos rfl, one_smul]; rfl
    · intro o _ ho
      rw [coeff_zero_eq_eval_zero, show (0 : Fq) = node E none from rfl, basis_at_node hN, if_neg ho]
      exact zero_smul _ _
    · exact fun h => absurd (mem_univ _) h
  simp only [through_eq, weightAt_eval, eval_eq_sum_range' (deg _), sum_range_succ', pow_zero, mul_one, add_smul,
    sum_add_distrib, zero, sum_smul, coefOf, smul_sum, smul_smul]
  rw [add_comm, sum_comm]
  congr 1
  refine sum_congr rfl fun o _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k => ((Lagrange.basis univ (node E) o).coeff (k + 1) * pointOf l ^ (k + 1)) • o.elim v u)]
  exact sum_congr rfl fun k _ => by rw [mul_comm]
theorem coefOf_inj (hN : G.N ≤ 128) (v : M) : Injective (coefOf E v) := fun u u' e => funext fun k => by
  rw [← through_at (E := E) hN v u k, ← through_at (E := E) hN v u' k, ← through_coef hN, ← through_coef hN, e]
/-- Points at `E` and coefficients are in bijection, for each value at 0. -/
theorem coefOf_bijective [Finite M] (hN : G.N ≤ 128) (v : M) : Bijective (coefOf E v) :=
  Finite.injective_iff_bijective.1 (coefOf_inj hN v)
/-- The shares of the coins with these coefficients are the interpolated values. -/
theorem share_coefOf (hN : G.N ≤ 128) (x : Pair) (op : Op) (u : Fin G.f → Dealt) (l : Party G) :
    Coins.share ⟨x, op, coefOf E (op, modq x.1) u⟩ l = through E (op, modq x.1) u l := through_coef hN _ u l
/-- Real shares are interpolated from the value at 0 and the shares at `E`. -/
theorem through_share (hN : G.N ≤ 128) (c : Coins G) (l : Party G) :
    through E (c.op, modq c.x.1) (fun k => c.share (E k)) l = c.share l := by
  obtain ⟨x, op, coef⟩ := c
  obtain ⟨u, rfl⟩ := (coefOf_bijective (E := E) hN (op, modq x.1)).2 coef
  simp only [share_coefOf hN, through_at hN]
end RangeKeys
