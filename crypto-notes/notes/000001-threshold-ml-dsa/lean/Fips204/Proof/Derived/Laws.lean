import Fips204.Proof.Derived.Values
import Fips204.Proof.Derived.Both
import Common.Tools.RoundingCount
import Common.Tools.GaussVec
import Fips204.Proof.SamplersPoly
/-! # The distributions of nonces and keys on independent uniform answers -/
noncomputable section
namespace Fips204.Derived
open Common Classical Finset
open scoped ENNReal
set_option maxRecDepth 10000
variable {β : Type} {n : ℕ}

theorem tsum_some (law : PMF (Option β)) (F : β → ℝ≥0∞) : mean law (fun r => r.elim 0 F) = ∑' v, law (some v) * F v := by
  rw [mean, ← (Option.some_injective β).tsum_eq (f := fun r => law r * r.elim 0 F)]
  · rfl
  · intro r hr; cases r with
    | none => simp at hr
    | some v => exact ⟨v, rfl⟩
/-- A sampler whose values have masses in proportion to those of p gives p, unless it fails. -/
theorem both_of_ratio {law : PMF (Option β)} {p : PMF β} {c : ℝ≥0∞} (h : ∀ v, law (some v) = c * p v) :
    Both (fun r v => r = some v) (law none) law p := by
  have one : c + law none = 1 := by
    have := mean_ind_add_not law (· ≠ none)
    rw [mean_congr law (g' := fun r => r.elim 0 fun _ => 1) fun r _ => by cases r <;> simp [ind], tsum_some] at this
    simp only [h, mul_one, ENNReal.tsum_mul_left, PMF.tsum_coe, not_not, mean_ind_eq] at this
    exact this
  have m (F : β → ℝ≥0∞) : mean law (fun r => r.elim 0 F) = c * mean p F := by
    rw [tsum_some, mean, ← ENNReal.tsum_mul_left]; simp only [h, mul_assoc]
  refine ⟨fun F F' h1 hF => ?_, fun F F' h1 hF => ?_⟩ <;> rw [one_mul]
  · refine (mean_le_add_bad law (g' := fun r => r.elim 0 F') (B := (· = none)) h1 fun r _ hr => ?_).trans ?_
    · cases r with
      | none => exact absurd rfl hr
      | some v => exact hF _ v rfl
    · rw [m, mean_ind_eq]; gcongr
      exact mul_le_of_le_one_left' (le_of_le_of_eq le_self_add one)
  · calc mean p F = c * mean p F + law none * mean p F := by rw [← add_mul, one, one_mul]
      _ ≤ mean law F' + law none := by
        gcongr
        · rw [← m]; exact mean_mono _ fun r _ => by cases r; exacts [zero_le, hF _ _ rfl]
        · exact mul_le_of_le_one_right' (mean_le_one p h1)

/-- The uniform distribution on polynomials with coefficients in [lo, lo + w]. -/
def flatMass (lo : ℤ) (w : ℕ) (x : Fin 256 → ℤ) : ℝ≥0∞ :=
  if ∀ j, lo ≤ x j ∧ x j ≤ lo + w then ((w + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ 256 else 0
theorem boxInt_prod (lo : ℤ) (w : ℕ) (v : Vec n ℤ) : boxInt n lo w v = ∏ i, flatMass lo w (Ntt.elt v i) := by
  rw [boxInt_apply]
  split_ifs with h
  · have (i : Fin n) : flatMass lo w (Ntt.elt v i) = ((w + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ 256 := if_pos fun j => h _
    rw [prod_congr rfl fun i _ => this i, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  · obtain ⟨x, hx⟩ := not_forall.1 h
    refine (prod_eq_zero (mem_univ x.divNat) (if_neg fun a => hx ?_)).symm
    have := a x.modNat
    rwa [Ntt.elt, show finProdFinEquiv (x.divNat, x.modNat) = x from finProdFinEquiv.apply_symm_apply x] at this
/-- A reader of one answer whose values are uniform on a cube, with total mass c. -/
def Reader (f : Long → Option R) (c : ℝ≥0∞) (lo : ℤ) (w : ℕ) : Prop :=
  ∀ x, mean (unif Long) (fun o => ind ((f o).map Vector.get = some x)) = c * flatMass lo w x
theorem ind_forall (P : Fin n → Prop) : ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_pos h, prod_congr rfl fun i _ => ind_pos (h i), prod_const_one]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ i) (ind_neg hi)]
theorem Reader.each {f c lo w} (h : Reader f c lo w) (x : Fin n → Fin 256 → ℤ) :
    mean (each n fun _ => unif Long) (fun os => ind (∀ i, (f (os i)).map Vector.get = some (x i))) =
      c ^ n * ∏ i, flatMass lo w (x i) := by
  simp only [ind_forall]
  rw [Gauss.mean_each_prod (fun _ => unif Long) fun i o => ind ((f o).map Vector.get = some (x i))]
  simp only [h _, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
theorem toVec_iff (u : Vector R n) (v : Vec n ℤ) : toVec u = v ↔ ∀ i : Fin n, u[i].get = Ntt.elt v i :=
  ⟨fun e i => by rw [← e]; exact (elt_flat u i).symm, fun e => funext fun x => (congrFun (e x.divNat) x.modNat).trans
    (congrArg v (finProdFinEquiv.apply_symm_apply x))⟩

/-! ## Nonces -/
def maskPoly (o : Long) : R := bitUnpack (first o 640) (ml65.gamma1 - 1) ml65.gamma1
def maskOf (os : Fin 5 → Long) : Vector R 5 := Vector.ofFn fun r => maskPoly (os r)
theorem mask_law (h : Reader (fun o => some (maskPoly o)) 1 (-524287) 1048575) :
    (each 5 fun _ => unif Long).map (fun os => toVec (maskOf os)) = boxInt 5 (-524287) 1048575 := by
  ext v
  rw [← mean_ind_eq, mean_map, boxInt_prod, ← one_mul (∏ _, _), ← one_pow 5, ← h.each]
  refine mean_congr _ fun os _ => ind_congr ?_
  simp only [toVec_iff, maskOf, Fin.getElem_fin, Vector.getElem_ofFn, Option.map_some, Option.some.injEq]

/-! ## Keys -/
variable (b : Bound)
def boundedPoly (o : Long) : Option R := rejBoundedPoly ml65 ⟨fun _ => stream o, fun _ _ => 0⟩ b []
/-- ExpandS on eleven answers. -/
def shortOf (os : Fin 11 → Long) : Option (Vector R 5 × Vector R 6) :=
  (every fun r : Fin 5 => boundedPoly b (os (Fin.castAdd 6 r))).bind fun s1 =>
    (every fun r : Fin 6 => boundedPoly b (os (Fin.natAdd 5 r))).bind fun s2 => some (s1, s2)
variable {b}
theorem expandS_read {X : Xof} {rho : Bytes} {os : Fin 11 → Long} (e : ∀ r : Fin 11, X.H (rho ++ integerToBytes r 2) = stream (os r)) :
    expandS ml65 X b rho = shortOf b os := by
  have one {y o} (e : X.H y = stream o) : rejBoundedPoly ml65 X b y = boundedPoly b o := by
    rw [boundedPoly, rejBoundedPoly, rejBoundedPoly, h_read e]; rfl
  have e1 : (fun r : Fin 5 => rejBoundedPoly ml65 X b (rho ++ integerToBytes r 2)) = fun r => boundedPoly b (os (Fin.castAdd 6 r)) :=
    funext fun r => one (e (Fin.castAdd 6 r))
  have e2 : (fun r : Fin 6 => rejBoundedPoly ml65 X b (rho ++ integerToBytes (r + 5) 2)) = fun r => boundedPoly b (os (Fin.natAdd 5 r)) :=
    funext fun r => one (by have := e (Fin.natAdd 5 r); rwa [Fin.val_natAdd, add_comm] at this)
  rw [shortOf, ← e1, ← e2]; rfl
theorem every_iff {f : Fin n → Option R} (v : Vec n ℤ) :
    (∃ u, every f = some u ∧ toVec u = v) ↔ ∀ i, (f i).map Vector.get = some (Ntt.elt v i) := by
  simp only [every_eq_some, toVec_iff]
  refine ⟨fun ⟨u, a, c⟩ i => by rw [a, Option.map_some, c], fun h => ?_⟩
  choose g hg using fun i => Option.map_eq_some_iff.1 (h i)
  exact ⟨Vector.ofFn g, fun i => by simp [(hg i).1], fun i => by simp [(hg i).2]⟩
theorem key_law {c : ℝ≥0∞} (h : Reader (boundedPoly b) c (-4) 8) (s : Common.Pair) :
    (each 11 fun _ => unif Long).map (fun os => (shortOf b os).map fun v => (toVec v.1, toVec v.2)) (some s) =
      c ^ 11 * Stock.key s := by
  have k : Stock.key s = boxInt 5 (-4) 8 s.1 * boxInt 6 (-4) 8 s.2 := by
    rw [← mean_ind_eq, Stock.key]
    simp only [mean_bind', mean_pure', Prod.ext_iff, ind_and, mean_mul, mean_mul_const, mean_ind_eq]
  have := h.each (n := 5 + 6) (Fin.append (Ntt.elt s.1) (Ntt.elt s.2))
  rw [Fin.prod_univ_add] at this
  simp only [Fin.append_left, Fin.append_right] at this
  rw [← mean_ind_eq, mean_map, k, boxInt_prod, boxInt_prod, ← this]
  refine mean_congr _ fun os _ => ind_congr ?_
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← every_iff, ← every_iff]
  simp only [shortOf, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.ext_iff]
  exact ⟨fun ⟨_, ⟨u, a, v, c, e1, e2⟩, d1, d2⟩ => ⟨⟨u, a, e1 ▸ d1⟩, v, c, e2 ▸ d2⟩,
    fun ⟨⟨u, a, d1⟩, v, c, d2⟩ => ⟨(u, v), ⟨u, a, v, c, rfl, rfl⟩, d1, d2⟩⟩
theorem keyFails_eq : keyFails b = (mean (each 11 fun _ => unif Long) fun os => ind (shortOf b os = none)).toReal := by
  rw [keyFails, ← mean_ind, unif_pi]
  refine congrArg _ (mean_congr _ fun os _ => ind_congr ?_)
  rw [expandS_read (os := os) fun r => ?_]
  have : Fin.ofNat 11 ((List.replicate 64 (0 : Fin 256) ++ integerToBytes r 2).getD 64 0).val = r := by
    rw [List.getD_append_right _ _ _ _ (by simp), integerToBytes_two]
    have := r.isLt
    exact Fin.ext (by simp; omega)
  funext i
  simp only [this, stream]

/-! ## The two readers -/
theorem reader_of_fair {f : Long → Option R} {lo hi : ℤ} {w : ℕ} (e : hi = lo + w)
    (h : Fair ((unif Long).map fun o => (f o).map Vector.get) (cube lo hi)) :
    Reader f (1 - ((unif Long).map fun o => (f o).map Vector.get) none) lo w := fun x => by
  have m : x ∈ cube lo hi ↔ ∀ j, lo ≤ x j ∧ x j ≤ lo + w := by simp only [cube, Fintype.mem_piFinset, mem_Icc, e]
  rw [← mean_map (unif Long) (fun o => (f o).map Vector.get) fun r => ind (r = some x), mean_ind_eq, flatMass]
  split_ifs with c
  · rw [(h x).1 (m.2 c), cube, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc, e,
      show (lo + w + 1 - lo).toNat = w + 1 by omega, Nat.cast_pow, div_eq_mul_inv, ENNReal.inv_pow]
  · rw [(h x).2 (mt m.1 c), mul_zero]
theorem mask_reader : Reader (fun o => some (maskPoly o)) 1 (-524287) 1048575 := by
  have h := Count.maskExact ml65 stock65 1024 [] (by norm_num)
  have w : 32 * (1 + bitlen (ml65.gamma1 - 1)) = 640 := by rw [show bitlen (ml65.gamma1 - 1) = 19 from bitlens.2.2.2.1]
  have e : some <$> maskOn ml65 1024 [] = (unif Long).map fun o => (some (maskPoly o)).map Vector.get := by
    rw [maskOn, onBytes, w, PMF.monad_map_eq_map, PMF.monad_map_eq_map, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun o => ?_)
    rw [Function.comp, h_read (o := o) rfl, maskPoly, Option.map_some]
  rw [e, show (1 : ℤ) - (ml65.gamma1 : ℕ) = -524287 by norm_num, show ((ml65.gamma1 : ℕ) : ℤ) = 524288 by norm_num] at h
  have := reader_of_fair (f := fun o => some (maskPoly o)) (lo := -524287) (w := 1048575) (by norm_num) h
  rwa [← mean_ind_eq, mean_map, mean_congr _ (g' := fun _ => 0) fun _ _ => ind_neg (by simp), mean_const, tsub_zero] at this
theorem bounded_reader (hb : b.bounded ≤ 1024) : ∃ c, Reader (boundedPoly b) c (-4) 8 :=
  ⟨_, reader_of_fair (hi := 4) rfl (Count.boundedExact ml65 stock65 b 1024 [] hb).2⟩
end Fips204.Derived
