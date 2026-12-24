import Refine.Glaze.Proof.Game.Laws.Words
import Refine.Glaze.Proof.Game.Cells
import Refine.Glaze.Proof.Nonce.Mass
/-! # The law of the nonce -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory ProbabilityTheory
open scoped ENNReal
open Common (Bytes each unif)
open Mldsa (read)
variable {α β γ : Type}
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (q Pair)
open Common.KeyOnly (Public)
open Fips204 (R Rq toVec)
open _root_.JointTest (parts images programNonce)

abbrev V := Fin (11 * 256) → ℤ
instance : Countable R := Function.Injective.countable (f := fun x : R => x.toList) fun _ _ => Vector.toList_inj.1
instance : Countable Glaze.Nonce := Function.Injective.countable (f := fun x : Glaze.Nonce => (x.y, x.cells)) fun ⟨_, _⟩ ⟨_, _⟩ e => by
  cases e; rfl
/-- Eleven polynomials from their coefficients. -/
def lift (y : V) : List R := List.ofFn fun p : Fin 11 => Vector.ofFn fun k : Fin 256 => y (finProdFinEquiv (p, k))
theorem get_lift (y : V) (p k : ℕ) (h : p < 11) (h' : k < 256) : ((lift y)[p]!)[k]! = y ⟨p * 256 + k, by omega⟩ := by
  rw [getElem!_pos (lift y) _ (by simpa [lift] using h), getElem!_pos _ k h']
  simp only [lift, List.getElem_ofFn, Vector.getElem_ofFn]
  exact congrArg y (Fin.ext (show k + 256 * p = p * 256 + k by omega))
theorem lift_get {n : List R} (h : n.length = 11) {y : V} (e : ∀ i, (n[i.val / 256]!)[i.val % 256]! = y i) : n = lift y :=
  List.ext_getElem (by simp [lift, h]) fun p h1 _ => Vector.ext fun k hk => by
    have := e ⟨p * 256 + k, by omega⟩
    dsimp only at this
    rw [show (p * 256 + k) / 256 = p by omega, show (p * 256 + k) % 256 = k by omega, ← get_lift y p k (by omega) hk] at this
    rwa [getElem!_pos n, getElem!_pos _ k hk, getElem!_pos (lift y), getElem!_pos _ k hk] at this
theorem flat_lift (y : V) : Flat (lift y) (parts y) :=
  ⟨fun i => by rw [get_lift y _ _ (by omega) (by omega)]; exact congrArg y (Fin.ext (by dsimp only; omega)),
    fun i => by rw [get_lift y _ _ (by omega) (by omega)]; exact congrArg y (Fin.ext (by dsimp only; omega))⟩
theorem flat_parts (y : V) : Spec.flat (parts y) = y := funext fun i => by
  unfold Spec.flat
  split
  · rfl
  · exact congrArg y (Fin.ext (by dsimp only; omega))

/-! ## The integer draw -/
theorem block_get {a b : ℕ} (x : Fin a → Fin b → Fin 256) (i : Fin a) :
    fix b ((List.ofFn fun m : Fin (a * b) => x m.divNat m.modNat).drop (b * i)) = x i := funext fun j => by
  have l : b * i + j < a * b := by
    have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt i.isLt)
    have := j.isLt
    rw [mul_comm a]; rw [Nat.mul_succ] at *; omega
  have p : 0 < b := j.pos
  rw [fix, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop, List.getElem_ofFn]
  congr 1 <;> apply Fin.ext
  · simp [Nat.mul_add_div p, Nat.div_eq_of_lt j.isLt]
  · simp [Nat.mod_eq_of_lt j.isLt]
/-- The integer draw, as coefficients. -/
def drawn (t : Nonce.Rest) : Sampler V := fun f i =>
  (firstKept (320 * 136) (fun b => Rime.gaussianSample t.v₁ t.v₂ (blocksOf b)) f i).map fun y => (Spec.flat y.1, y.2)
theorem draw_eq {t : Nonce.Rest} (h0 : t.v₀ = t.v₂) (f i) : Nonce.draw 5 6 t f i = (drawn t f i).map fun y => (lift y.1, y.2) := by
  rw [Nonce.draw_plain h0, drawn, ← asRime]
  cases e : Nonce.draw₂ 5 6 t f i with
  | none => rfl
  | some y =>
    obtain ⟨j, k, -⟩ := firstKept_mem e
    have l : y.1.length = 11 := by
      dsimp only at k
      split at k
      · cases k
      · rw [← Option.some.inj k]; simp
    refine congrArg some (Prod.ext (lift_get l fun i => ?_) rfl)
    dsimp only [Spec.flat]
    split
    · rfl
    · have := i.isLt
      rw [show 5 + (i.val - 5 * 256) / 256 = i.val / 256 by omega, show (i.val - 5 * 256) % 256 = i.val % 256 by omega]
theorem law_drawn {ρ : Row} {t x} (h : Holding ρ t x) (ends : ∃ f i, (drawn t f i).isSome) : Law (drawn t) (Spec.sampled ρ) := by
  have := (Law.first (g := fun x : Rime.Strings => List.ofFn fun m : Fin (320 * 136) => x m.divNat m.modNat)
    (bytes_word _ blocksOf (fun x => funext (block_get x)) (fun _ => List.length_ofFn) (by
      rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]))
    (fun b => Rime.gaussianSample t.v₁ t.v₂ (blocksOf b)) (fun x => (Rime.gaussianSample t.v₁ t.v₂ x).isSome = true)
    (fun x => (Rime.gaussianSample t.v₁ t.v₂ x).getD 0) (fun x => by
      rw [show blocksOf _ = x from funext (block_get x)]
      cases Rime.gaussianSample t.v₁ t.v₂ x <;> simp)
    (let ⟨f, i, e⟩ := ends; ⟨f, i, by simpa only [drawn, Option.isSome_map] using e⟩)).map Spec.flat
  refine this.congr (fun _ _ => rfl) ?_
  rw [Spec.sampled, given_map, PMF.map_comp, PMF.map_comp, h.2.2.1, h.2.2.2.1]
  rfl

/-! ## The rounding -/
theorem each_each {a b : ℕ} (p : Fin a → Fin b → PMF α) : (each a fun i => each b (p i)) =
    (Common.indep fun m : Fin (a * b) => p m.divNat m.modNat).map fun y i j => y (finProdFinEquiv (i, j)) := by
  ext z
  have e (i j) : ((finProdFinEquiv (i, j) : Fin (a * b)).divNat, (finProdFinEquiv (i, j) : Fin (a * b)).modNat) = (i, j) :=
    finProdFinEquiv.symm_apply_apply (i, j)
  rw [PMF.map_apply, tsum_eq_single fun m => z m.divNat m.modNat, if_pos, Common.indep_apply, Common.Ladder.each_apply',
    ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Common.Ladder.each_apply']
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [(Prod.mk.inj (e i j)).1, (Prod.mk.inj (e i j)).2]
  · funext i j
    dsimp only
    rw [(Prod.mk.inj (e i j)).1, (Prod.mk.inj (e i j)).2]
  · refine fun y hy => if_neg fun c => hy (funext fun m => ?_)
    rw [c]
    exact congrArg y (finProdFinEquiv.apply_symm_apply m).symm
theorem law_one {p : ℤ → PMF ℤ} (h : ∀ c, Law (Normal.round c) (p c)) (v : R) :
    Law (fun f i => Nonce.roundOne f v i) ((each 256 fun j => p v[j]).map Vector.ofFn) := by
  refine ((Law.fold h 256 (fun j => v[j]) []).map fun x => (Vector.ofFn fun j => x[j.val]! : R)).congr (fun f i => ?_) ?_
  · rw [Nonce.roundOne, show v.toList = List.ofFn fun j : Fin 256 => v[j] from
      (congrArg Vector.toList Vector.ofFn_getElem.symm).trans Vector.toList_ofFn]
  · rw [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun x => ?_)
    simp only [Function.comp, List.nil_append, get_ofFn]
theorem law_all {p : ℤ → PMF ℤ} (h : ∀ c, Law (Normal.round c) (p c)) (u : V) :
    Law (fun f i => Nonce.roundAll f (lift u) i) ((Common.indep fun i => p (u i)).map lift) := by
  refine (Law.fold (law_one h) 11 _ []).congr (fun _ _ => rfl) ?_
  have e (m : Fin (11 * 256)) : (Vector.ofFn fun k : Fin 256 => u (finProdFinEquiv (m.divNat, k)))[m.modNat] = u m := by
    rw [Fin.getElem_fin, Vector.getElem_ofFn]
    exact congrArg u (finProdFinEquiv.apply_symm_apply m)
  rw [Common.Ladder.each_map _ _ fun _ => Vector.ofFn, each_each, PMF.map_comp, PMF.map_comp]
  simp only [e]
  refine congrArg (fun φ => PMF.map φ (Common.indep fun i => p (u i))) (funext fun y => ?_)
  simp only [Function.comp, List.nil_append, lift]

/-! ## The nonce -/
theorem imageLaw_eq {A} {k : Public} (hA : SameMatrix A k) {z w} (hw : Flat z w) :
    Nonce.image A z = List.ofFn fun x => (Common.image k.1.2 w x).val := by
  have e1 : toVec (.ofFn fun j : Fin 5 => z[j.val]!) = w.1 := funext fun x => by
    rw [hw.1 x, getElem!_pos (c := z[x.val / 256]!) _ (Nat.mod_lt _ (by norm_num))]; simp [toVec]
  have e2 : toVec (.ofFn fun j : Fin 6 => z[5 + j.val]!) = w.2 := funext fun x => by
    rw [hw.2 x, getElem!_pos (c := z[5 + x.val / 256]!) _ (Nat.mod_lt _ (by norm_num))]; simp [toVec]
  rw [Nonce.image, flat_list, Fips204.matrixVectorNTT_intt, Fips204.toVec_eq, Fips204.flat_add, Fips204.flat_modq,
    ← Fips204.toVec_eq, ← Fips204.toVec_eq, ← Fips204.app_toMat, e1, e2, same_matrix hA]
  rfl
theorem good_iff {A} {k : Public} (hA : SameMatrix A k) (y : V) :
    q - 1 ∉ Nonce.image A (lift y) ↔ (images k.1.2).image y ∈ (images k.1.2).good := by
  rw [imageLaw_eq hA (flat_lift y), List.mem_ofFn]
  simp only [images, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
  refine forall_congr' fun i => not_congr ⟨fun e => ZMod.val_injective _ (e.trans rfl), fun e => by rw [e]; rfl⟩
def nonceOf (A : Vector (Vector Rq 5) 6) (y : V) : Glaze.Nonce := ⟨lift y, (Nonce.image A (lift y)).map (· / 8184)⟩
theorem law_build {ρ : Row} {t x A} {k : Public} (h : Holding ρ t x) (hA : SameMatrix A k) (σ) (g : Fin 257 → ℤ)
    (ends : ∃ f i, (Nonce.build t A 8184 ((List.ofFn g).take 256) f i).isSome) :
    let c := Spec.centre ρ x (t.inverse[·]) (t.phi[·]) g
    Law (Nonce.build t A 8184 ((List.ofFn g).take 256)) ((programNonce (images k.1.2) (Spec.sampled ρ) (fun n i => c n i / 2 ^ 64)
      fun n i v => (series σ).keep (c n i) v / 2 ^ 64).map (nonceOf A)) := by
  intro c
  have ce (n : V) : Nonce.centres 5 6 t ((List.ofFn g).take 256) (lift n) = lift (c n) :=
    lift_get (by rw [Nonce.centres, List.length_map, List.length_range]) fun i => by rw [same_centre g h (flat_lift n), flat_parts]
  have at' (f i) : Nonce.attempt t A 8184 ((List.ofFn g).take 256) f i = (drawn t f i).bind fun y =>
      (Nonce.roundAll f (lift (c y.1)) y.2).map fun z => (⟨z.1, (Nonce.image A z.1).map (· / 8184)⟩, z.2) := by
    rw [Nonce.attempt, draw_eq h.2.2.2.2]
    cases drawn t f i with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ce]
      cases Nonce.roundAll f (lift (c y.1)) y.2 <;> rfl
  obtain ⟨f, i, ends⟩ := ends
  obtain ⟨y, ends⟩ := Option.isSome_iff_exists.1 ends
  obtain ⟨keep, j, e⟩ := retry_mem ends
  have all (n : V) := (law_all (law_round σ) (c n)).map fun z => (⟨z, (Nonce.image A z).map (· / 8184)⟩ : Glaze.Nonce)
  have d := law_drawn h ⟨f, j, by
    rw [at'] at e
    obtain ⟨a, ea, -⟩ := Option.bind_eq_some_iff.1 e
    rw [ea]; rfl⟩
  have one := (d.bind (fun n => (all n).near) fun n _ => all n).congr at' rfl
  refine (one.again (fun x => q - 1 ∉ Nonce.image A x.y) ⟨_, one.pos e, keep⟩).congr (fun _ _ => rfl) ?_
  simp only [PMF.map_comp]
  rw [show (fun n => PMF.map ((fun z => (⟨z, (Nonce.image A z).map (· / 8184)⟩ : Glaze.Nonce)) ∘ lift) _) = fun n => PMF.map (nonceOf A) _ from rfl,
    ← PMF.map_bind, given_map, programNonce]
  exact congrArg (fun T => PMF.map (nonceOf A) (Common.given _ T)) (funext fun y => propext (good_iff hA y).symm)

end Refine.Glaze.Play
