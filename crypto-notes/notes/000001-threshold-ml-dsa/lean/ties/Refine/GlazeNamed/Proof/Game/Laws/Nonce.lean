import Refine.GlazeNamed.Proof.Game.Laws.One
import Refine.GlazeNamed.Proof.Game.Cells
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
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
/-- The draw at two variances, as coefficients. -/
def drawn₂ (t : Nonce.Rest) : Sampler V := fun f i =>
  (firstKept (320 * 136) (fun b => Rime.gaussianSample t.v₁ t.v₂ (blocksOf b)) f i).map fun y => (Spec.flat y.1, y.2)
theorem draw₂_eq (t : Nonce.Rest) (f i) : Nonce.draw₂ 5 6 t f i = (drawn₂ t f i).map fun y => (lift y.1, y.2) := by
  rw [drawn₂, ← asRime]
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
/-- The bits of a string on which all lanes have the index 0, and the high parts a and b. -/
def marks (a b : Bool) (p : ℕ) : Bool := decide (396 ≤ p ∧ p < 440) && if p < 416 then a else b
def markByte (a b : Bool) (n : ℕ) : Fin 256 := Fin.ofNat _ (Rime.Lemmas.Sampler.bitsNat (marks a b) (8 * n + ·) 8)
theorem mark_bits (a b) (p : ℕ) : (markByte a b (p / 8)).val.testBit (p % 8) = marks a b p := by
  have : ∀ x : Fin 8 → Bool, ∀ r : Fin 8, ((List.ofFn fun t : Fin 8 => if x t then 2 ^ t.val else 0).sum % 256).testBit r = x r := by decide +kernel
  have := this (fun t => marks a b (8 * (p / 8) + t)) ⟨p % 8, by omega⟩
  rwa [Nat.div_add_mod] at this
theorem mark_lanes : ∀ a b, ∀ g < 44, Gauss.index 44 (marks a b) g = 0 ∧ Gauss.high 44 (marks a b) g = (if g < 20 then a else b).toNat := by
  decide +kernel
theorem draw₂_ends (t : Nonce.Rest) : ∃ f i, (drawn₂ t f i).isSome := by
  have : ∀ v : ℕ × ℕ, ∃ a : Bool, ((a.toNat : ℕ) : ℤ) ≠ ((Rime.Lemmas.Sampler.blk v.1 v.2).thr.getD 0 0).fdiv (2 ^ 60) := fun v => by
    generalize Int.fdiv _ _ = z
    by_cases c : z = 0
    · exact ⟨true, by rw [c]; decide⟩
    · exact ⟨false, Ne.symm c⟩
  choose z far using this
  let f : Flow := fun n => markByte (z t.v₁) (z t.v₂) (n % 680)
  have X (i) (hi : i < 64) : Nonce.bit 5 (read f 0 43520) i = marks (z t.v₁) (z t.v₂) := by
    funext p
    by_cases hp : p < 5440
    · rw [Nonce.bit, getElem!_pos _ _ (by rw [Nm.read_length]; omega)]
      unfold Mldsa.read
      rw [List.getElem_ofFn, decide_eq_true (by omega), Bool.true_and, ← mark_bits _ _ p]
      simp only [f]
      congr 3; omega
    · rw [Nonce.bit, marks, decide_eq_false (by omega), decide_eq_false (by omega), Bool.false_and, Bool.false_and]
  have no : ¬ Gauss.fails 5 6 (Nonce.bit 5 (read f 0 43520)) (Rime.Lemmas.Sampler.blk t.v₁.1 t.v₁.2) (Rime.Lemmas.Sampler.blk t.v₂.1 t.v₂.2) = true := by
    rw [Gauss.fails, List.any_eq_true]
    rintro ⟨i, hi, e⟩
    rw [X i (List.mem_range.1 hi), List.filter_eq_nil_iff.2] at e
    · simp at e
    intro g hg
    have l := mark_lanes (z t.v₁) (z t.v₂) g (List.mem_range.1 hg)
    rw [Gauss.tied, show 4 * (5 + 6) = 44 from rfl, l.1, l.2, decide_eq_true_eq]
    split <;> exact far _
  obtain ⟨y, e⟩ : ∃ y, Nonce.draw₂ 5 6 t f 0 = some y := ⟨_, firstKept_first (if_neg no)⟩
  rw [draw₂_eq] at e
  refine ⟨f, 0, ?_⟩
  cases z : drawn₂ t f 0 with
  | none => rw [z] at e; cases e
  | some _ => rfl
theorem law_drawn₂ (t : Nonce.Rest) : Law (drawn₂ t)
    ((Common.given ((unif Rime.Strings).map (Rime.gaussianSample t.v₁ t.v₂)) (·.isSome)).map fun x => Spec.flat (x.getD 0)) := by
  have := (Law.first (g := fun x : Rime.Strings => List.ofFn fun m : Fin (320 * 136) => x m.divNat m.modNat)
    (bytes_word _ blocksOf (fun x => funext (block_get x)) (fun _ => List.length_ofFn) (by
      rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]))
    (fun b => Rime.gaussianSample t.v₁ t.v₂ (blocksOf b)) (fun x => (Rime.gaussianSample t.v₁ t.v₂ x).isSome = true)
    (fun x => (Rime.gaussianSample t.v₁ t.v₂ x).getD 0) (fun x => by
      rw [show blocksOf _ = x from funext (block_get x)]
      cases Rime.gaussianSample t.v₁ t.v₂ x <;> simp)
    (let ⟨f, i, e⟩ := draw₂_ends t; ⟨f, i, by simpa only [drawn₂, Option.isSome_map] using e⟩)).map Spec.flat
  refine this.congr (fun _ _ => rfl) ?_
  rw [given_map, PMF.map_comp, PMF.map_comp]
  rfl
/-- The values n, with y in place of polynomial 5. -/
def fifth (n : V) (y : R) : V := fun i => if i.divNat.val = 5 then y[i.modNat] else n i
theorem lift_fifth (n : V) (y : R) : (lift n).set 5 y = lift (fifth n y) := lift_get (by simp [lift]) fun i => by
  have := i.isLt
  have m : i.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  by_cases c : i.val / 256 = 5
  · rw [fifth, if_pos (show i.divNat.val = 5 from c), c, getElem!_pos (List.set _ _ _) _ (by simp [lift]), List.getElem_set_self, getElem!_pos y _ m]
    rfl
  · rw [fifth, if_neg (show ¬ i.divNat.val = 5 from c), getElem!_pos (List.set _ _ _) _ (by simp [lift]; omega), List.getElem_set_ne (Ne.symm c),
      ← getElem!_pos (lift n) _ (by simp [lift]; omega), get_lift n _ _ (by omega) m]
    exact congrArg n (Fin.ext (by dsimp only; omega))
/-- The integer draw, as coefficients. -/
def drawn (t : Nonce.Rest) : Sampler V := fun f i => (drawn₂ t f i).bind fun n =>
  if t.v₀ = t.v₂ then some n else (Nonce.sample1 t.v₀ f n.2).map fun y => (fifth n.1 y.1, y.2)
theorem draw_eq (t : Nonce.Rest) (f i) : Nonce.draw 5 6 t f i = (drawn t f i).map fun y => (lift y.1, y.2) := by
  rw [Nonce.draw, drawn, draw₂_eq]
  cases drawn₂ t f i with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    · simp only [Option.map_map, Function.comp_def, lift_fifth]
theorem law_drawn {ρ : Row} {t x} (sp : Split ρ) (h : Holding ρ t x) : Law (drawn t) (Spec.sampled ρ) := by
  unfold drawn
  rw [Spec.sampled, ← h.2.2.1, ← h.2.2.2.1]
  by_cases c : ρ.dev₀ = 0
  · simp only [if_pos c, if_pos ((h.plain sp).2 c)]
    exact (law_drawn₂ t).congr (fun f i => by cases drawn₂ t f i <;> rfl) rfl
  · simp only [if_neg c, if_neg (mt (h.plain sp).1 c)]
    have one (n : V) := (law_sample1 (Spec.variance ρ 1)).map (fifth n)
    rw [h.2.2.2.2]
    refine ((law_drawn₂ t).bind (fun n => (one n).near) fun n _ => one n).congr (fun _ _ => rfl) ?_
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun n => ?_)
    rw [Function.comp, PMF.map_comp]
    refine congrArg (PMF.bind _) (funext fun y => congrArg PMF.pure (funext fun i => ?_))
    simp only [Function.comp, fifth, Fin.getElem_fin, Vector.getElem_ofFn]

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
def nonceOf (A : Vector (Vector Rq 5) 6) (cell : ℕ) (y : V) : Glaze.Nonce := ⟨lift y, (Nonce.image A (lift y)).map (· / cell)⟩
theorem attempt_eq (t) (A : Vector (Vector Rq 5) 6) (cell g) {c : V → V} (ce : ∀ n, Nonce.centres 5 6 t g (lift n) = lift (c n)) (f i) :
    Nonce.attempt t A cell g f i = (drawn t f i).bind fun y =>
      (Nonce.roundAll f (lift (c y.1)) y.2).map fun z => (⟨z.1, (Nonce.image A z.1).map (· / cell)⟩, z.2) := by
  rw [Nonce.attempt, draw_eq]
  cases drawn t f i with
  | none => rfl
  | some y =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ce]
    cases Nonce.roundAll f (lift (c y.1)) y.2 <;> rfl
theorem centres_eq {ρ t x} (sp : Split ρ) (h : Holding ρ t x) (g : Fin 257 → ℤ) (n : V) : Nonce.centres 5 6 t ((List.ofFn g).take 256) (lift n) =
    lift (Spec.centre ρ x (t.inverse[·]) (t.phi[·]) g n) :=
  lift_get (by rw [Nonce.centres, List.length_map, List.length_range]) fun i => by rw [same_centre g sp h (flat_lift n), flat_parts]
theorem law_build {ρ : Row} {t x A} {k : Public} (sp : Split ρ) (h : Holding ρ t x) (hA : SameMatrix A k) (cell σ) (g : Fin 257 → ℤ)
    (ends : ∃ f i, (Nonce.build t A cell ((List.ofFn g).take 256) f i).isSome) :
    let c := Spec.centre ρ x (t.inverse[·]) (t.phi[·]) g
    Law (Nonce.build t A cell ((List.ofFn g).take 256)) ((programNonce (images k.1.2) (Spec.sampled ρ) (fun n i => c n i / 2 ^ 64)
      fun n i v => (series σ).keep (c n i) v / 2 ^ 64).map (nonceOf A cell)) := by
  intro c
  obtain ⟨f, i, ends⟩ := ends
  obtain ⟨y, ends⟩ := Option.isSome_iff_exists.1 ends
  obtain ⟨keep, j, e⟩ := retry_mem ends
  have all (n : V) := (law_all (law_round σ) (c n)).map fun z => (⟨z, (Nonce.image A z).map (· / cell)⟩ : Glaze.Nonce)
  have one := ((law_drawn sp h).bind (fun n => (all n).near) fun n _ => all n).congr (attempt_eq t A cell _ (centres_eq sp h g)) rfl
  refine (one.again (fun x => q - 1 ∉ Nonce.image A x.y) ⟨_, one.pos e, keep⟩).congr (fun _ _ => rfl) ?_
  simp only [PMF.map_comp]
  rw [show (fun n => PMF.map ((fun z => (⟨z, (Nonce.image A z).map (· / cell)⟩ : Glaze.Nonce)) ∘ lift) _) = fun n => PMF.map (nonceOf A cell) _ from rfl,
    ← PMF.map_bind, given_map, programNonce]
  exact congrArg (fun T => PMF.map (nonceOf A cell) (Common.given _ T)) (funext fun y => propext (good_iff hA y).symm)

end Refine.Glaze.Play
