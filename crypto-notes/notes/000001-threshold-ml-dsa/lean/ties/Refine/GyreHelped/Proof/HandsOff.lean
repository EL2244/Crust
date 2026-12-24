import Refine.GyreHelped.Proof.HandRun
import GyreHelped.Proof.Handoff
/-! # A hand-off shares the lanes' values -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Polynomial

theorem isHandoff' : IsHandoff := by
  intro O P B replies h got hB hr
  obtain ⟨rfl, hg⟩ := ran_unique O hB hr
  intro p c hc S n v ρ
  have msg (a) (ha : a ∈ B.r.A P) : (valuesOf O B a).getD (p * P.width + c) 0 = Handoff.message v ρ a := by
    obtain ⟨h1, -, -, -, h5⟩ := hB.senders a ha
    rw [values_get O B a p hc, Sender.sent, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
      Option.getD_some, Handoff.message, Handoff.message, h1]
    have : ∑ j : Fin S.length, masks O ((B.sender a).key.holder S[j]) a S[j] (labelIn O B) n c = ∑ j, ρ a j :=
      sum_congr rfl fun j _ => by rw [h5 S[j] (List.getElem_mem _)]; rfl
    exact congrArg (v a - ·) this
  refine ⟨fun a ha => ⟨_, _, handOff_eq O hB ha, values_length O B a, msg a ha⟩, fun s => ⟨?_, fun hv j => ?_⟩⟩
  · refine (flat_of_get hB _ hc).trans (sum_congr rfl fun a ha => congrArg (_ * ·) ?_)
    have ha : a ∈ B.r.A P := List.mem_toFinset.1 ha
    have le : (p.val + 1) * P.width ≤ B.r.groups.length * P.width := Nat.mul_le_mul_right _ p.2
    rw [Nat.succ_mul] at le
    simp only [List.getElem?_map, List.getElem?_idxOf ha, Option.map_some, Option.bind_some, List.getElem?_ofFn]
    have lt : p.val * P.width + c < B.r.groups.length * P.width := lt_of_lt_of_le (Nat.add_lt_add_left hc _) le
    simp only [dif_pos lt, Option.getD_some, readOf]
    exact msg a ha
  · have hj : S[j] ∈ B.r.S P := List.getElem_mem _
    refine ⟨attemptOf O (B.signer S[j]).key B.r (labelIn O B) B.r.groups[p.val] (laneOf B p) s, by rw [hg _ hj]; exact taken_mem O S[j] p s hv,
      rfl, ?_⟩
    simp only [attemptOf, S]
    rw [flat_of_get hB _ hc]
    exact sum_congr rfl fun a _ => congrArg (fun y : Fin P.N => _ * masks O ((B.signer S[j]).key.helper a) a y (labelIn O B) n c)
      (hB.signers _ hj).1

/-! ## Listing a share is linear -/
theorem ofFn_add {n : ℕ} (f g : Fin n → Fq) : ofFn (f + g) = List.zipWith (· + ·) (ofFn f) (ofFn g) :=
  List.ext_getElem (by simp only [List.length_ofFn, List.length_zipWith, min_self]) fun i _ _ => by
    simp only [List.getElem_ofFn, List.getElem_zipWith, Pi.add_apply]
theorem ofFn_smul {n : ℕ} (t : Fq) (f : Fin n → Fq) : ofFn (t • f) = (ofFn f).map (t * ·) := by rw [List.map_ofFn]; rfl
variable {N : ℕ}
theorem flatF_add (x y : Fin N → F11) : ∀ S : List (Fin N), flatF S (x + y) = List.zipWith (· + ·) (flatF S x) (flatF S y)
  | [] => rfl
  | i :: S => by
    have := flatF_add x y S
    simp only [flatF, List.flatMap_cons] at this ⊢
    rw [List.zipWith_append (by simp only [List.length_ofFn]), this, Pi.add_apply, coords_add, ofFn_add]
theorem flatF_smul (t : Fq) (x : Fin N → F11) (S : List (Fin N)) : flatF S (t • x) = (flatF S x).map (t * ·) := by
  simp only [flatF, List.map_flatMap, Pi.smul_apply, coords_smul, ofFn_smul]
theorem flat_add (S : List (Fin N)) (x y : Share N) : Share.flat S (x + y) = List.zipWith (· + ·) (x.flat S) (y.flat S) := by
  unfold Share.flat
  rw [List.zipWith_append (by simp only [List.length_append, List.length_ofFn]),
    List.zipWith_append (by simp only [List.length_append, List.length_ofFn]),
    List.zipWith_append (by simp only [List.length_append, List.length_ofFn]), List.zipWith_append (by simp only [List.length_ofFn]),
    ← ofFn_add, ← ofFn_add, ← ofFn_add, ← ofFn_add, ← flatF_add]
  rfl
theorem flat_smul (S : List (Fin N)) (t : Fq) (x : Share N) : Share.flat S (t • x) = (x.flat S).map (t * ·) := by
  unfold Share.flat
  simp only [List.map_append, ← ofFn_smul, ← flatF_smul]
  rfl
/-- Value `c` of a listed share. -/
def flatAt (S : List (Fin N)) (c : ℕ) : Share N →ₗ[Fq] Fq where
  toFun x := (x.flat S).getD c 0
  map_add' x y := by
    simp only [flat_add, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    by_cases h : c < 3764 + 11 * S.length
    · rw [List.getElem?_eq_getElem (by rwa [Share.flat_length]), List.getElem?_eq_getElem (l := y.flat S) (by rwa [Share.flat_length])]
      rfl
    · rw [List.getElem?_eq_none (by rw [Share.flat_length]; omega), List.getElem?_eq_none (l := y.flat S) (by rw [Share.flat_length]; omega)]
      exact (add_zero _).symm
  map_smul' t x := by
    simp only [flat_smul, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (x.flat S)[c]? <;> simp

/-! ## Values of polynomials -/
/-- `f` is the function of a polynomial of degree below `n`. -/
def Deg (n : ℕ) (f : Fq → Fq) : Prop := ∃ p : Fq[X], p.natDegree < n ∧ ∀ x, f x = p.eval x
theorem Deg.add {n f g} (h : Deg n f) (k : Deg n g) : Deg n fun x => f x + g x := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨p', k1, k2⟩ := k
  exact ⟨p + p', (natDegree_add_le _ _).trans_lt (max_lt h1 k1), fun x => by rw [eval_add, ← h2, ← k2]⟩
theorem deg_sum {ι M : Type} [Fintype ι] [AddCommGroup M] [Module Fq M] {n : ℕ} (hn : 0 < n) (l : M →ₗ[Fq] Fq) (e : ι → ℕ) (c : ι → M)
    (h : ∀ i, e i < n) : Deg n fun x => l (∑ i, x ^ e i • c i) :=
  ⟨∑ i, C (l (c i)) * X ^ e i, Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (h i))) (by omega), fun x => by
      simp only [map_sum, map_smul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, mul_comm]⟩
theorem Deg.coef {n f} (h : Deg n f) : ∃ c : Fin n → Fq, ∀ x, f x = Handoff.evalAt c x := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨fun i => p.coeff i, fun x => by rw [h2, eval_eq_sum_range' h1, ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i)]; rfl⟩

def packEL : Vec 6 Fq →ₗ[Fq] (Fin 308 → Fq) where
  toFun := Layer.packE
  map_add' x y := funext fun j => by
    simp only [Layer.packE, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp [mul_add]
  map_smul' t x := funext fun j => by
    simp only [Layer.packE, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp [mul_left_comm]
def packMaskL : Vec 5 Fq →ₗ[Fq] (Fin 640 → Fq) where
  toFun := packMask
  map_add' x y := funext fun j => by simp only [Layer.packMask, Pi.add_apply]; ring
  map_smul' t x := funext fun j => by simp only [Layer.packMask, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
/-- The packed values `V₀` of `(ξ, x, E)`. -/
def packV : (Vec 5 Fq × Vec 6 Fq × Vec 6 Fq) →ₗ[Fq] (Fin 284 → F11) where
  toFun u := pack (Layer.packE u.2.2, u.1, u.2.1)
  map_add' x y := by rw [← map_add]; exact congrArg (fun e => pack (e, _)) (packEL.map_add _ _)
  map_smul' t x := by rw [← map_smul]; exact congrArg (fun e => pack (e, _)) (packEL.map_smul _ _)
def firstPart : (Vec 5 Fq × Vec 6 Fq × Vec 6 Fq) →ₗ[Fq] Share N where
  toFun u := (u.1, u.2.1, Layer.packE u.2.2, 0, 0)
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext (packEL.map_add _ _) (add_zero _).symm))
  map_smul' _ _ := Prod.ext rfl (Prod.ext rfl (Prod.ext (packEL.map_smul _ _) (smul_zero _).symm))
def maskPart : Vec 5 Fq →ₗ[Fq] Share N where
  toFun m := (0, 0, 0, packMask m, 0)
  map_add' _ _ := Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
    (Prod.ext (packMaskL.map_add _ _) (add_zero _).symm)))
  map_smul' _ _ := Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm
    (Prod.ext (packMaskL.map_smul _ _) (smul_zero _).symm)))
def tagPart : (Fin N → F11) →ₗ[Fq] Share N := .inr _ _ _ ∘ₗ .inr _ _ _ ∘ₗ .inr _ _ _ ∘ₗ .inr _ _ _
theorem dot_evalAt {a b : ℕ} (K : Fin a → Fin 284 → F11) (V : Fin b → Fin 284 → F11) (x : Fq) :
    Layer.dot lock (evalAt K x) (evalAt V x) = ∑ i : Fin a × Fin b, x ^ (i.1.val + i.2.val) • Layer.dot lock (K i.1) (V i.2) := by
  simp only [Layer.dot, evalAt, Finset.sum_apply, Pi.smul_apply, sum_mul_sum, smul_sum, Fintype.sum_prod_type, pow_add,
    smul_mul_smul_comm]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem outputs_eq {k : ℕ} (u : Vec 5 Fq × Vec 6 Fq × Vec 6 Fq) (m lane) (K : Fin N → Fin 284 → F11) :
    Ready.outputs (k := k) ⟨u.1, u.2.1, u.2.2, m, lane⟩ K =
      firstPart u + maskPart m + tagPart fun i => Layer.dot lock (K i) (packV u) :=
  Prod.ext ((add_zero _).trans (add_zero u.1)).symm (Prod.ext ((add_zero _).trans (add_zero u.2.1)).symm
    (Prod.ext ((add_zero _).trans (add_zero (Layer.packE u.2.2))).symm (Prod.ext ((add_zero _).trans (zero_add (packMask m))).symm
      ((congrArg (· + _) (add_zero (0 : Fin N → F11))).trans (zero_add _)).symm)))
theorem flatAt_apply (S : List (Fin N)) (c : ℕ) (x : Share N) : flatAt S c x = (x.flat S).getD c 0 := by
  simp only [flatAt, LinearMap.coe_mk, AddHom.coe_mk]
theorem getElem_getD {l : List Fq} {c : ℕ} (h : c < l.length) : l[c] = l.getD c 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem outputs_deg {P : Setting} (B : Batch P) (S : List (Fin P.N)) (n : Fq) (c : ℕ) {d : ℕ}
    (hd : (P.h + P.k - 1) + P.h + P.level - 1 < d) :
    Deg d fun x => (((B.group n x).outputs fun i => evalAt (B.cK i) x).flat S).getD c 0 := by
  obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := P.helpers
  have := ((deg_sum (n := d) (by omega) (flatAt S c ∘ₗ firstPart) Fin.val (B.c n) fun i => by have := i.2; omega).add
    (deg_sum (n := d) (by omega) (flatAt S c ∘ₗ maskPart) Fin.val (B.cm n) fun i => by have := i.2; omega)).add
    (deg_sum (n := d) (by omega) (flatAt S c ∘ₗ tagPart) (fun i : Fin (P.h + P.level) × Fin (P.h + P.k) => i.1.val + i.2.val)
      (fun i j => Layer.dot lock (B.cK j i.1) (packV (B.c n i.2))) fun i => by have := i.1.2; have := i.2.2; omega)
  refine cast (congrArg (Deg d) (funext fun x => ?_)) this
  have e : packV (evalAt (B.c n) x) = evalAt (fun i => packV (B.c n i)) x := by simp only [evalAt, map_sum, map_smul]
  have tags : (fun i => Layer.dot lock (evalAt (B.cK i) x) (packV (evalAt (B.c n) x))) =
      ∑ i : Fin (P.h + P.level) × Fin (P.h + P.k), x ^ (i.1.val + i.2.val) • fun j => Layer.dot lock (B.cK j i.1) (packV (B.c n i.2)) :=
    funext fun j => by rw [e, dot_evalAt, Finset.sum_apply]; rfl
  rw [← flatAt_apply, Batch.group, outputs_eq, tags, map_add, map_add]
  simp only [LinearMap.comp_apply, evalAt]

theorem handsOff' : HandsOff := by
  intro O P B hB
  refine ⟨_, _, _, ran O hB, fun p s => ⟨rfl, fun hv => ⟨fun j => attemptOf O (B.signer j).key B.r (labelIn O B) B.r.groups[p] (laneOf B p) s,
    fun j _ => ⟨taken_mem O j p s hv, rfl, rfl, rfl, fun k => ZMod.val_cast_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide))⟩, ?_⟩⟩⟩
  obtain ⟨-, -, f3, f4, f5, f6⟩ := hB.rules.facts
  refine List.ext_getElem (by simp only [Share.flat_length]) fun c h1 h2 => ?_
  have hc : c < P.width := by rwa [Share.flat_length, f3] at h2
  obtain ⟨-, hs⟩ := isHandoff' O P B _ _ _ hB (ran O hB) p c hc
  obtain ⟨co, hco⟩ := (outputs_deg B (B.r.S P) (handedOf O B).request.groups[p] c (d := (B.r.H' P).card) (by
    rw [Request.H', List.toFinset_card_of_nodup f6, f4]; exact hB.rules.2.2.2.2.2.2.2.2.2.1)).coef
  have correct := Handoff.correct _ _ (B.r.S P).length _ P.points (B.r.H' P) co (fun a j =>
    masks O ((B.signer (B.r.S P)[j]).key.helper a) a (B.r.S P)[j] (handedOf O B).label (handedOf O B).request.groups[p] c) le_rfl s
  rw [getElem_getD, getElem_getD, ← flatAt_apply, map_add, map_sum, sum_toFinset_at f5, flatAt_apply, (hs s).1]
  have e3 := hco (P.points.lane s)
  simp only [hB.levels] at e3
  rw [← e3] at correct
  refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun a ha => ?_) (sum_congr rfl fun j _ => ?_)) correct
  · have := hco (P.points.helper a)
    simp only [← (hB.senders a (List.mem_toFinset.1 ha)).2.2.1] at this
    simp only [Handoff.message, ← this]
  · rw [flatAt_apply]
    refine (flat_of_get hB _ hc).trans (sum_congr rfl fun a _ => ?_)
    simp only [(hB.signers (B.r.S P)[j] (List.getElem_mem _)).1]; rfl
end Refine.GyreHelped.Hand
theorem Refine.GyreHelped.handsOff : Refine.GyreHelped.HandsOff := Hand.handsOff'
theorem Refine.GyreHelped.isHandoff : Refine.GyreHelped.IsHandoff := Hand.isHandoff'
