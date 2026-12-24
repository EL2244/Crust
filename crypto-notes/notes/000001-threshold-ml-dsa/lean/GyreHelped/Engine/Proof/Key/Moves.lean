import GyreHelped.Engine.Statement.KeyMoves
import GyreHelped.Engine.Proof.Deal.Maps
import GyreHelped.Engine.Proof.Deal.Forms
import GyreHelped.Engine.Proof.Joined
import GyreHelped.Engine.Proof.Key.Generates
/-! # Key generation's part of the coupling: proofs

Each claim is linear algebra: the combination is additive, the vanishing polynomials on helpers and on holders are one product
in setting A, and interpolation through enough helpers gives back a polynomial of low degree. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace GyreHelped.Engine.Key
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {S : Type} [AddCommGroup S] [Module Fq S]

/-! ## One blind absorbs the change -/

theorem flat_add {N ℓ d : ℕ} (x y : Fin N → Fin ℓ → Fin d → S) (u : ℕ) : flat (x + y) u = flat x u + flat y u := by
  unfold flat; split_ifs
  · rfl
  · exact (add_zero 0).symm

theorem combine_add (m m' : Ext S) (R R' : ℕ → S) (n : ℕ) (δ : Ext Fq) :
    combine (m + m') (fun u => R u + R' u) n δ = combine m R n δ + combine m' R' n δ := by
  funext k
  simp only [combine, Pi.add_apply, Finset.sum_apply, Ext.scale, smul_add, Finset.sum_add_distrib]
  abel

theorem combine_neg_self (R : ℕ → S) (n : ℕ) (δ : Ext Fq) : combine (-combine 0 R n δ) R n δ = 0 := by
  funext k
  simp only [combine, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zero_add, Finset.sum_apply, neg_add_cancel]

theorem sum_change {M : ℕ} (f f' : Fin M → Ext S) (a₀ : Fin M) (D : Ext S) (h : ∀ a, a ≠ a₀ → f' a = f a)
    (h0 : f' a₀ = f a₀ - D) : ∑ a, f' a = ∑ a, f a + -D := by
  rw [← Finset.add_sum_erase _ _ (mem_univ a₀), ← Finset.add_sum_erase _ f (mem_univ a₀), h0,
    Finset.sum_congr rfl fun a ha => h a (ne_of_mem_erase ha)]
  abel

/-- **One blind absorbs the change of the keys.** -/
theorem absorbs : Absorbs := by
  intro S _ _ N M ℓ d F F' a₀ δ levels Dk Dl hk hl hb h0 hl0
  refine ⟨?_, fun l hlv => ?_⟩
  · have hs := sum_change F.blind F'.blind a₀ _ (fun a ha => (hb a ha).1) h0
    have hf : flat F'.key = fun u => flat F.key u + flat Dk u := by rw [hk]; exact funext (flat_add _ _)
    rw [Forms.shareComb, Forms.shareComb, hs, hf, combine_add, combine_neg_self, add_zero]
  · have hs := sum_change (F.blindAt l) (F'.blindAt l) a₀ _ (fun a ha => (hb a ha).2 l hlv) (hl0 l hlv)
    have hf : flat (F'.keyAt l) = fun u => flat (F.keyAt l) u + flat (Dl l) u := by
      rw [hl l hlv]; exact funext (flat_add _ _)
    rw [Forms.levelComb, Forms.levelComb, hs, hf, combine_add, combine_neg_self, add_zero]

/-! ## Helpers and holders in setting A -/

theorem prod_transfer {M N : ℕ} (hMN : M = N) {X : Finset (Fin M)} {Y : Finset (Fin N)}
    (h : ∀ (a : Fin M) (b : Fin N), a.val = b.val → (a ∈ X ↔ b ∈ Y)) (f : ℕ → Fq) :
    ∏ a ∈ X, f a.val = ∏ b ∈ Y, f b.val := by
  subst hMN
  rw [show X = Y from Finset.ext fun a => h a a rfl]

theorem card_transfer {M N : ℕ} (hMN : M = N) {X : Finset (Fin M)} {Y : Finset (Fin N)}
    (h : ∀ (a : Fin M) (b : Fin N), a.val = b.val → (a ∈ X ↔ b ∈ Y)) : #X = #Y := by
  subst hMN
  rw [show X = Y from Finset.ext fun a => h a a rfl]

theorem firstOut_transfer {M N : ℕ} (hMN : M = N) {X : Finset (Fin M)} {Y : Finset (Fin N)}
    (h : ∀ (a : Fin M) (b : Fin N), a.val = b.val → (a ∈ X ↔ b ∈ Y)) (n : ℕ) :
    ∀ (a : Fin M) (b : Fin N), a.val = b.val → (a ∈ firstOut X n ↔ b ∈ firstOut Y n) := by
  subst hMN
  rw [show X = Y from Finset.ext fun a => h a a rfl]
  intro a b hab
  rw [Fin.ext hab]

/-- **Offsets, setting A.** -/
theorem offsetA : OffsetA := by
  intro p hp hA j i hji
  obtain ⟨-, -, -, -, -, -, -, -, hsa, -⟩ := hp
  obtain ⟨hMN, hhT, hiff⟩ := hsa hA
  have hcard : #p.Ch = #p.Cs := card_transfer hMN hiff
  have hmem : ∀ (a : Fin p.M) (b : Fin p.N), a.val = b.val → (a ∈ p.C' ↔ b ∈ p.Cs') := by
    intro a b hab
    have hn : p.h - #p.Ch = p.T - 1 - #p.Cs := by rw [hhT, hcard]
    simp only [Setup.C', Setup.Cs', mem_union, hn]
    rw [hiff a b hab, firstOut_transfer hMN hiff _ a b hab]
  have h1 : zeroOn (p := p) p.C' (helperPt j) =
      ∏ b ∈ p.Cs', (fun v : ℕ => (((v + 1 : ℕ) : Fq) - helperPt j) * ((v + 1 : ℕ) : Fq)⁻¹) b.val :=
    prod_transfer hMN hmem (fun v : ℕ => (((v + 1 : ℕ) : Fq) - helperPt j) * ((v + 1 : ℕ) : Fq)⁻¹)
  rw [h1]
  unfold Bare.vanishing
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Layer.point, helperPt, hji]

/-! ## Setting B -/

theorem natCast_ne_zero_of {a : ℕ} (h0 : 0 < a) (ha : a < q) : (a : Fq) ≠ 0 := by
  intro h
  have := GyreHelped.Engine.natCast_inj_lt ha (by unfold q; omega) (h.trans (Nat.cast_zero).symm)
  omega

theorem point_ne_zero {N : ℕ} (hN : N ≤ 1024) (c : Fin N) : Layer.point c ≠ 0 :=
  natCast_ne_zero_of (by omega) (by have := c.2; unfold q; omega)

theorem helperPt_ne_zero {M : ℕ} (hM : M ≤ 1024) (c : Fin M) : helperPt c ≠ 0 :=
  natCast_ne_zero_of (by omega) (by have := c.2; unfold q; omega)

theorem card_C'_le (p : Setup) (h : #p.Ch ≤ p.h) : #p.C' ≤ p.h := by
  have := card_union_le p.Ch (firstOut p.Ch (p.h - #p.Ch))
  have := card_firstOut_le p.Ch (p.h - #p.Ch)
  unfold Setup.C'; omega

/-- The polynomial of degree at most `|C|` that is one at 0 and zero at the points `pt c` of `C`. -/
def vanPoly {ι : Type} (C : Finset ι) (pt : ι → Fq) : Fq[X] := ∏ c ∈ C, Polynomial.C (pt c)⁻¹ * (Polynomial.C (pt c) - X)

theorem vanPoly_natDegree {ι : Type} (C : Finset ι) (pt : ι → Fq) : (vanPoly C pt).natDegree ≤ #C := by
  have h1 : ∀ c ∈ C, (Polynomial.C (pt c)⁻¹ * (Polynomial.C (pt c) - X)).natDegree ≤ 1 := fun c _ => by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
    simp
  have h2 := (natDegree_prod_le C fun c => Polynomial.C (pt c)⁻¹ * (Polynomial.C (pt c) - X)).trans
    (Finset.sum_le_card_nsmul C _ 1 h1)
  simpa [vanPoly] using h2

theorem vanPoly_eval {ι : Type} (C : Finset ι) (pt : ι → Fq) (y : Fq) :
    (vanPoly C pt).eval y = ∏ c ∈ C, (pt c - y) * (pt c)⁻¹ := by
  simp only [vanPoly, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  exact Finset.prod_congr rfl fun c _ => mul_comm _ _

theorem vanPoly_zero {ι : Type} (C : Finset ι) (pt : ι → Fq) (h : ∀ c ∈ C, pt c ≠ 0) : (vanPoly C pt).eval 0 = 1 := by
  rw [vanPoly_eval]
  exact Finset.prod_eq_one fun c hc => by rw [sub_zero, mul_inv_cancel₀ (h c hc)]

/-- The weights at 0 over all helpers, on the values of `Z_{C'}`, sum to one. -/
theorem sum_weight_zeroOn (p : Setup) (hp : p.Ok) :
    ∑ a : Fin p.M, helperWeight univ a 0 * zeroOn (p := p) p.C' (helperPt a) = 1 := by
  obtain ⟨⟨hκ, hκh, hD, hM⟩, -, -, -, hCh, -⟩ := hp
  have hC := card_C'_le p hCh
  have hD0 : p.h < p.M := by unfold Geometry.D₀ at hD; omega
  have hdeg : (vanPoly p.C' helperPt).degree < #(univ : Finset (Fin p.M)) := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt ((vanPoly_natDegree _ _).trans hC) hD0)
  have hfit : ∀ j ∈ (univ : Finset (Fin p.M)), (vanPoly p.C' helperPt).eval (helperPt j) = zeroOn (p := p) p.C' (helperPt j) :=
    fun j _ => vanPoly_eval _ _ _
  rw [sum_helperWeight_of_fit (by unfold q; omega) hdeg hfit 0]
  exact vanPoly_zero _ _ fun c _ => helperPt_ne_zero hM c

/-- **Offsets, setting B.** -/
theorem offsetB : OffsetB := by
  intro p hp
  have hp' := hp
  obtain ⟨-, -, -, hN, -⟩ := hp
  obtain ⟨-, hcard⟩ := Cs'_spec p hp'
  refine ⟨⟨vanPoly p.Cs' Layer.point, (vanPoly_natDegree _ _).trans_lt hcard,
    vanPoly_zero _ _ fun c _ => point_ne_zero hN c, fun c hc => ?_, fun j => ?_⟩, fun y m Δ j v => ?_⟩
  · rw [vanPoly_eval]
    exact Finset.prod_eq_zero hc (by rw [show helperPt c = Layer.point c from rfl, sub_self, zero_mul])
  · rw [vanPoly_eval]; rfl
  · unfold Deal.holderShare
    have h1 := sum_weight_zeroOn p hp'
    calc ∑ a, helperWeight univ a 0 *
          (y a v + (m a v + zeroOn (p := p) p.C' (helperPt a) * Δ v * Bare.vanishing p.Cs' (Layer.point j)))
        = ∑ a, helperWeight univ a 0 * (y a v + m a v) +
          (∑ a : Fin p.M, helperWeight univ a 0 * zeroOn (p := p) p.C' (helperPt a)) *
            (Δ v * Bare.vanishing p.Cs' (Layer.point j)) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by rw [h1]; ring

/-! ## What the helpers hold of a key -/

/-- The first `n` members outside `X` number `n` when there are that many. -/
theorem card_firstOut_eq {m : ℕ} (X : Finset (Fin m)) {n : ℕ} (hn : n ≤ m - #X) : #(firstOut X n) = n := by
  let Y : Finset (Fin m) := univ \ X
  let rank (j : Fin m) : ℕ := #{i | i ∉ X ∧ i < j}
  have hY : #Y = m - #X := by rw [Finset.card_univ_sdiff, Fintype.card_fin]
  have hsub (j : Fin m) : ({i | i ∉ X ∧ i < j} : Finset (Fin m)) ⊆ Y := fun i hi => by
    simp only [Y, mem_sdiff, mem_univ, true_and]
    exact (mem_filter.1 hi).2.1
  have hmono : ∀ j ∈ Y, ∀ j' ∈ Y, j < j' → rank j < rank j' := by
    intro j hj j' _ hjj'
    have hjX : j ∉ X := (mem_sdiff.1 hj).2
    refine Finset.card_lt_card ⟨fun i hi => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, hi.2.trans hjj'⟩
    · have : j ∈ ({i | i ∉ X ∧ i < j'} : Finset (Fin m)) := by simp [hjX, hjj']
      have := hs this
      simp at this
  have hinj : Set.InjOn rank Y := by
    intro j hj j' hj' e
    rcases lt_trichotomy j j' with h | h | h
    · exact absurd e (hmono j hj j' hj' h).ne
    · exact h
    · exact absurd e.symm (hmono j' hj' j hj h).ne
  have hlt : ∀ j ∈ Y, rank j < #Y := fun j hj => Finset.card_lt_card ⟨hsub j, fun hs => by
    have := hs hj
    simp at this⟩
  have himg : Y.image rank = range #Y := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (hlt j hj)
    · rw [card_range, card_image_of_injOn hinj]
  have hfo : firstOut X n = Y.filter fun j => rank j < n := by
    ext j; simp [firstOut, Y, rank]
  have hfi : (Y.filter fun j => rank j < n).image rank = (Y.image rank).filter (· < n) := by
    rw [Finset.filter_image]
  rw [hfo, ← card_image_of_injOn (hinj.mono (filter_subset _ _)), hfi, himg]
  rw [show (range #Y).filter (· < n) = range n by ext x; simp only [mem_filter, mem_range]; omega, card_range]

theorem card_J (p : Setup) (hp : p.Ok) {l : ℕ} (hl : l ∈ p.levels) : #(p.J (l + p.h)) = l + p.h := by
  obtain ⟨-, -, -, -, hCh, -, hlv, -⟩ := hp
  have := (hlv l hl).2
  have := card_C'_le p hCh
  exact card_firstOut_eq p.C' (by omega)

theorem through_add {p : Setup} {V : Type} [AddCommGroup V] [Module Fq V] (J : Finset (Fin p.M)) (x : Fq)
    (v w : Fin p.M → V) : through (p := p) J x (v + w) = through J x v + through J x w := by
  simp only [through, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem through_congr {p : Setup} {V : Type} [AddCommGroup V] [Module Fq V] (J : Finset (Fin p.M)) (x : Fq)
    {v w : Fin p.M → V} (h : ∀ b ∈ J, v b = w b) : through (p := p) J x v = through J x w :=
  Finset.sum_congr rfl fun b hb => by rw [h b hb]

theorem levels_elt {p : Setup} {L : Layer.LockField} (expandA : Rho → Mat) (sl : Slots L) (ω : Table p L) (s : State p L)
    (r : Run p) (l : ℕ) (i : Fin p.N) (b : Fin p.M) :
    ((helperHeld expandA sl ω s b r).map fun o a => sl.elt (o.levels l i a)).getD (0 : Fin L.ℓ → L.F) =
      fun a => sl.elt fun c => levelCoord expandA sl ω s r l i b a c := by
  unfold levelCoord
  cases helperHeld expandA sl ω s b r with
  | none => funext a; simp [Slots.elt]
  | some o => rfl

theorem elt_add {L : Layer.LockField} (sl : Slots L) (u w : Fin sl.d → Fq) : sl.elt (u + w) = sl.elt u + sl.elt w :=
  map_add sl.basis.equivFun.symm u w

theorem elt_smul {L : Layer.LockField} (sl : Slots L) (t : Fq) (u : Fin sl.d → Fq) : t • sl.elt u = sl.elt (t • u) :=
  (map_smul sl.basis.equivFun.symm t u).symm

theorem elt_sum {L : Layer.LockField} (sl : Slots L) {ι : Type} (J : Finset ι) (u : ι → Fin sl.d → Fq) :
    ∑ b ∈ J, sl.elt (u b) = sl.elt (∑ b ∈ J, u b) := (map_sum sl.basis.equivFun.symm u J).symm

/-- **What the helpers hold of a key moves with their points.** -/
theorem heldMoves : HeldMoves := by
  intro p L sl expandA ω ω' s s' r r' l i P hp hl hdeg hmv x
  have hp' := hp
  obtain ⟨⟨hκ, -, -, hM⟩, -, -, -, -, -, hlv, -⟩ := hp
  have hJ := card_J p hp' hl
  have hl1 : 1 ≤ l := hκ.trans (hlv l hl).1
  let v : Fin p.M → Fin L.ℓ → L.F := fun b =>
    ((helperHeld expandA sl ω s b r).map fun o a => sl.elt (o.levels l i a)).getD 0
  let v' : Fin p.M → Fin L.ℓ → L.F := fun b =>
    ((helperHeld expandA sl ω' s' b r').map fun o a => sl.elt (o.levels l i a)).getD 0
  let w : Fin p.M → Fin L.ℓ → L.F := fun b a => sl.elt fun c => (P a c).eval (helperPt b)
  have hv : ∀ b ∈ p.J (l + p.h), v b = v' b + w b := by
    intro b hb
    simp only [v, v', w, levels_elt]
    funext a
    rw [Pi.add_apply, ← elt_add]
    congr 1
    funext c
    exact hmv b hb a c
  have hw : through (p := p) (p.J (l + p.h)) x w = fun a => sl.elt fun c => (P a c).eval x := by
    funext a
    simp only [through, Finset.sum_apply, Pi.smul_apply, w, elt_smul, elt_sum]
    congr 1
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_helperWeight_of_fit (by unfold q; omega)
      (lt_of_le_of_lt degree_le_natDegree (by rw [hJ]; exact_mod_cast (Nat.lt_of_le_of_lt (hdeg a c) (by omega))))
      (fun b _ => rfl) x
  show through (p := p) (p.J (l + p.h)) x v = through (p := p) (p.J (l + p.h)) x v' + _
  rw [through_congr (p.J (l + p.h)) x hv]
  exact (through_add (p.J (l + p.h)) x v' w).trans (congrArg (through (p := p) (p.J (l + p.h)) x v' + ·) hw)

/-! ## The sealed points -/

theorem ofFn_zipWith {n : ℕ} (z : Fq) (a b : Fin n → Fq) :
    List.ofFn (fun i => a i + z * b i) = (List.ofFn a).zipWith (fun x y => x + z * y) (List.ofFn b) := by
  refine List.ext_getElem (by rw [List.length_zipWith, List.length_ofFn, List.length_ofFn, List.length_ofFn, min_self])
    fun k h1 h2 => ?_
  rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn, List.getElem_ofFn]

/-- **The sealed points move as `planting` writes them.** -/
theorem plantMoves : PlantMoves := by
  intro z ρ Δρ A s1 Δ1 s2 Δ2
  refine ⟨ofFn_zipWith z ρ Δρ, ?_⟩
  refine Eq.trans (congrArg List.ofFn (funext fun i => ?_)) (ofFn_zipWith z _ _)
  have hm := generates.2.2
  rw [hm, hm, app_add, app_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## The two ties -/

theorem card_C' (p : Setup) (hp : p.Ok) : #p.C' = p.h := by
  obtain ⟨⟨hκ, -, hD, -⟩, -, -, -, hCh, -⟩ := hp
  have hM : 2 * p.h < p.M := by unfold Geometry.D₀ at hD; omega
  have hd : Disjoint p.Ch (firstOut p.Ch (p.h - #p.Ch)) := by
    rw [Finset.disjoint_left]; intro a ha hb; exact (mem_filter.1 hb).2.1 ha
  unfold Setup.C'
  rw [card_union_of_disjoint hd, card_firstOut_eq p.Ch (by omega)]
  omega

theorem card_Jh (p : Setup) (hp : p.Ok) : #(p.J (p.h + 1)) = p.h + 1 := by
  have hC := card_C' p hp
  obtain ⟨⟨hκ, -, hD, -⟩, -⟩ := hp
  have hM : 2 * p.h < p.M := by unfold Geometry.D₀ at hD; omega
  exact card_firstOut_eq p.C' (by omega)

/-- Through the helpers `J (h + 1)`, the values of `Z_{C'}` read one at 0. -/
theorem sum_weight_J (p : Setup) (hp : p.Ok) :
    ∑ b ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) b 0 * zeroOn (p := p) p.C' (helperPt b) = 1 := by
  have hJ := card_Jh p hp
  have hC := card_C' p hp
  obtain ⟨⟨-, -, -, hM⟩, -⟩ := hp
  have hdeg : (vanPoly p.C' helperPt).degree < #(p.J (p.h + 1)) := by
    rw [hJ]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le ((vanPoly_natDegree _ _).trans hC.le))
  have hfit : ∀ j ∈ p.J (p.h + 1), (vanPoly p.C' helperPt).eval (helperPt j) = zeroOn (p := p) p.C' (helperPt j) :=
    fun j _ => vanPoly_eval _ _ _
  rw [sum_helperWeight_of_fit (by unfold q; omega) hdeg hfit 0]
  exact vanPoly_zero _ _ fun c _ => helperPt_ne_zero hM c

/-- Values that move by `Z_{C'}(x_b) Δ` at the helpers `J (h + 1)` move by `Δ` at 0. -/
theorem through_zeroOn {p : Setup} (hp : p.Ok) {V : Type} [AddCommGroup V] [Module Fq V] {v v' : Fin p.M → V} {Δ : V}
    (h : ∀ b ∈ p.J (p.h + 1), v b = v' b + zeroOn (p := p) p.C' (helperPt b) • Δ) :
    through (p := p) (p.J (p.h + 1)) 0 v = through (p := p) (p.J (p.h + 1)) 0 v' + Δ := by
  rw [through_congr _ _ h]
  refine (through_add (p.J (p.h + 1)) 0 v' fun b => zeroOn (p := p) p.C' (helperPt b) • Δ).trans ?_
  congr 1
  simp only [through, smul_smul, ← Finset.sum_smul]
  rw [sum_weight_J p hp, one_smul]

/-- **The move of one lane is `Z_{C'}` times the value.** -/
theorem liftOne : LiftOne := by
  intro p hp v y
  have hC := card_C' p hp
  obtain ⟨⟨hκ, -, hD, hM⟩, -⟩ := hp
  have hinj : Set.InjOn (Sum.elim helperPt lanePt : Fin p.M ⊕ Fin 1 → Fq) (p.C'.disjSum (univ : Finset (Fin 1))) :=
    (Deal.Forms.helper_lane_inj (M := p.M) (k := 1) hM (by omega)).injOn
  have hdeg : (Polynomial.C v * vanPoly p.C' helperPt).degree < #(p.C'.disjSum (univ : Finset (Fin 1))) := by
    rw [card_disjSum, card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by
      exact_mod_cast Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans (vanPoly_natDegree _ _)))
  have e : Deal.lift p.C' (fun _ : Fin 1 => v) = Polynomial.C v * vanPoly p.C' helperPt := by
    refine (Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg fun i hi => ?_).symm
    rcases i with c | s
    · have hc : c ∈ p.C' := by simpa using hi
      simp only [Sum.elim_inl, eval_mul, eval_C, vanPoly_eval, Pi.zero_apply]
      rw [Finset.prod_eq_zero hc (by rw [sub_self, zero_mul]), mul_zero]
    · simp only [Sum.elim_inr, eval_mul, eval_C]
      rw [show lanePt s = 0 by rw [Subsingleton.elim s 0]; simp [lanePt],
        vanPoly_zero _ _ fun c _ => helperPt_ne_zero hM c, mul_one]
  rw [e, eval_mul, eval_C, vanPoly_eval, mul_comm]
  rfl

/-- **The secret moves with the helpers' points, and the offset of the key stays.** -/
theorem secretMoves : SecretMoves := by
  intro p L sl expandA ω ω' s s' r r' Δ₁ Δ₂ Δρ Δσ hp h1 own rho
  have at0 : ∀ (f : Out1 Fq → Fq) (d : Fq), (∀ (o o' : Out1 Fq) (z : Fq), o.s1 = o'.s1 + z • Δ₁ → o.s2 = o'.s2 + z • Δ₂ →
      o.rho = o'.rho + z • Δρ → f o = f o' + z • d) →
      (∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * ((batch1Out ω s j r).elim 0 f)) = own f + d := by
    intro f d hf
    refine Eq.trans ?_ (through_zeroOn hp (v := fun j => (batch1Out ω s j r).elim 0 f) fun b hb => ?_)
    · rfl
    · obtain ⟨o, o', e, e', a1, a2, a3⟩ := h1 b hb
      rw [e, e']
      exact hf o o' _ a1 a2 a3
  have hs1 : (ownSecret expandA sl ω s r).1 = (ownSecret expandA sl ω' s' r').1 + Δ₁ := by
    refine through_zeroOn hp fun b hb => ?_
    obtain ⟨o, o', e, e', a1, -, -⟩ := h1 b hb
    rw [e, e']; exact a1
  refine ⟨hs1, ?_, fun h2 => ?_⟩
  · have eρ : (fun i => ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * ((batch1Out ω s j r).elim 0 (·.rho i))) =
        fun i => own (·.rho i) + Δρ i := funext fun i => at0 _ _ fun o o' z _ _ a3 => by rw [a3]; rfl
    have e1 : (fun i => ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * ((batch1Out ω s j r).elim 0 (·.s1 i))) =
        (fun i => own (·.s1 i)) + Δ₁ := funext fun i => at0 _ _ fun o o' z a1 _ _ => by rw [a1]; rfl
    have e2 : (fun i => ∑ j ∈ p.J (p.h + 1), helperWeight (p.J (p.h + 1)) j 0 * ((batch1Out ω s j r).elim 0 (·.s2 i))) =
        (fun i => own (·.s2 i)) + Δ₂ := funext fun i => at0 _ _ fun o o' z _ a2 _ => by rw [a2]; rfl
    simp only [keyOf, eρ, e1, e2, rho]
  · have hσ : (ownSecret expandA sl ω s r).2 = (ownSecret expandA sl ω' s' r').2 + Δσ := by
      refine through_zeroOn hp fun b hb => ?_
      obtain ⟨o, o', e, e', a⟩ := h2 b hb
      rw [e, e']
      funext i k
      exact a i k
    have ho : ownSecret expandA sl ω s r = ownSecret expandA sl ω' s' r' + (Δ₁, Δσ) := Prod.ext hs1 hσ
    refine ⟨ho, fun j key key' hk => ?_⟩
    unfold keyOff
    rw [ho, hk, smul_add]
    abel
end GyreHelped.Engine.Key
