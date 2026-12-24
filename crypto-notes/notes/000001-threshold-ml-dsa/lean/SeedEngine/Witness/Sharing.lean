import SeedEngine.Proof.SharingRoot
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-! # Witnesses for sharing from seeds

The first parts build the kinds of the table of rings and three public maps (a coefficient, reduction modulo 2 and a bit times 8), and run the claims on them, so the
premises can be met. The last part holds controls, each of which shows that a claim fails when one premise is dropped. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Polynomial Proof

/-! ## Kinds -/
namespace Sharing

/-- The polynomial `X⁵ + X² + 1` over the integers modulo `2^m`. -/
abbrev quintic (m : ℕ) : (ZMod (2 ^ m))[X] := X ^ 5 + X ^ 2 + 1

/-- Polynomials modulo `X⁵ + X² + 1` over the integers modulo `2^m`. This is the field of 32 elements for `m = 1`, and the
Galois ring of degree 5 over the integers modulo 16 for `m = 4`. -/
abbrev Gal (m : ℕ) : Type := AdjoinRoot (quintic m)

/-- The root of the polynomial. -/
def gen (m : ℕ) : Gal m := AdjoinRoot.root (quintic m)

theorem gen_root (m : ℕ) : gen m ^ 5 + gen m ^ 2 + 1 = 0 := by
  simpa [gen] using AdjoinRoot.eval₂_root (quintic m)

theorem two_pow_eq_zero (m : ℕ) : (2 : Gal m) ^ m = 0 := by
  have h : ((2 ^ m : ℕ) : Gal m) = 0 := by
    rw [← map_natCast (AdjoinRoot.of (quintic m)), ZMod.natCast_self, map_zero]
  exact_mod_cast h

theorem quintic_monic (m : ℕ) : (quintic m).Monic := by
  unfold quintic
  monicity!

/-- Holder `j` has the point `gen ^ j`, for 31 holders. -/
def galPoints (m : ℕ) : Points (Fin 31) (Gal m) where
  x j := gen m ^ j.val
  apart j l h := root_pow_apart ⟨m, two_pow_eq_zero m⟩ (gen_root m) j.2 l.2 (Fin.val_ne_of_ne h)

/-- Coordinate `i` on the basis of powers of the root. -/
def coord (m i : ℕ) : Gal m →ₗ[ZMod (2 ^ m)] ZMod (2 ^ m) :=
  lcoeff _ i ∘ₗ AdjoinRoot.modByMonicHom (quintic_monic m)

theorem coord_natCast (m a : ℕ) : coord m 0 (a : Gal m) = a := by
  nontriviality ZMod (2 ^ m)
  have hd : (quintic m).degree = 5 := by
    unfold quintic
    compute_degree!
  rw [← map_natCast (AdjoinRoot.of (quintic m)), ← AdjoinRoot.mk_C, coord, LinearMap.comp_apply,
    AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (quintic_monic m)).2 (degree_C_le.trans_lt (by rw [hd]; norm_num))]
  simp

/-- **Bits and values modulo `2ⁿ`.** Values modulo `2ⁿ` with points modulo `2^m` for 31 holders, at the slot 0. Bits have
`n = m = 1`, and values modulo `2ⁿ` for `n ≤ 4` have `m = 4`. -/
abbrev galKind (n m : ℕ) (h : n ≤ m) : Kind (Fin 31) Unit where
  V := ZMod (2 ^ n)
  P := Gal m
  pts := galPoints m
  slot _ := 0
  isSlot _ j := by simpa [galPoints] using (root_isUnit (gen_root m)).pow j.val
  W := (AdjoinRoot.of (quintic m)).range
  pr := (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n))).toAddMonoidHom.comp (coord m 0).toAddMonoidHom
  up v := (v.val : Gal m)
  up_mem v := natCast_mem _ _
  pr_up v := by
    change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n)) (coord m 0 _) = v
    rw [coord_natCast, map_natCast, ZMod.natCast_zmod_val]

theorem galKind_pr (n m : ℕ) (h : n ≤ m) (a : ℕ) : (galKind n m h).pr (a : Gal m) = (a : ZMod (2 ^ n)) := by
  change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ n)) (coord m 0 _) = _
  rw [coord_natCast, map_natCast]

/-- Bits, with points in the field of 32 elements. -/
abbrev bits : Kind (Fin 31) Unit := galKind 1 1 le_rfl

/-- Values modulo 16, with points in the Galois ring. -/
abbrev sixteen : Kind (Fin 31) Unit := galKind 4 4 le_rfl

/-- **Residues and whole values in a field.** A finite field with distinct points, and slots apart from them. -/
abbrev fieldKind (H σ F : Type) [Field F] [Fintype F] (x : H → F) (hx : Injective x) (a : σ → F) (ha : ∀ s j, a s ≠ x j) :
    Kind H σ where
  V := F
  P := F
  pts := ⟨x, fun _ _ h => (sub_ne_zero.2 (hx.ne h)).isUnit⟩
  slot := a
  isSlot s j := (sub_ne_zero.2 (ha s j)).isUnit
  W := ⊤
  pr := AddMonoidHom.id F
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

instance modulusPrime : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- Residues modulo `q = 8380417`, where holder `j` of 31 has the point `j + 1`, at the slot 0. -/
abbrev residuesQ : Kind (Fin 31) Unit :=
  fieldKind (Fin 31) Unit (ZMod 8380417) (fun j => (j.val + 1 : ℕ)) (by decide +kernel) (fun _ => 0) (by decide +kernel)

instance wholeFintype : Fintype (GaloisField 8380417 11) := Fintype.ofFinite _

/-- Whole values in the field of `q¹¹` elements, with the same points and slot. -/
abbrev wholeQ : Kind (Fin 31) Unit :=
  fieldKind (Fin 31) Unit (GaloisField 8380417 11) (fun j => algebraMap (ZMod 8380417) _ (residuesQ.pts.x j))
    ((algebraMap (ZMod 8380417) _).injective.comp (by decide +kernel)) (fun _ => 0)
    fun s j h => (residuesQ.isSlot s j).ne_zero <| sub_eq_zero.2 <| (algebraMap (ZMod 8380417) (GaloisField 8380417 11)).injective <|
      (map_zero _).trans h

theorem card_gal (m : ℕ) (hm : 0 < m) : Nat.card (Gal m) = (2 ^ m) ^ 5 := by
  have : Fact (1 < 2 ^ m) := ⟨Nat.one_lt_two_pow hm.ne'⟩
  have hd : (quintic m).natDegree = 5 := by
    unfold quintic
    compute_degree!
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' (quintic_monic m)).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, hd]
  simp

/-! ## Public maps -/

/-- A public coefficient among the values. -/
def coefficient {H σ : Type} (k : Kind H σ) (c : k.W) : k.Map k where
  map := AddMonoidHom.mulLeft (c : k.P)
  point _ _ := mul_left_comm _ _ _
  slot _ _ := mul_left_comm _ _ _
  value _ hy := k.W.mul_mem c.2 hy

/-- Reduction of points modulo 2, as a map of rings. -/
def reduceHom : Gal 4 →+* Gal 1 :=
  AdjoinRoot.map (ZMod.castHom (pow_dvd_pow 2 (by norm_num)) (ZMod (2 ^ 1))) _ _ (by simp [quintic])

theorem mem_range_iff {m : ℕ} {y : Gal m} : y ∈ (AdjoinRoot.of (quintic m)).range ↔ ∃ a : ℕ, y = a := by
  refine ⟨?_, fun ⟨a, h⟩ => h ▸ natCast_mem _ _⟩
  rintro ⟨c, rfl⟩
  exact ⟨c.val, by rw [← map_natCast (AdjoinRoot.of (quintic m)), ZMod.natCast_zmod_val]⟩

/-- Reduction modulo 2, from values modulo `2ⁿ` to bits. -/
def reduce (n : ℕ) (h : n ≤ 4) : (galKind n 4 h).Map bits where
  map := reduceHom.toAddMonoidHom
  point j y := by
    change reduceHom (gen 4 ^ j.val * y) = gen 1 ^ j.val * reduceHom y
    simp [reduceHom, gen]
  slot _ y := by simp
  value y hy := by
    obtain ⟨a, rfl⟩ := mem_range_iff.1 hy
    exact mem_range_iff.2 ⟨a, map_natCast reduceHom a⟩

/-- The Galois ring modulo 2. -/
abbrev Half : Type := Gal 4 ⧸ Ideal.span {(2 : Gal 4)}

/-- The field of 32 elements maps to the Galois ring modulo 2. -/
def toHalf : Gal 1 →+* Half :=
  haveI := ringChar.charP Half
  AdjoinRoot.lift (ZMod.castHom (m := ringChar Half) (ringChar.dvd (by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.2 (by norm_num))) Half)
    (Ideal.Quotient.mk _ (gen 4)) (by simpa [quintic] using congrArg (Ideal.Quotient.mk (Ideal.span {(2 : Gal 4)})) (gen_root 4))

/-- Multiplication by 8 on the Galois ring modulo 2. -/
def eightfold : Half →+ Gal 4 :=
  QuotientAddGroup.lift (Ideal.span {(2 : Gal 4)}).toAddSubgroup (AddMonoidHom.mulLeft (8 : Gal 4)) fun y hy => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hy
    change 8 * (2 * c) = 0
    linear_combination c * two_pow_eq_zero 4

theorem eightfold_mk (y : Gal 4) : eightfold (Ideal.Quotient.mk _ y) = 8 * y := rfl

/-- A bit times 8, from bits to values modulo 16. -/
def timesEight : bits.Map sixteen where
  map := eightfold.comp toHalf.toAddMonoidHom
  point j y := by
    change eightfold (toHalf (gen 1 ^ j.val * y)) = gen 4 ^ j.val * eightfold (toHalf y)
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (toHalf y)
    rw [map_mul, map_pow, ← hz, show toHalf (gen 1) = Ideal.Quotient.mk _ (gen 4) from AdjoinRoot.lift_root _, ← map_pow,
      ← map_mul, eightfold_mk, eightfold_mk, mul_left_comm]
  slot _ y := by simp
  value y hy := by
    obtain ⟨a, rfl⟩ := mem_range_iff.1 hy
    change eightfold (toHalf a) ∈ _
    rw [map_natCast, ← map_natCast (Ideal.Quotient.mk _), eightfold_mk]
    exact mem_range_iff.2 ⟨8 * a, by push_cast; rfl⟩

theorem toHalf_reduce (y : Gal 4) : toHalf (reduceHom y) = Ideal.Quotient.mk _ y := by
  refine DFunLike.congr_fun (AdjoinRoot.ringHom_ext (f := toHalf.comp reduceHom) (Subsingleton.elim _ _) ?_) y
  simp [toHalf, reduceHom, gen]

theorem reduceHom_surjective : Surjective reduceHom := by
  intro y
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  obtain ⟨g', rfl⟩ := Polynomial.map_surjective _ (ZMod.castHom_surjective (pow_dvd_pow 2 (by norm_num : 1 ≤ 4))) g
  refine ⟨AdjoinRoot.mk _ g', ?_⟩
  rw [reduceHom, AdjoinRoot.map, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]

/-- The first `n` of the 31 holders. -/
def firstHolders (n : ℕ) : Finset (Fin 31) := {j | j.val < n}

end Sharing
open Sharing

/-- **The rows of the table of rings.** For 31 holders there are kinds of bits, of values modulo 16, of residues modulo `q` and
of whole values in the field of `q¹¹` elements. -/
theorem tableKinds : Nat.card bits.V = 2 ∧ Nat.card sixteen.V = 16 ∧ Nat.card residuesQ.V = 8380417 ∧
    Nat.card wholeQ.V = 8380417 ^ 11 :=
  ⟨Nat.card_zmod 2, Nat.card_zmod 16, Nat.card_zmod 8380417, GaloisField.card _ _ (by norm_num)⟩

/-- **The ring of points of bits is the field of 32 elements.** -/
theorem bitField : IsField (Gal 1) ∧ Nat.card (Gal 1) = 32 := by
  have hc : Nat.card (Gal 1) = 32 := card_gal 1 one_pos
  have : Finite (Gal 1) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (Gal 1) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  let e : Option (Fin 31) → Gal 1 := fun o => o.elim 0 bits.pts.x
  have inj : Injective e := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (sub_eq_zero.2 h) (bits.isSlot () j).ne_zero
    · exact absurd (sub_eq_zero.2 h.symm) (bits.isSlot () i).ne_zero
    · by_contra hne
      exact (bits.pts.apart i j fun e => hne (congrArg _ e)).ne_zero (sub_eq_zero.2 h)
  have bij : Bijective e := (Nat.bijective_iff_injective_and_card e).2 ⟨inj, by rw [hc]; simp⟩
  refine ⟨⟨exists_pair_ne _, mul_comm, fun {a} ha => ?_⟩, hc⟩
  obtain ⟨_ | j, rfl⟩ := bij.2 a
  · exact absurd rfl ha
  · exact ((root_isUnit (gen_root 1)).pow j.val).exists_right_inv

/-- **The ring of points of values modulo 16 is a Galois ring.** It has `16⁵` elements, 16 is zero and 8 is not, and the units are
the elements that do not reduce to zero in the field of 32 elements. -/
theorem sixteenRing : Nat.card (Gal 4) = 16 ^ 5 ∧ (16 : Gal 4) = 0 ∧ (8 : Gal 4) ≠ 0 ∧
    ∀ y : Gal 4, IsUnit y ↔ reduceHom y ≠ 0 := by
  have := bitField.1.nontrivial
  refine ⟨card_gal 4 (by norm_num), by linear_combination two_pow_eq_zero 4, fun h => ?_,
    fun y => ⟨fun h => (h.map reduceHom).ne_zero, fun h => ?_⟩⟩
  · have h1 := coord_natCast 4 8
    rw [Nat.cast_ofNat, h, map_zero] at h1
    exact absurd h1 (by decide)
  · obtain ⟨z, hz⟩ := bitField.1.mul_inv_cancel h
    obtain ⟨z, rfl⟩ := reduceHom_surjective z
    have h1 : Ideal.Quotient.mk (Ideal.span {(2 : Gal 4)}) (y * z - 1) = 0 := by
      rw [← toHalf_reduce, map_sub, map_mul, hz, map_one, sub_self, map_zero]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    refine isUnit_of_mul_isUnit_left (y := z) ?_
    rw [sub_eq_iff_eq_add'.1 hc]
    exact isUnit_add_two_mul ⟨4, two_pow_eq_zero 4⟩ isUnit_one c

/-- **The public maps do what their names say.** Reduction takes a value modulo 16 to its last bit, and the other map takes a
bit to this bit times 8. -/
theorem mapsAct : (∀ v : ZMod (2 ^ 4), bits.pr ((reduce 4 le_rfl).map (sixteen.up v)) = (v.val : ZMod (2 ^ 1))) ∧
    ∀ b : ZMod (2 ^ 1), sixteen.pr (timesEight.map (bits.up b)) = 8 * (b.val : ZMod (2 ^ 4)) := by
  refine ⟨fun v => ?_, fun b => ?_⟩
  · change bits.pr (reduceHom (v.val : Gal 4)) = _
    rw [map_natCast, galKind_pr]
  · change sixteen.pr (eightfold (toHalf (b.val : Gal 1))) = _
    rw [map_natCast, ← map_natCast (Ideal.Quotient.mk _), eightfold_mk,
      show (8 : Gal 4) * (b.val : Gal 4) = ((8 * b.val : ℕ) : Gal 4) by push_cast; rfl, galKind_pr]
    push_cast
    rfl

/-! ## The premises at work -/

/-- **A masked product from seeds.** For values modulo `2ⁿ` from any pieces, the terms of a panel of `2f + 1` or more sum to the
product of two values less a mask. -/
theorem seededProduct (n m : ℕ) (h : n ≤ m) (f : ℕ) (P : Finset (Fin 31)) (hP : 2 * f + 1 ≤ #P)
    (p p' μ : Sets (Fin 31) f → ZMod (2 ^ n)) :
    let k := galKind n m h
    let pt (r : Sets (Fin 31) f → ZMod (2 ^ n)) := k.pts.point 0 fun U => k.up (r U)
    ∑ j ∈ P, k.pr (k.pts.weight 0 P j * (pt p j * pt p' j - pt μ j)) = (∑ U, p U) * (∑ U, p' U) - ∑ U, μ U := by
  intro k pt
  have hs : ∀ r, k.pts.Shares 0 P f (pt r) (∑ U, k.up (r U)) := fun r => Points.shares_point (k.isSlot ()) _ _
  rw [← map_sum, (((hs p).mul_two (hs p')).sub ((hs μ).mono (by omega))).interpolate subset_rfl (by omega), map_sub,
    pr_sum_up]
  congr 1
  change k.pr ((∑ U, ((p U).val : Gal m)) * ∑ U, ((p' U).val : Gal m)) = _
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul, galKind_pr]
  simp only [Nat.cast_mul, Nat.cast_sum, ZMod.natCast_zmod_val]

/-- **An AND among 25 at degree 12.** The terms of 25 holders, one bit each, sum to the product of two bits from seeds less a mask. -/
theorem andAmong25 (p p' μ : Sets (Fin 31) 12 → ZMod (2 ^ 1)) :
    let pt (r : Sets (Fin 31) 12 → ZMod (2 ^ 1)) := bits.pts.point 0 fun U => bits.up (r U)
    (firstHolders 25).card = 25 ∧
    ∑ j ∈ firstHolders 25, bits.pr (bits.pts.weight 0 (firstHolders 25) j * (pt p j * pt p' j - pt μ j)) =
      (∑ U, p U) * (∑ U, p' U) - ∑ U, μ U :=
  ⟨by decide, seededProduct 1 1 le_rfl 12 _ (by decide) p p' μ⟩

/-- **The points of `f` holders say nothing of a value.** Any points of a set `B` extend to a sharing of degree `#B` of each
value. -/
theorem silentPoints {H R : Type} [CommRing R] (π : Points H R) (a : R) (ha : π.Slot a) (B : Finset H) (y : H → R) (v : R) :
    ∃ y', π.Shares a Set.univ #B y' v ∧ ∀ l ∈ B, y' l = y l :=
  ⟨_, (fills H R π a ha B v y).1, (fills H R π a ha B v y).2.1⟩

/-- **The points of `f` holders say nothing of a value from seeds.** Fix all pieces but that of a set `B`. Each value comes with
chance one over the number of values, together with the same points of `B`. -/
theorem silentSeeds {H σ : Type} [Fintype H] (k : Kind H σ) (f : ℕ) (s : σ) (B : Sets H f) (p : Sets H f → k.V) (v : k.V) :
    ((unif k.V).map fun z => (k.pr (∑ U, k.up (update p B z U)),
      fun l : B.1 => k.pts.point (k.slot s) (fun U => k.up (update p B z U)) l))
        (v, fun l : B.1 => k.pts.point (k.slot s) (fun U => k.up (p U)) l) = 1 / Fintype.card k.V := by
  rw [onePiece H σ k f s B p, PMF.map_apply, tsum_eq_single v, if_pos rfl, unif_apply, one_div]
  exact fun c hc => if_neg fun e => hc (congrArg Prod.fst e).symm

/-- **Twelve holders see a fair bit.** Fix all pieces but that of a set `B` of 12 holders. Each value of the bit comes with chance
one half, together with the same points of `B`. -/
theorem silentTwelve (B : Sets (Fin 31) 12) (p : Sets (Fin 31) 12 → ZMod (2 ^ 1)) (b : ZMod (2 ^ 1)) :
    ((unif bits.V).map fun z => (bits.pr (∑ U, bits.up (update p B z U)),
      fun l : B.1 => bits.pts.point 0 (fun U => bits.up (update p B z U)) l))
        (b, fun l : B.1 => bits.pts.point 0 (fun U => bits.up (p U)) l) = 1 / 2 := by
  refine Eq.trans (by congr!) ((silentSeeds bits 12 () B p b).trans ?_)
  rw [ZMod.card]
  norm_num

/-! ## Controls -/

/-- **A slot at the point of a holder.** If the slot is the point of a member of `U`, the points from the piece 1 at `U` do not
share the sum of the pieces. -/
theorem slotAtPoint {H R : Type} [Fintype H] [CommRing R] [Nontrivial R] (π : Points H R) (f : ℕ) (U : Sets H f) (j : H)
    (hj : j ∈ U.1) :
    let p : Sets H f → R := fun U' => if U' = U then 1 else 0
    ¬ π.Shares (π.x j) Set.univ f (π.point (π.x j) p) (∑ U', p U') := by
  rintro p ⟨g, -, h1, h2⟩
  rw [h2 j trivial, π.point_congr _ (p := p) (p' := 0) fun U' hU' => if_neg fun e : U' = U => hU' (e ▸ hj)] at h1
  simp [Points.point, p] at h1

/-- **One more holder reads the piece.** The point of a holder outside `B` changes with the piece of `B`, one to one. -/
theorem oneMoreHolder {H σ : Type} [Fintype H] (k : Kind H σ) (f : ℕ) (s : σ) (B : Sets H f) (p : Sets H f → k.V) (j : H)
    (hj : j ∉ B.1) : Injective fun z => k.pts.point (k.slot s) (fun U => k.up (update p B z U)) j := by
  intro z z' h
  have split : ∀ w, k.pts.point (k.slot s) (fun U => k.up (update p B w U)) j =
      k.up w * k.pts.phi (k.slot s) B.1 (k.pts.x j) +
        ∑ U ∈ univ.erase B, k.up (p U) * k.pts.phi (k.slot s) U.1 (k.pts.x j) := fun w => by
    rw [Points.point_eq_sum, ← add_sum_erase _ _ (mem_univ B), update_self]
    exact congrArg _ (sum_congr rfl fun U hU => by rw [update_of_ne (ne_of_mem_erase hU)])
  simp only [split, add_left_inj] at h
  rw [← k.pr_up z, ← k.pr_up z', (Points.isUnit_phi (k.isSlot s) hj).mul_right_cancel h]

/-- **The points of `f + 1` holders fix the value** of a sharing of degree `f`. -/
theorem morePoints {H R : Type} [CommRing R] (π : Points H R) (a : R) (f : ℕ) (T : Finset H) (hT : #T = f + 1) (y : H → R)
    (v v' : R) (h : π.Shares a T f y v) (h' : π.Shares a T f y v') : v = v' :=
  h.unique h' subset_rfl subset_rfl (by omega) fun _ _ => rfl

/-- **One degree more.** With degree `#B + 1`, a value and the points of `B` leave the point of a further holder free. -/
theorem degreeAbove {H R : Type} [CommRing R] (π : Points H R) (a : R) (ha : π.Slot a) (B : Finset H) (j : H) (hj : j ∉ B)
    (v z : R) (y : H → R) : ∃ y', π.Shares a Set.univ (#B + 1) y' v ∧ (∀ l ∈ B, y' l = y l) ∧ y' j = z := by
  refine ⟨π.fill a (insert j B) v (update y j z), card_insert_of_notMem hj ▸ Points.shares_fill ha _ _ _ _, fun l hl => ?_, ?_⟩
  · rw [Points.fill_mem ha _ _ (mem_insert_of_mem hl), update_of_ne (fun e : l = j => hj (e ▸ hl))]
  · rw [Points.fill_mem ha _ _ (mem_insert_self _ _), update_self]

/-- **A product leaves the degree.** The points of three or more holders lie on a line, and their squares do not. -/
theorem productDegree {H R : Type} [CommRing R] [Nontrivial R] (π : Points H R) (a : R) (T : Finset H) (hT : 3 ≤ #T) :
    π.Shares a T 1 π.x a ∧ ∀ v, ¬ π.Shares a T 1 (fun j => π.x j * π.x j) v := by
  refine ⟨Points.Shares.points π a T, ?_⟩
  rintro v ⟨g, h1, -, h2⟩
  have h : g = X ^ 2 := Interp.ext π.x T (π.apart_on T) _ _ (by omega) (by rw [natDegree_X_pow]; omega)
    fun j hj => by rw [h2 j hj, eval_pow, eval_X, sq]
  rw [h, natDegree_X_pow] at h1
  omega

/-- **A map must commute with points.** Squaring in the field of 32 elements is additive, commutes with the slot 0 and keeps
bits, and it breaks a sharing of degree 1. -/
theorem squaring : ∃ m : bits.P →+ bits.P, (∀ y, m y = y * y) ∧ (∀ y, m (0 * y) = 0 * m y) ∧ (∀ y ∈ bits.W, m y ∈ bits.W) ∧
    bits.pts.Shares 0 Set.univ 1 bits.pts.x 0 ∧ ¬ bits.pts.Shares 0 Set.univ 1 (fun j => m (bits.pts.x j)) (m 0) := by
  have := bitField.1.nontrivial
  refine ⟨AddMonoidHom.mk' (fun y => y * y) fun x y => by linear_combination x * y * two_pow_eq_zero 1,
    fun _ => rfl, fun y => by simp, fun y hy => bits.W.mul_mem hy hy, Points.Shares.points _ _ _, fun h => ?_⟩
  exact (productDegree bits.pts 0 univ (by decide)).2 _ (h.of_univ _)

/-- **A panel of `f` is too small for a linear form.** For each value there is a sharing of degree `#P` whose points on `P` are
zero. -/
theorem panelOfF {H σ : Type} (k : Kind H σ) (s : σ) (P : Finset H) (v : k.V) :
    ∃ w : H → k.P, k.pts.Shares (k.slot s) P #P w (k.up v) ∧ ∀ j ∈ P, w j = 0 :=
  ⟨_, Points.shares_fill (k.isSlot s) _ P (k.up v) 0, fun _ hj => Points.fill_mem (k.isSlot s) _ _ hj⟩

/-- **A panel of `2f` is too small for a product.** Each value and the value 1 have sharings of degree `f` whose products of
points on the panel are all zero. -/
theorem panelOfTwoF {H σ : Type} (k : Kind H σ) (s : σ) (f : ℕ) (P : Finset H) (hP : #P = 2 * f) (v : k.V) :
    ∃ x y : H → k.P, k.pts.Shares (k.slot s) P f x (k.up v) ∧ k.pts.Shares (k.slot s) P f y 1 ∧ ∀ j ∈ P, x j * y j = 0 := by
  obtain ⟨A, hA, hf⟩ := exists_subset_card_eq (s := P) (n := f) (by omega)
  have hB : #(P \ A) = f := by rw [card_sdiff_of_subset hA]; omega
  refine ⟨_, _, (Points.shares_fill (k.isSlot s) _ A (k.up v) 0).mono hf.le,
    (Points.shares_fill (k.isSlot s) _ (P \ A) 1 0).mono hB.le, fun j hj => ?_⟩
  by_cases h : j ∈ A
  · rw [Points.fill_mem (k.isSlot s) _ _ h, Pi.zero_apply, zero_mul]
  · rw [Points.fill_mem (k.isSlot s) _ _ (mem_sdiff.2 ⟨hj, h⟩), Pi.zero_apply, mul_zero]

/-- **An AND fails among 24 at degree 12.** Two sharings of the bit 1 have terms that sum to 0 over 24 holders. -/
theorem andAmong24 : #(firstHolders 24) = 2 * 12 ∧ bits.pr (1 * 1) = 1 ∧ ∃ x y : Fin 31 → bits.P,
    bits.pts.Shares 0 (firstHolders 24) 12 x 1 ∧ bits.pts.Shares 0 (firstHolders 24) 12 y 1 ∧
      ∑ j ∈ firstHolders 24, bits.pr (bits.pts.weight 0 (firstHolders 24) j * (x j * y j)) = 0 := by
  obtain ⟨x, y, hx, hy, h0⟩ := panelOfTwoF bits () 12 (firstHolders 24) (by decide) 1
  have h1 : bits.up 1 = 1 := Nat.cast_one
  exact ⟨by decide, by rw [mul_one, ← h1, bits.pr_up], x, y, h1 ▸ hx, hy,
    sum_eq_zero fun j hj => by rw [h0 j hj, mul_zero, map_zero]⟩

/-- **Among `2f` preparers** a seed may have no honest holder. -/
theorem twoFPreparers {H : Type} (f : ℕ) (M : Finset H) (hM : #M = 2 * f) :
    ∃ (C : Finset H) (U : Sets H f), #C ≤ f ∧ ∀ j ∈ M, j ∈ U.1 ∨ j ∈ C := by
  obtain ⟨A, hA, hf⟩ := exists_subset_card_eq (s := M) (n := f) (by omega)
  refine ⟨M \ A, ⟨A, hf⟩, by rw [card_sdiff_of_subset hA]; omega, fun j hj => ?_⟩
  exact (Classical.em (j ∈ A)).imp id fun h => mem_sdiff.2 ⟨hj, h⟩

/-- **An odd root flips the lifted bit.** Each square has an odd root too, and with it the wire is the other bit, for both bits. -/
theorem oddRoot (n : ℕ) (ϱ : ZMod (2 ^ (n + 1))) : (∃ ϱ₀, parity ϱ₀ = 1 ∧ ϱ₀ ^ 2 + ϱ₀ = ϱ ^ 2 + ϱ) ∧
    ∀ ϱ₀ : ZMod (2 ^ (n + 1)), parity ϱ₀ = 1 → ϱ₀ ^ 2 + ϱ₀ = ϱ ^ 2 + ϱ → ∀ φ : ZMod 2,
      let wire : ZMod (2 ^ (n + 1)) :=
        (φ - parity ϱ).val + (1 - 2 * (φ - parity ϱ).val) * ((ϱ - ϱ₀) * Ring.inverse (-1 - 2 * ϱ₀))
      wire = (φ + 1).val ∧ wire ≠ φ.val := by
  refine ⟨(exists_root _ (parity_square ϱ) 1).imp fun _ h => h.symm, fun ϱ₀ hp h φ => ?_⟩
  have h1 : ∀ φ : ZMod 2, φ - 1 = φ + 1 ∧ φ + 1 ≠ φ := by decide
  simp only [wire_eq φ h, hp, (h1 φ).1, true_and]
  intro e
  have h2 := congrArg parity e
  rw [parity_val, parity_val] at h2
  exact (h1 φ).2 h2

/-- **The square alone is not one to one, and an odd value has no root.** -/
theorem squareAlone (n : ℕ) : (¬ Injective fun ϱ : ZMod (2 ^ (n + 1)) => ϱ ^ 2 + ϱ) ∧
    ∀ θ ϱ : ZMod (2 ^ (n + 1)), parity θ = 1 → ϱ ^ 2 + ϱ ≠ θ := by
  refine ⟨fun h => ?_, fun θ ϱ hθ e => ?_⟩
  · obtain ⟨x, hx, hp⟩ := exists_root (n := n) _ (parity_square 0) 1
    rw [h hx, parity_eq, map_zero] at hp
    exact zero_ne_one hp
  · rw [← e, parity_square] at hθ
    exact zero_ne_one hθ

/-- **The weights of `γ` are tight.** They total `q - 1`, and the plain weights `2ⁱ` of 23 bits total `q` or more. -/
theorem gammaTight : ∑ i, gammaWeight i = 8380417 - 1 ∧ 8380417 ≤ ∑ i : Fin 23, 2 ^ i.val := by decide

end SeedEngine.Witness
