import Refine.SeedEngine.Statement.Images
import Refine.SeedEngine.Proof.Galois
/-! # Points modulo 2^n in the check ring: narrowing, lifting and coordinates -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Rust Finset Polynomial Rings

instance subsingleton_L : Subsingleton (Lam 0) := by
  have : (1 : Lam 0) = 0 := by simpa using two_pow_L (n := 0) (w := 0) le_rfl
  exact subsingleton_of_zero_eq_one this.symm
theorem coordsL_spec {h : ℕ} (y : Lam h) : (coordsL h y).length = 256 ∧ (∀ x ∈ coordsL h y, x < 2 ^ h) ∧ readAt (genL h) y = y := by
  rcases Nat.eq_zero_or_pos h with rfl | p
  · exact Classical.epsilon_spec (p := fun l : List ℕ => l.length = 256 ∧ (∀ x ∈ l, x < 2 ^ 0) ∧ along (genL 0) 256 (l[·]!) = y)
      ⟨List.replicate 256 0, List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; norm_num, Subsingleton.elim _ _⟩
  · exact coordsOn_spec (monic_L h) (degree_L p) y
@[simp] theorem readAt_self {h : ℕ} (y : Lam h) : readAt (genL h) y = y := (coordsL_spec y).2.2
@[simp] theorem map_readAt_self {h : ℕ} (l : List (Lam h)) : l.map (readAt (genL h)) = l := by
  exact (List.map_congr_left fun y _ => readAt_self y).trans (List.map_id' l)
theorem coordsL_along {h : ℕ} (p : 1 ≤ h) (f : ℕ → ℕ) {i : ℕ} (hi : i < 256) : (coordsL h (along (genL h) 256 f))[i]! = f i % 2 ^ h :=
  coordsOn_get (monic_L h) (degree_L p) f hi
theorem coordsL_list {h : ℕ} (p : 1 ≤ h) (f : ℕ → ℕ) : coordsL h (along (genL h) 256 f) = (List.range 256).map fun i => f i % 2 ^ h := by
  refine List.ext_getElem (by simp [(coordsL_spec _).1]) fun i h1 _ => ?_
  rw [← getElem!_pos _ i h1, coordsL_along p f ((coordsL_spec _).1 ▸ h1)]; simp
/-- A lift keeps coefficients that lie under 2^h. -/
theorem readAt_along {R : Type} [CommRing R] {h : ℕ} (p : 1 ≤ h) (z : R) (f : ℕ → ℕ) :
    readAt z (along (genL h) 256 f) = along z 256 fun i => f i % 2 ^ h :=
  along_congr z fun i hi => by rw [coordsL_along p f hi]
theorem along_const {R : Type} [CommRing R] (z : R) {d : ℕ} (p : 0 < d) (c : ℕ) : along z d (fun i => if i = 0 then c else 0) = c := by
  simp [along, p]
theorem readAt_cast {R : Type} [CommRing R] {h : ℕ} (p : 1 ≤ h) (z : R) (c : ℕ) : readAt z (c : Lam h) = (c % 2 ^ h : ℕ) := by
  rw [← along_const (genL h) (d := 256) (by norm_num), readAt_along p, ← along_const z (d := 256) (by norm_num)]
  exact along_congr z fun i _ => by split <;> simp
@[simp] theorem readAt_zero {R : Type} [CommRing R] {h : ℕ} (z : R) : readAt z (0 : Lam h) = 0 := by
  rcases Nat.eq_zero_or_pos h with rfl | p
  · refine (along_congr z (g := fun _ => 0) fun i hi => ?_).trans (by simp [along])
    have s := coordsL_spec (0 : Lam 0)
    have := s.2.1 _ (List.getElem_mem (hi.trans_eq s.1.symm))
    rw [getElem!_pos (coordsL 0 0) i (hi.trans_eq s.1.symm), show (coordsL 0 0)[i]'_ = 0 by omega]
  · simpa using readAt_cast p z 0

/-- The ring map from the check ring into a ring where z is a root of its modulus and 2^h is zero. -/
def readHom {R : Type} [CommRing R] {h : ℕ} (z : R) (root : modulusK z = 0) (two : (2 : R) ^ h = 0) : Lam h →+* R :=
  AdjoinRoot.lift (ZMod.castHom (m := ringChar R) (ringChar.dvd (by exact_mod_cast two)) R) z (by
    rw [← coe_eval₂RingHom, modulusK_map, coe_eval₂RingHom, eval₂_X, root])
theorem readHom_eq {R : Type} [CommRing R] {h : ℕ} (z : R) (root : modulusK z = 0) (two : (2 : R) ^ h = 0) (y : Lam h) :
    readHom z root two y = readAt z y := by
  conv_lhs => rw [← readAt_self y, readAt, along_map]
  exact congrArg (along · _ _) (AdjoinRoot.lift_root _)
/-- Narrowing from h bits to n bits. -/
def down {n h : ℕ} (le : n ≤ h) : Lam h →+* Lam n := readHom (genL n) (root_L n) (two_pow_L le)
theorem down_eq {n h : ℕ} (le : n ≤ h) (y : Lam h) : down le y = readAt (genL n) y := readHom_eq _ _ _ y
@[simp] theorem down_gen {n h : ℕ} (le : n ≤ h) : down le (genL h) = genL n := by
  unfold down readHom genL; exact AdjoinRoot.lift_root _
theorem readAt_gen {n : ℕ} (p : 1 ≤ n) (y : Lam n) : readAt gen y = redL p y := by
  conv_rhs => rw [← readAt_self y, readAt, along_map, redL_gen]
  rfl
theorem red_down {n h : ℕ} (p : 1 ≤ n) (le : n ≤ h) (y : Lam h) : redL p (down le y) = redL (p.trans le) y := by
  rw [down_eq, ← readAt_gen (p.trans le), readAt, readAt, along_map, redL_gen]
theorem down_readAt {n h k : ℕ} (le : n ≤ h) (y : Lam k) : down le (readAt (genL h) y) = readAt (genL n) y := by
  rw [readAt, along_map, down_gen, readAt]
variable {m : ℕ} (hm : Degree m)
include hm
theorem down_zeta {n h : ℕ} (p : 1 ≤ n) (le : n ≤ h) : down le (zetaL m h) = zetaL m n :=
  eq_zetaL hm p (by rw [← modulusE_map, (zetaL_spec hm (p.trans le)).1, map_zero]) (by rw [red_down, (zetaL_spec hm _).2])
theorem readAt_point {n h : ℕ} (p : 1 ≤ n) (le : n ≤ h) (d : ℕ) (f : ℕ → ℕ) :
    readAt (genL n) (along (zetaL m h) d f) = along (zetaL m n) d f := by rw [← down_eq le, along_map, down_zeta hm p]
theorem readAt_low {h : ℕ} (p : 1 ≤ h) (d : ℕ) (f : ℕ → ℕ) : readAt gen (along (zetaL m h) d f) = along (zeta m) d f := by
  rw [readAt_gen p, along_map, (zetaL_spec hm p).2]
theorem map_pointsZ {n h : ℕ} (p : 1 ≤ n) (le : n ≤ h) (planes count : ℕ) (l : List U64) :
    (pointsZ m h planes count l).map (readAt (genL n)) = pointsZ m n planes count l := by
  simp only [pointsZ, List.map_map]
  exact List.map_congr_left fun i _ => readAt_point hm p le _ _
omit hm in
theorem ker_down {n h : ℕ} (le : n ≤ h) {y : Lam h} (e : down le y = 0) : (2 : Lam h) ^ n ∣ y := by
  rcases Nat.eq_zero_or_pos n with rfl | p
  · simp
  rw [down_eq] at e
  have := along_inj (monic_L n) (degree_L p) (a := ((coordsL h y)[·]!)) (b := fun _ => 0) (e.trans (by simp [along]))
  rw [← readAt_self y, readAt, along]
  refine dvd_sum fun i hi => Dvd.dvd.mul_right ?_ _
  exact_mod_cast Nat.cast_dvd_cast (α := Lam h) (Nat.dvd_of_mod_eq_zero (by simpa using this i (mem_range.1 hi)))
omit hm in
/-- Times 2^(w - n), an element counts modulo 2^n alone. -/
theorem scaled_eq {n w : ℕ} (le : n ≤ w) {a b : Lam w} (e : down le a = down le b) : 2 ^ (w - n) * a = 2 ^ (w - n) * b := by
  obtain ⟨t, ht⟩ := ker_down le (y := a - b) (by rw [map_sub, e, sub_self])
  rw [← sub_eq_zero, ← mul_sub, ht, ← mul_assoc, ← pow_add, two_pow_L (by omega), zero_mul]
/-- A point that is held in h bits, read in w bits, agrees modulo 2^n with its words. -/
theorem down_lift {n h w : ℕ} (p : 1 ≤ n) (le : n ≤ h) (le' : n ≤ w) (d : ℕ) (f : ℕ → ℕ) :
    down le' (readAt (genL w) (along (zetaL m h) d f)) = down le' (along (zetaL m w) d f) := by
  rw [down_readAt, readAt_point hm p le, along_map, down_zeta hm p]
theorem coordsZ_intoL {n : ℕ} (p : 1 ≤ n) (y : GR m n) : coordsZ m n (intoL m n y) = coordsG m n y := by
  have s := coordsOn_spec (monic_G hm n) (degree_G hm p) y
  have t := Classical.epsilon_spec (p := fun l : List ℕ => l.length = m ∧ (∀ x ∈ l, x < 2 ^ n) ∧ along (zetaL m n) m (l[·]!) = intoL m n y)
    ⟨_, s.1, s.2.1, rfl⟩
  refine list_inj (monic_G hm n) (degree_G hm p) t.1 s.1 t.2.1 s.2.1 (embedL_inj hm p ?_)
  exact (embedL_along hm p _).trans (t.2.2.trans (embedL_along hm p _).symm)
theorem coordsZ_along {n : ℕ} (p : 1 ≤ n) (f : ℕ → ℕ) {i : ℕ} (hi : i < m) : (coordsZ m n (along (zetaL m n) m f))[i]! = f i % 2 ^ n := by
  rw [← intoL_along hm p, coordsZ_intoL hm p]; exact coordsOn_get (monic_G hm n) (degree_G hm p) f hi
theorem degree_pos : 0 < m := by rcases hm with rfl | rfl | rfl <;> norm_num
theorem prZ_along {n : ℕ} (p : 1 ≤ n) (f : ℕ → ℕ) : prZ m n (along (zetaL m n) m f) = f 0 % 2 ^ n := coordsZ_along hm p f (degree_pos hm)
theorem prZ_cast {n : ℕ} (p : 1 ≤ n) (c : ℕ) : prZ m n (c : Lam n) = c % 2 ^ n := by
  rw [← along_const (zetaL m n) (degree_pos hm), prZ_along hm p]; simp
/-- Points fix their words modulo 2^n. -/
theorem alongZ_inj {n : ℕ} (p : 1 ≤ n) {f g : ℕ → ℕ} (e : along (zetaL m n) m f = along (zetaL m n) m g) {i : ℕ} (hi : i < m) :
    f i % 2 ^ n = g i % 2 ^ n := by rw [← coordsZ_along hm p f hi, e, coordsZ_along hm p g hi]
theorem embedL_digits {n : ℕ} (p : 1 ≤ n) (a : ℕ) : embedL hm p (inG m n a) = digits (zetaL m n) a := by rw [inG, digits_map, embedL_gen]
theorem unit_digitsZ {n a b : ℕ} (p : 1 ≤ n) (ha : a < 2 ^ m) (hb : b < 2 ^ m) (ne : a ≠ b) :
    IsUnit (digits (zetaL m n) a - digits (zetaL m n) b) := by
  rw [← embedL_digits hm p, ← embedL_digits hm p, ← map_sub]; exact (unit_inG hm ha hb ne).map _

omit hm in
theorem images_holds : Images := fun m n hm p =>
  ⟨fun j _ => by rw [← embedL_eq hm p, pointG, embedL_digits, pointZ], coordsZ_intoL hm p,
    fun t s e => by
      subst e
      rw [← embedL_eq hm p, slotG, slotZ]
      split
      exacts [map_zero _, embedL_digits hm p _],
    fun a => intoL_along hm p _, fun count l => by
      simp only [pointsG, pointsZ, List.map_map]
      exact List.map_congr_left fun i _ => intoL_along hm p _,
    fun y => (over_iff p _ _).2 (readAt_gen p y).symm,
    fun h le => ⟨by rw [← down_eq le, down_zeta hm p], down le, down_eq le⟩⟩

end Refine.SeedEngine.Proof
