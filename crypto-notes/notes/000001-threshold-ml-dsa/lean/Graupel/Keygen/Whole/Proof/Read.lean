import Graupel.Keygen.Whole.Proof.Groups
import Graupel.Proof.RowsCycle
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoRowsLock
/-! # Key generation: reading the coefficients of a group's rows -/
noncomputable section
namespace Graupel.Keygen.Whole.Read
open Classical Finset Function Common
open Graupel.Proof.Rows (elt_add elt_zero elt_smul elt_times elt_surjective cut_elt_iff)
open Graupel.Proof.Two.Rows (cut8_iff cut8_onto phases_held switch_kind)
open Graupel.Proof.Bind (red_add red_zero)

theorem small_modulus : Group.small.primes.prod = Q := by decide +kernel
attribute [local irreducible] rowsUnderSk rowsUnderOk group RingSk.element RingOk.element

theorem mem_sk (i : Fin rowsUnderSk.length) : rowsUnderSk[i] ∈ allRows :=
  List.mem_of_mem_filter (show _ ∈ allRows.filter _ by unfold rowsUnderSk at *; exact List.getElem_mem i.2)
theorem lock_add (v w : Coefficients) : LockRing.element (v + w) = LockRing.element v + LockRing.element w := by
  rw [LockRing.element, Proof.Bind.elt_add, map_add]; rfl
theorem lock_zero : LockRing.element 0 = 0 := by rw [LockRing.element, Proof.Bind.elt_zero, map_zero]
theorem lock_smul (c : ℤ) (v : Coefficients) : LockRing.element (c • v) = c * LockRing.element v := by
  rw [LockRing.element, RingOk.element_smul, map_mul, map_intCast]; rfl
theorem cut_onto (M : ℕ) : Surjective (RingSk.reduce M ∘ RingSk.element) := Ideal.Quotient.mk_surjective.comp elt_surjective

/-! ## Reading -/
/-- The rows of a group within y, times tp on a seed row, have the coefficients v. -/
def Holds (y : Halves) : Group → Parts → Prop
  | .sk i, v => (if (Group.sk i).Seed then RingSk.reduce _ Proof.Rows.tp else 1) * y.1 i = RingSk.reduce _ (RingSk.element v)
  | .ok i, v => y.2.1 i = RingSk.reduce _ (RingSk.element v)
  | .small, v => y.2.2.1 = ringElement (v 0) ∧ ∀ z, y.2.2.2.1 z = ringElement (v z.succ)
  | .lock j, v => ∀ a : Fin 4, y.2.2.2.2 ⟨4 * j + a, by omega⟩ = LockRing.element (v a)
variable (g : Group) (y y' : Halves)

theorem holds_read : Holds y g (g.read y) := by
  rcases g with i | i | _ | j
  · have back := rightInverse_invFun (cut_onto rowsUnderSk[i].Q) (y.1 i)
    simp only [Holds, Group.read]
    split_ifs
    · rw [elt_times, map_mul]; exact congrArg _ back.symm
    · rw [one_mul]; exact back.symm
  · exact (rightInverse_invFun (cut_onto rowsUnderOk[i].Q) (y.2.1 i)).symm
  · exact ⟨(rightInverse_invFun ringElement_surjective _).symm, fun z => (rightInverse_invFun ringElement_surjective _).symm⟩
  · exact fun a => (rightInverse_invFun cut8_onto _).symm
variable {g y y'} in
theorem Holds.iff {v v' : Parts} (h : Holds y g v) :
    Holds y g v' ↔ ∀ a k, v a k ≡ v' a k [ZMOD (g.primes.prod : ℕ)] := by
  rcases g with i | i | _ | j
  · exact (iff_of_eq (congrArg (· = _) h)).trans (cut_elt_iff ..)
  · exact (iff_of_eq (congrArg (· = _) h)).trans (cut_elt_iff ..)
  · simp only [Holds, h.1, h.2, ringElement_eq_iff, ZMod.intCast_eq_intCast_iff, small_modulus, Fin.forall_fin_succ (n := 3)]
  · exact forall_congr' fun a => by
      rw [h a, cut8_iff]; exact forall_congr' fun k => ZMod.intCast_eq_intCast_iff ..
/-- What a group reads is fixed modulo its primes. -/
theorem read_iff (v : Parts) : (∀ a k, g.read y a k ≡ v a k [ZMOD (g.primes.prod : ℕ)]) ↔ Holds y g v := (holds_read g y).iff.symm
variable {g y y'} in
theorem Holds.add {v v' : Parts} (h : Holds y g v) (h' : Holds y' g v') : Holds (y + y') g (v + v') := by
  rcases g with i | i | _ | j
  · exact (mul_add ..).trans ((congrArg₂ _ h h').trans (by rw [elt_add, map_add]))
  · exact (congrArg₂ (· + ·) h h').trans (by rw [elt_add, map_add])
  · exact ⟨(congrArg₂ (· + ·) h.1 h'.1).trans (red_add ..).symm, fun z => (congrArg₂ (· + ·) (h.2 z) (h'.2 z)).trans (red_add ..).symm⟩
  · exact fun a => (congrArg₂ (· + ·) (h a) (h' a)).trans (lock_add ..).symm

theorem read_add (a k) : g.read (y + y') a k ≡ g.read y a k + g.read y' a k [ZMOD (g.primes.prod : ℕ)] :=
  (read_iff g _ _).2 ((holds_read g y).add (holds_read g y')) a k
/-- What a group reads modulo its primes, as an additive map. -/
def readHom : Halves →+ Fin 4 → Fin 15360 → ZMod g.primes.prod :=
  .mk' (fun y a k => g.read y a k) fun y y' => funext fun a => funext fun k =>
    ((ZMod.intCast_eq_intCast_iff ..).2 (read_add g y y' a k)).trans (Int.cast_add ..)
theorem readHom_apply (a k) : readHom g y a k = g.read y a k := rfl
theorem read_zero (a k) : g.read 0 a k ≡ 0 [ZMOD (g.primes.prod : ℕ)] :=
  (ZMod.intCast_eq_intCast_iff ..).1 (by rw [← readHom_apply, map_zero, Int.cast_zero]; rfl)
theorem read_neg (a k) : g.read (-y) a k ≡ -g.read y a k [ZMOD (g.primes.prod : ℕ)] :=
  (ZMod.intCast_eq_intCast_iff ..).1 (by rw [← readHom_apply, map_neg, Int.cast_neg]; rfl)
theorem read_sub (a k) : g.read (y - y') a k ≡ g.read y a k - g.read y' a k [ZMOD (g.primes.prod : ℕ)] :=
  (ZMod.intCast_eq_intCast_iff ..).1 (by rw [← readHom_apply, map_sub, Int.cast_sub]; rfl)
theorem read_smul (c : ℤ) (a k) : g.read (c • y) a k ≡ c * g.read y a k [ZMOD (g.primes.prod : ℕ)] :=
  (ZMod.intCast_eq_intCast_iff ..).1 (by rw [← readHom_apply, map_zsmul, Int.cast_mul, ← zsmul_eq_mul]; rfl)
theorem read_sum {ι : Type} (s : Finset ι) (f : ι → Halves) (a k) :
    g.read (∑ i ∈ s, f i) a k ≡ ∑ i ∈ s, g.read (f i) a k [ZMOD (g.primes.prod : ℕ)] :=
  (ZMod.intCast_eq_intCast_iff ..).1 (by rw [← readHom_apply, map_sum, Int.cast_sum, Finset.sum_apply, Finset.sum_apply]; rfl)
variable {y y'} in
/-- The rows are fixed by what the groups read. -/
theorem eq_of_holds {e : Errors} (h : ∀ g, Holds y g (e g)) (h' : ∀ g, Holds y' g (e g)) : y = y' := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => (h (.ok i)).trans (h' (.ok i)).symm)
    (Prod.ext ((h .small).1.trans (h' .small).1.symm) (Prod.ext (funext fun z => ((h .small).2 z).trans ((h' .small).2 z).symm)
      (funext fun r => ?_))))
  · refine IsUnit.mul_left_cancel ?_ ((h (.sk i)).trans (h' (.sk i)).symm)
    split_ifs
    exacts [(phases_held _ (mem_sk i)).1, isUnit_one]
  · have := (h (.lock ⟨r / 4, by omega⟩) ⟨r % 4, by omega⟩).trans (h' (.lock ⟨r / 4, by omega⟩) ⟨r % 4, by omega⟩).symm
    simpa only [Nat.div_add_mod] using this
variable {y y'} in
theorem eq_of_read (h : ∀ (g : Group) a k, g.read y a k ≡ g.read y' a k [ZMOD (g.primes.prod : ℕ)]) : y = y' :=
  eq_of_holds (fun g => (read_iff g y _).1 (h g)) fun g => holds_read g y'

/-! ## The map φ and the errors are additive -/
theorem padded_add {n : ℕ} (v w : Fin n → ℤ) : padded (v + w) = padded v + padded w := by
  funext k; simp only [padded, Pi.add_apply]; split_ifs <;> simp
theorem keyRowSum_add (i : Fin 5) (s s' : Pair) : keyRowSum i (s + s') = keyRowSum i s + keyRowSum i s' := by
  have one (j k) : keyPolynomial (s + s') j k = keyPolynomial s j k + keyPolynomial s' j k := by
    unfold keyPolynomial
    generalize finProdFinEquiv (j, k) = n
    refine Fin.addCases (m := 5 * 256) (n := 6 * 256) (fun _ => ?_) (fun _ => ?_) n <;> simp
  funext a k
  simp only [keyRowSum, Pi.add_apply, ← sum_add_distrib, ← mul_add, polyConj, one]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring
theorem image_add (m : Automorphism) (v w : Parts) : RingSk.image m (v + w) = RingSk.image m v + RingSk.image m w := by
  simp only [RingSk.image, partsValue, Pi.add_apply, add_smul, sum_add_distrib]
theorem payload_add {r : Row} (h : r.kind ≠ .square) (x x' : SkSecret) (s s' : Pair) (γ γ' : Gamma) :
    r.payload (x + x') (s + s') (γ + γ') = r.payload x s γ + r.payload x' s' γ' := by
  have limb (p) : r.limb (x + x') (s + s') (γ + γ') p = r.limb x s γ p + r.limb x' s' γ' p := by
    unfold Row.limb
    cases e : r.kind
    · exact (h e).elim
    all_goals simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, elt_times, elt_add, image_add, keyRowSum_add, padded_add,
      Pi.single_add]; ring
  simp only [Row.payload, ← map_add, ← List.sum_map_add, ← mul_add, limb]
theorem gadgetRow_add (r : Row) (v w : Parts) : gadgetRow r (v + w) = gadgetRow r v + gadgetRow r w := by
  have := payload_add (r := { r with kind := .switch }) nofun (v, 0) (w, 0) 0 0 0 0
  simp only [Prod.mk_add_mk, add_zero] at this
  exact this
theorem lockInRows_add (D D' : LockSecret) : lockInRows (D + D') = lockInRows D + lockInRows D' := by
  funext i; simp only [lockInRows, Pi.add_apply]; split_ifs <;> simp
theorem lockOf_add (x x' : Place → ℤ) : lockOf (x + x') = lockOf x + lockOf x' := by
  funext j i; simp only [lockOf, Pi.add_apply]; split_ifs <;> simp
variable (T : Table)
theorem phi_add (x x' : Place → ℤ) (γ γ' : Gamma) (w w' : Fin 3 → Parts) :
    phi (x + x') T (γ + γ') (w + w') = phi x T γ w + phi x' T γ' w' := by
  have sk : skOf (x + x') = skOf x + skOf x' := rfl
  have ok : okOf (x + x') = okOf x + okOf x' := rfl
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext ?_ (Prod.ext (funext fun z => ?_) (funext fun r => ?_))))
  · show _ - _ * RingSk.reduce _ (RingSk.element (skOf (x + x'))) =
      _ - _ * RingSk.reduce _ (RingSk.element (skOf x)) + (_ - _ * RingSk.reduce _ (RingSk.element (skOf x')))
    rw [sk, elt_add, map_add, mul_add, ← add_sub_add_comm]
    congr 1
    split_ifs with h
    · exact gadgetRow_add _ (fun a k => x (.square a k)) fun a k => x' (.square a k)
    · exact payload_add h (skOf x, w) (skOf x', w') (pairOf x) (pairOf x') γ γ'
  · show rowsUnderOk[i].payload (skOf (x + x'), 0) ((pairOf (x + x')).1, 0) 0 + 0 + 0 - _ * RingSk.reduce _ (RingSk.ofOk (RingOk.element (okOf (x + x')))) =
      rowsUnderOk[i].payload (skOf x, 0) ((pairOf x).1, 0) 0 + 0 + 0 - _ * RingSk.reduce _ (RingSk.ofOk (RingOk.element (okOf x))) +
      (rowsUnderOk[i].payload (skOf x', 0) ((pairOf x').1, 0) 0 + 0 + 0 - _ * RingSk.reduce _ (RingSk.ofOk (RingOk.element (okOf x'))))
    have := payload_add (r := rowsUnderOk[i]) (by rw [switch_kind]; nofun) (skOf x, 0) (skOf x', 0) ((pairOf x).1, 0) ((pairOf x').1, 0) 0 0
    simp only [Prod.mk_add_mk, add_zero] at this
    rw [ok, Proof.Bind.elt_add, map_add, map_add, sk, show (pairOf (x + x')).1 = (pairOf x).1 + (pairOf x').1 from rfl, this]
    ring
  · show ringElement (padded ((pairOf x).1 + (pairOf x').1)) * _ + 0 + 0 - _ * ringElement (okOf x + okOf x') =
      ringElement (padded (pairOf x).1) * _ + 0 + 0 - _ * ringElement (okOf x) +
      (ringElement (padded (pairOf x').1) * _ + 0 + 0 - _ * ringElement (okOf x'))
    rw [padded_add, red_add, red_add]; ring
  · show 0 + 0 + 0 - _ * ringElement (okOf x + okOf x') = 0 + 0 + 0 - _ * ringElement (okOf x) + (0 + 0 + 0 - _ * ringElement (okOf x'))
    rw [red_add]; ring
  · show 0 + lockPart 0 (lockOf (x + x')) r + (if _ then LockRing.element ((fun k => x (.product _ k)) + fun k => x' (.product _ k)) * _ else 0) -
        _ * LockRing.element (okOf x + okOf x') =
      0 + lockPart 0 (lockOf x) r + (if _ then _ else 0) - _ * LockRing.element (okOf x) +
      (0 + lockPart 0 (lockOf x') r + (if _ then _ else 0) - _ * LockRing.element (okOf x'))
    simp only [lockPart, lockOf_add, Pi.add_apply, lockInRows_add, lock_add]
    split_ifs <;> ring
/-- The map φ as an additive map of the values, Γ and the seed values. -/
def phiHom : (Place → ℤ) × Gamma × (Fin 3 → Parts) →+ Halves :=
  .mk' (fun z => phi z.1 T z.2.1 z.2.2) fun _ _ => phi_add ..
theorem phi_zero : phi 0 T 0 0 = 0 := map_zero (phiHom T)
theorem phi_neg (x γ w) : phi (-x) T (-γ) (-w) = -phi x T γ w := map_neg (phiHom T) (x, γ, w)
theorem phi_sub (x x' γ γ' w w') : phi (x - x') T (γ - γ') (w - w') = phi x T γ w - phi x' T γ' w' :=
  map_sub (phiHom T) (x, γ, w) (x', γ', w')
theorem phi_smul (c : ℤ) (x γ w) : phi (c • x) T (c • γ) (c • w) = c • phi x T γ w := map_zsmul (phiHom T) c (x, γ, w)
theorem phi_sum {ι : Type} (s : Finset ι) (x : ι → Place → ℤ) (γ : ι → Gamma) (w : ι → Fin 3 → Parts) :
    phi (∑ i ∈ s, x i) T (∑ i ∈ s, γ i) (∑ i ∈ s, w i) = ∑ i ∈ s, phi (x i) T (γ i) (w i) := by
  have := map_sum (phiHom T) (fun i => (x i, γ i, w i)) s
  rwa [show ∑ i ∈ s, (x i, γ i, w i) = (∑ i ∈ s, x i, ∑ i ∈ s, γ i, ∑ i ∈ s, w i) by simp only [← prod_mk_sum]] at this
theorem phi_split (x γ w) : phi x T γ w = phi x T 0 0 + phi 0 T γ 0 + phi 0 T 0 w := by
  simp only [← phi_add, add_zero, zero_add]
/-- The map φ by its values on unit vectors. -/
theorem phi_units (x γ) : phi x T γ 0 = ∑ p, x p • phi (Pi.single p 1) T 0 0 + ∑ k, γ k • phi 0 T (Pi.single k 1) 0 := by
  simp only [← phi_smul, ← phi_sum, ← phi_add, smul_zero, sum_const_zero, add_zero, zero_add, ← pi_eq_sum_univ']

theorem rows_add (e e' : Errors) : (e + e').rows = e.rows + e'.rows := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (red_add ..) (Prod.ext (funext fun z => red_add ..)
    (funext fun r => lock_add ..))))
  · show (if _ then 0 else RingSk.reduce _ (RingSk.element (e _ + e' _))) = (if _ then 0 else _) + if _ then 0 else _
    split_ifs
    exacts [(add_zero _).symm, by rw [elt_add, map_add]]
  · exact (congrArg (RingSk.reduce _) (elt_add ..)).trans (map_add ..)
theorem seeds_add (e e' : Errors) : (e + e').seeds = e.seeds + e'.seeds := by
  funext b
  simp only [Errors.seeds, Pi.add_apply]
  cases group (51 + b)
  exacts [(add_zero _).symm, rfl]
/-- The rows and the seed values of errors as additive maps. -/
def rowsHom : Errors →+ Halves := .mk' Errors.rows rows_add
def seedsHom : Errors →+ Fin 3 → Parts := .mk' Errors.seeds seeds_add
theorem rows_zero : Errors.rows 0 = 0 := map_zero rowsHom
theorem seeds_zero : Errors.seeds 0 = 0 := map_zero seedsHom
theorem rows_sub (e e' : Errors) : (e - e').rows = e.rows - e'.rows := map_sub rowsHom e e'
theorem seeds_sub (e e' : Errors) : (e - e').seeds = e.seeds - e'.seeds := map_sub seedsHom e e'
theorem rows_smul (c : ℤ) (e : Errors) : (c • e).rows = c • e.rows := map_zsmul rowsHom c e
theorem seeds_smul (c : ℤ) (e : Errors) : (c • e).seeds = c • e.seeds := map_zsmul seedsHom c e
theorem rows_sum {ι : Type} (s : Finset ι) (e : ι → Errors) : (∑ i ∈ s, e i).rows = ∑ i ∈ s, (e i).rows := map_sum rowsHom e s
theorem seeds_sum {ι : Type} (s : Finset ι) (e : ι → Errors) : (∑ i ∈ s, e i).seeds = ∑ i ∈ s, (e i).seeds := map_sum seedsHom e s

/-! ## Errors are read back from their rows -/
theorem payload_unseeded {r : Row} (h : ¬ ∃ b, r.kind = .seed b) (w : Fin 3 → Parts) : r.payload (0, w) 0 0 = 0 := by
  have a (i) : keyRowSum i 0 = 0 := by simpa using keyRowSum_add i 0 0
  have b : padded (0 : Gamma) = 0 := by simpa using padded_add (0 : Gamma) 0
  have c (m) : RingSk.image m 0 = 0 := by simpa using image_add m 0 0
  unfold Row.payload Row.limb
  cases e : r.kind
  case seed b => exact (h ⟨b, e⟩).elim
  all_goals simp [elt_zero, elt_times, a, b, c]
theorem phi_ok (x γ w w') : (phi x T γ w).2 = (phi x T γ w').2 := by dsimp only [phi]
/-- The seed values enter the rows under sk alone. -/
theorem phi_seeds (w : Fin 3 → Parts) : phi 0 T 0 w = (fun i => rowsUnderSk[i].payload (0, w) 0 0, 0) := by
  refine Prod.ext (funext fun i => ?_) ((phi_ok T 0 0 w 0).trans (by rw [phi_zero]; rfl))
  show (if _ then gadgetRow _ 0 else rowsUnderSk[i].payload (0, w) 0 0) - _ * RingSk.reduce _ (RingSk.element 0) = _
  rw [elt_zero, map_zero, mul_zero, sub_zero]
  split_ifs with h
  · exact (payload_unseeded (r := { rowsUnderSk[i] with kind := .switch }) nofun 0).trans
      (payload_unseeded (fun ⟨_, e⟩ => nomatch h.symm.trans e) w).symm
  · rfl
theorem holds_rows (e : Errors) : Holds (phi 0 T 0 e.seeds + e.rows) g (e g) := by
  rw [phi_seeds]
  rcases g with i | i | _ | j
  · show _ * (rowsUnderSk[i].payload (0, e.seeds) 0 0 + if _ then 0 else _) = _
    split_ifs with h
    · obtain ⟨b, hb⟩ := (Groups.seed_sk i).1 h
      rw [add_zero, (((phases_held _ (mem_sk i)).2 ..).1 b hb).1]
      simp only [Errors.seeds, Groups.group_eq_some.2 ((Groups.kind_seed_iff i b).1 hb), Option.elim_some]
    · rw [payload_unseeded (mt (Groups.seed_sk i).2 h), zero_add, one_mul]
  · exact zero_add (e.rows.2.1 i)
  · exact ⟨zero_add e.rows.2.2.1, fun z => zero_add (e.rows.2.2.2.1 z)⟩
  · intro a
    refine (zero_add (e.rows.2.2.2.2 _)).trans (congrArg LockRing.element ?_)
    exact congrArg₂ (fun j a => e (.lock j) a) (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
/-- The groups read the errors from their rows. -/
theorem read_rows (e : Errors) (a k) : g.read (phi 0 T 0 e.seeds + e.rows) a k ≡ e g a k [ZMOD (g.primes.prod : ℕ)] :=
  (read_iff g _ _).2 (holds_rows g T e) a k
/-- Any rows are the rows of what the groups read. -/
theorem rows_read : phi 0 T 0 (Errors.seeds (Group.read y)) + Errors.rows (Group.read y) = y :=
  eq_of_read fun g => read_rows g T _
end Graupel.Keygen.Whole.Read
