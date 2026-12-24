import Encoding
/-! The step of Theorem 2 from a clash to a short vector. A linked view comes with an opening, and the vector
that the opening and the true list name solves Module-SIS for the page's ring, layout and bounds. -/
open Polynomial Finset
namespace InheritedNames.ShortOpenings
open Encoding (q enc fl window)
open NameInheritance

/-- The modulus polynomial of the page's ring. -/
noncomputable abbrev f : (ZMod q)[X] := X ^ 162 + X ^ 81 + 1
/-- The ring R_q. -/
abbrev Rq := AdjoinRoot f
noncomputable abbrev x : Rq := AdjoinRoot.root f

/-- A view: positions of 81 cells modulo q. -/
abbrev View := ℕ → Fin 81 → ZMod q
/-- A row over the integers: entry m holds the coefficients of X^m and X^(m+81). -/
abbrev Row := Fin 81 → ℤ × ℤ
/-- A column over the integers. -/
abbrev Col := Fin 2048 → Row
/-- A difference of challenges: entry (i, b) is the coefficient of X^(i+81b). -/
abbrev Diff := Fin 81 × Fin 2 → ℤ

/-- The element of R_q with two given half rows. -/
noncomputable def row (lo hi : Fin 81 → ZMod q) : Rq :=
  ∑ m : Fin 81, (AdjoinRoot.of f (lo m) * x ^ (m : ℕ) + AdjoinRoot.of f (hi m) * x ^ ((m : ℕ) + 81))
/-- Column k of a view: row j holds the positions 4j+2k and 4j+2k+1. -/
noncomputable def col (k : Fin 2) (v : View) (j : Fin 2048) : Rq :=
  row (v (4 * j + 2 * k)) (v (4 * j + 2 * k + 1))
/-- An integer row, read in R_q. -/
noncomputable def lift (p : Row) : Rq := row (fun m => ((p m).1 : ZMod q)) fun m => ((p m).2 : ZMod q)
/-- A difference, read in R_q. -/
noncomputable def liftD (c : Diff) : Rq := ∑ t, (c t : Rq) * x ^ ((t.1 : ℕ) + 81 * (t.2 : ℕ))

lemma row_add (a b a' b' : Fin 81 → ZMod q) : row (a + a') (b + b') = row a b + row a' b' := by
  simp only [row, Pi.add_apply, map_add, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by ring
lemma row_sub (a b a' b' : Fin 81 → ZMod q) : row (a - a') (b - b') = row a b - row a' b' := by
  simp only [row, Pi.sub_apply, map_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

lemma col_add (k : Fin 2) (v w : View) : col k (v + w) = col k v + col k w := by
  funext j; simp only [col, Pi.add_apply, row_add]
lemma col_sub (k : Fin 2) (v w : View) (j) : col k (v - w) j = col k v j - col k w j := by
  simp only [col, Pi.sub_apply, row_sub]

/-- The commitment to the two columns of a view under a matrix of five rows. -/
noncomputable def commit (A : Matrix (Fin 5) (Fin 2048) Rq) : View →+ (Fin 2 → Fin 5 → Rq) :=
  AddMonoidHom.mk' (fun v k => A.mulVec (col k v)) fun v w => funext fun k => by
    simp only [Pi.add_apply, col_add, Matrix.mulVec_add]

/-- Multiplication by X^81 on a pair of coefficients, from X^162 = -X^81 - 1. -/
def om (a : ℤ × ℤ) : ℤ × ℤ := (-a.2, a.1 - a.2)
/-- 1 if the product of X^i with the entry that lands at m passes X^81. -/
def carry (i m : Fin 81) : ℕ := if i ≤ m then 0 else 1
/-- The product of a difference and a row in ℤ[X]/(X^162+X^81+1). -/
def mul (c : Diff) (p : Row) : Row := fun m => ∑ t, c t • om^[carry t.1 m + t.2] (p (m - t.1))

/-- The cells of an element's encoding, as integers. -/
def cellZ (y : Fin (2^256)) (c : ℕ) : ℤ :=
  if c = 80 then 1
  else if c % 5 = 4 then ((window y (c / 5) / 4096 : ℕ) : ℤ) - 8
  else ((window y (c / 5) / 8 ^ (c % 5) % 8 : ℕ) : ℤ) - 4
/-- Cell m of position t of a list's encoding. -/
def posZ (l : List (Fin (2^256))) (t : ℕ) (m : Fin 81) : ℤ := (l[t]?.map (cellZ · m)).getD 0
/-- Column k of a list's encoding. -/
def colZ (k : Fin 2) (l : List (Fin (2^256))) : Col := fun j m =>
  (posZ l (4 * j + 2 * k) m, posZ l (4 * j + 2 * k + 1) m)

/-- For each of the two columns, a vector and a difference of challenges. -/
structure Opening where
  z : Fin 2 → Col
  c : Fin 2 → Diff

/-- The opening has cells of size at most 1023 and unit differences of 1-norm at most 64, and v is its view. -/
def Opens (o : Opening) (v : View) : Prop := ∀ k,
  (∀ j m, |(o.z k j m).1| ≤ 1023 ∧ |(o.z k j m).2| ≤ 1023) ∧ ∑ t, |o.c k t| ≤ 64 ∧
    IsUnit (liftD (o.c k)) ∧ ∀ j, lift (o.z k j) = liftD (o.c k) * col k v j

/-- The vector z - c s that an opening and a list name in column k. -/
def gap (o : Opening) (l : List (Fin (2^256))) (k : Fin 2) : Col := fun j => o.z k j - mul (o.c k) (colZ k l j)

def sq (a : ℤ × ℤ) : ℤ := a.1 ^ 2 + a.2 ^ 2
/-- The square of the Euclidean norm. -/
def normSq (w : Col) : ℤ := ∑ j, ∑ m, sq (w j m)

/-- w is nonzero modulo q, lies in the kernel of A, and has Euclidean norm below 890000. -/
def Solves (A : Matrix (Fin 5) (Fin 2048) Rq) (w : Col) : Prop :=
  (fun j => lift (w j)) ≠ 0 ∧ A.mulVec (fun j => lift (w j)) = 0 ∧ normSq w < 890000 ^ 2

/-- 890000 is below 2^19.77. -/
theorem bound_lt : 890000 ^ 100 < 2 ^ 1977 := by decide +kernel

instance : Fact (1 < q) := ⟨by norm_num⟩
lemma monic : f.Monic := by unfold f; monicity!
lemma natDegree_f : f.natDegree = 162 := by unfold f; compute_degree!
lemma root_eq : x ^ 162 + x ^ 81 + 1 = 0 := by
  have := AdjoinRoot.mk_self (f := f)
  simpa only [map_add, map_pow, map_one, AdjoinRoot.mk_X] using this

lemma row_eq_zero {a b : Fin 81 → ZMod q} (h : row a b = 0) : a = 0 ∧ b = 0 := by
  set P : (ZMod q)[X] := ∑ m : Fin 81, (monomial (m : ℕ) (a m) + monomial ((m : ℕ) + 81) (b m)) with hP
  have hm : AdjoinRoot.mk f P = 0 := by
    rw [← h, hP, map_sum]
    exact sum_congr rfl fun m _ => by simp [← C_mul_X_pow_eq_monomial]
  have h0 : P = 0 := by
    by_contra hne
    refine AdjoinRoot.mk_ne_zero_of_natDegree_lt monic hne ?_ hm
    rw [natDegree_f]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 161) fun m _ => ?_) (by norm_num)
    have := m.isLt
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_monomial_le _).trans (by omega))
      ((natDegree_monomial_le _).trans (by omega)))
  have co : ∀ n, ∑ m : Fin 81, ((if (m : ℕ) = n then a m else 0) + if (m : ℕ) + 81 = n then b m else 0) = 0 := by
    intro n
    have := congrArg (coeff · n) h0
    simpa only [hP, finset_sum_coeff, coeff_add, coeff_monomial, coeff_zero] using this
  refine ⟨funext fun m => ?_, funext fun m => ?_⟩
  · have := co m
    rw [sum_eq_single m (fun m' _ hne => by
      rw [if_neg fun e => hne (Fin.ext e), if_neg (by have := m.isLt; omega), add_zero]) (by simp)] at this
    simpa using this
  · have := co (m + 81)
    rw [sum_eq_single m (fun m' _ hne => by
      rw [if_neg (by have := m'.isLt; omega), if_neg fun e => hne (Fin.ext (by omega)), add_zero]) (by simp)] at this
    simpa using this

/-- A view of at most 8192 positions is fixed by its two columns. -/
lemma eq_zero_of_col {v : View} (hf : Fits 8192 v) (h : ∀ k, col k v = 0) : v = 0 := by
  funext t
  by_cases ht : 8192 ≤ t
  · exact hf t ht
  have := row_eq_zero (congrFun (h ⟨t % 4 / 2, by omega⟩) ⟨t / 4, by omega⟩)
  dsimp only at this
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · rw [show 4 * (t / 4) + 2 * (t % 4 / 2) = t by omega] at this; exact this.1
  · rw [show 4 * (t / 4) + 2 * (t % 4 / 2) + 1 = t by omega] at this; exact this.2

/-- A pair of coefficients, read in R_q. -/
noncomputable def pair : ℤ × ℤ →+ Rq :=
  AddMonoidHom.mk' (fun a => (a.1 : Rq) + (a.2 : Rq) * x ^ 81) fun a b => by simp; ring
lemma pair_om (a : ℤ × ℤ) : pair (om a) = x ^ 81 * pair a := by
  simp only [pair, om, AddMonoidHom.mk'_apply, Int.cast_neg, Int.cast_sub]
  linear_combination (-(a.2 : Rq)) * root_eq
lemma pair_iter (e : ℕ) (a : ℤ × ℤ) : pair (om^[e] a) = x ^ (81 * e) * pair a := by
  induction e with
  | zero => simp
  | succ e ih => rw [Function.iterate_succ_apply', pair_om, ih]; ring
lemma lift_eq (p : Row) : lift p = ∑ m : Fin 81, x ^ (m : ℕ) * pair (p m) := by
  unfold lift row
  refine sum_congr rfl fun m _ => ?_
  simp only [pair, AddMonoidHom.mk'_apply, map_intCast]; ring
lemma lift_sub (p p' : Row) : lift (p - p') = lift p - lift p' := by
  simp only [lift_eq, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]
lemma carry_add (i j : Fin 81) : ((j + i : Fin 81) : ℕ) + 81 * carry i (j + i) = i + j := by
  have := i.isLt; have := j.isLt
  unfold carry
  simp only [Fin.le_def, Fin.val_add]
  split_ifs <;> omega

/-- The integer product is the product of the ring. -/
theorem lift_mul (c : Diff) (p : Row) : lift (mul c p) = liftD c * lift p := by
  simp only [lift_eq, liftD, mul, map_sum, map_zsmul, pair_iter, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin 81)))]
  refine sum_congr rfl fun t _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight t.1)]
  refine sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, zsmul_eq_mul]
  have e : x ^ ((j + t.1 : Fin 81) : ℕ) * x ^ (81 * (carry t.1 (j + t.1) + t.2))
      = x ^ ((t.1 : ℕ) + 81 * (t.2 : ℕ)) * x ^ (j : ℕ) := by
    rw [← pow_add, ← pow_add]
    exact congrArg (x ^ ·) (by have := carry_add t.1 j; omega)
  linear_combination ((c t : Rq) * pair (p j)) * e

lemma posZ_cast (l : List (Fin (2^256))) (t : ℕ) : (fun m => (posZ l t m : ZMod q)) = vw enc l t := by
  funext m
  rw [vw_def, posZ]
  cases l[t]? with
  | none => simp
  | some y =>
    simp only [Option.map_some, Option.getD_some, enc, Encoding.cell, cellZ]
    split_ifs <;> simp only [Int.cast_one, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
lemma lift_colZ (k : Fin 2) (l : List (Fin (2^256))) (j : Fin 2048) : lift (colZ k l j) = col k (vw enc l) j := by
  simp only [lift, colZ, col, posZ_cast]

/-- The largest size of each cell. -/
def cap (c : ℕ) : ℤ := if c = 80 then 1 else if c % 5 = 4 then 8 else 4
lemma posZ_abs (l : List (Fin (2^256))) (t : ℕ) (m : Fin 81) : |posZ l t m| ≤ cap m := by
  unfold posZ cap
  cases l[t]? with
  | none => simp only [Option.map_none, Option.getD_none, abs_zero]; split_ifs <;> norm_num
  | some y =>
    simp only [Option.map_some, Option.getD_some, cellZ]
    have h : window y (m / 5) < 65536 := Nat.mod_lt _ (by norm_num)
    generalize window y (m / 5) = w at h
    generalize w / 8 ^ ((m : ℕ) % 5) = u
    split_ifs
    · norm_num
    · rw [abs_le]; omega
    · rw [abs_le]; omega
lemma posZ_sq (l : List (Fin (2^256))) (t : ℕ) : ∑ m, posZ l t m ^ 2 ≤ 2049 :=
  (sum_le_sum fun m _ => sq_le_sq' (abs_le.1 (posZ_abs l t m)).1 (abs_le.1 (posZ_abs l t m)).2).trans
    (by decide +kernel)

lemma sq_nonneg' (a : ℤ × ℤ) : 0 ≤ sq a := by unfold sq; positivity
lemma sq_om (e : ℕ) (he : e ≤ 2) (a : ℤ × ℤ) : 8 * sq (om^[e] a) ≤ 21 * sq a := by
  obtain ⟨a, b⟩ := a
  interval_cases e <;> simp only [sq, om, Function.iterate_succ, Function.iterate_zero, Function.comp, id]
  · nlinarith [sq_nonneg a, sq_nonneg b]
  · nlinarith [sq_nonneg (8 * a + 5 * b), sq_nonneg a]
  · nlinarith [sq_nonneg (5 * a + 8 * b), sq_nonneg b]
lemma sq_sum {ι : Type*} [Fintype ι] (c : ι → ℤ) (y : ι → ℤ × ℤ) :
    sq (∑ i, c i • y i) ≤ (∑ i, |c i|) * ∑ i, |c i| * sq (y i) := by
  have h : ∀ u : ι → ℤ, (∑ i, c i * u i) ^ 2 ≤ (∑ i, |c i|) * ∑ i, |c i| * u i ^ 2 := fun u =>
    sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun _ _ => abs_nonneg _) (fun _ _ => by positivity)
      fun i _ => by rw [← mul_assoc, abs_mul_abs_self]; ring
  have h1 := h fun i => (y i).1
  have h2 := h fun i => (y i).2
  simp only [sq, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, sum_add_distrib]
  exact add_le_add h1 h2

/-- A product grows the norm by at most the square root of 21/8 times the 1-norm of the difference. -/
theorem mul_sq (c : Diff) (p : Row) :
    8 * ∑ m, sq (mul c p m) ≤ 21 * (∑ t, |c t|) ^ 2 * ∑ m, sq (p m) := by
  have h0 : 0 ≤ ∑ t, |c t| := sum_nonneg fun _ _ => abs_nonneg _
  calc 8 * ∑ m, sq (mul c p m)
      ≤ 8 * ∑ m, (∑ t, |c t|) * ∑ t, |c t| * sq (om^[carry t.1 m + t.2] (p (m - t.1))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => sq_sum _ _) (by norm_num)
    _ = (∑ t, |c t|) * ∑ t, |c t| * ∑ m, 8 * sq (om^[carry t.1 m + t.2] (p (m - t.1))) := by
        rw [← mul_sum, sum_comm, mul_left_comm, mul_sum (s := univ) (a := 8)]
        refine congrArg _ (sum_congr rfl fun t _ => ?_)
        rw [← mul_sum, ← mul_sum, mul_left_comm]
    _ ≤ (∑ t, |c t|) * ∑ t, |c t| * (21 * ∑ m, sq (p m)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h0
        rw [← Equiv.sum_comp (Equiv.subRight t.1) fun m => sq (p m), mul_sum]
        refine sum_le_sum fun m _ => sq_om _ ?_ _
        have := t.2.isLt
        unfold carry; split_ifs <;> omega
    _ = _ := by rw [← sum_mul]; ring

theorem gap_short {o : Opening} {v : View} (h : Opens o v) (l : List (Fin (2^256))) (k : Fin 2) :
    normSq (gap o l k) < 890000 ^ 2 := by
  obtain ⟨hz, hc, -⟩ := h k
  have h0 : 0 ≤ ∑ t, |o.c k t| := sum_nonneg fun _ _ => abs_nonneg _
  have hr : ∀ j, 16 * ∑ m, sq (gap o l k j m) ≤ 24 * (81 * (2 * 1023 ^ 2)) + 6 * (21 * 64 ^ 2 * (2 * 2049)) := by
    intro j
    have a : ∑ m, sq (o.z k j m) ≤ 81 * (2 * 1023 ^ 2) := by
      refine (sum_le_card_nsmul _ _ (2 * 1023 ^ 2) fun m _ => ?_).trans (by simp)
      obtain ⟨h1, h2⟩ := hz j m
      have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
      unfold sq; omega
    have s : ∑ m, sq (colZ k l j m) ≤ 2 * 2049 := by
      simp only [sq, colZ, sum_add_distrib]
      have := posZ_sq l (4 * j + 2 * k); have := posZ_sq l (4 * j + 2 * k + 1); omega
    have b := (mul_sq (o.c k) (colZ k l j)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 hc 2) (by norm_num)) s (sum_nonneg fun _ _ => sq_nonneg' _) (by norm_num))
    have d : 2 * ∑ m, sq (gap o l k j m)
        ≤ 3 * ∑ m, sq (o.z k j m) + 6 * ∑ m, sq (mul (o.c k) (colZ k l j) m) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun m _ => ?_
      simp only [gap, sq, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg ((o.z k j m).1 + 2 * (mul (o.c k) (colZ k l j) m).1),
        sq_nonneg ((o.z k j m).2 + 2 * (mul (o.c k) (colZ k l j) m).2)]
    linarith
  have := sum_le_card_nsmul univ _ _ fun j _ => hr j
  rw [← mul_sum, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  unfold normSq
  push_cast at this
  linarith

lemma commit_apply {A : Matrix (Fin 5) (Fin 2048) Rq} {v : View} (h : commit A v = 0) (k : Fin 2) :
    A.mulVec (col k v) = 0 := by
  have := congrFun h k
  simpa only [commit, AddMonoidHom.mk'_apply, Pi.zero_apply] using this

/-- A clash of an opened view with a list makes the vector that they name, in one of the columns, a solution. -/
theorem clash_short {A : Matrix (Fin 5) (Fin 2048) Rq} {o : Opening} {v : View} {l : List (Fin (2^256))}
    (h : Opens o v) (hc : Clash enc 8192 (commit A) v l) : ∃ k, Solves A (gap o l k) := by
  obtain ⟨hf, hl, hne, hA⟩ := hc
  have fit : Fits 8192 (v - vw enc l) := fun i hi => by
    rw [Pi.sub_apply, hf i hi, vw_def, List.getElem?_eq_none (hl.trans hi)]; simp
  obtain ⟨k, hk⟩ := not_forall.1 fun hh => hne (eq_zero_of_col fit hh)
  have e : (fun j => lift (gap o l k j)) = liftD (o.c k) • col k (v - vw enc l) := funext fun j => by
    rw [gap, lift_sub, lift_mul, lift_colZ, (h k).2.2.2 j, ← mul_sub, Pi.smul_apply, smul_eq_mul, col_sub]
  refine ⟨k, ?_, ?_, gap_short h l k⟩
  · rw [e]; exact fun z => hk ((h k).2.2.1.smul_eq_zero.1 z)
  · rw [e, Matrix.mulVec_smul, commit_apply hA k, smul_zero]

/-- The opening of an exact view: the encoding itself, with difference 1. -/
def exact (l : List (Fin (2^256))) : Opening := ⟨fun k => colZ k l, fun _ t => if t = 0 then 1 else 0⟩

theorem exact_opens (l : List (Fin (2^256))) : Opens (exact l) (vw enc l) := fun k => by
  have one : liftD ((exact l).c k) = 1 := by
    rw [liftD, sum_eq_single 0 (fun t _ ht => by simp [exact, ht]) (by simp)]; simp [exact]
  have c : ∀ t m, |posZ l t m| ≤ 1023 := fun t m =>
    (posZ_abs l t m).trans (by unfold cap; split_ifs <;> norm_num)
  refine ⟨fun j m => ⟨c _ _, c _ _⟩, ?_, one ▸ isUnit_one, fun j => by rw [one, one_mul]; exact lift_colZ k l j⟩
  rw [sum_eq_single 0 (fun t _ ht => by simp [exact, ht]) (by simp)]; simp [exact]

/-- The links of a run, each with an opening. -/
abbrev Links := List (Opening × View × List (Fin (2^256)))

/-- If every linked view has an opening, then every record of the run is true, or a link names a solution. -/
theorem inherit_short {A : Matrix (Fin 5) (Fin 2048) Rq} (links : Links)
    (ho : ∀ p ∈ links, Opens p.1 p.2.1) {r}
    (h : Acc enc 8192 (commit A) (Linked (links.map (·.2))) fl 1 r) :
    Inv enc 8192 (commit A) r ∨ ∃ p ∈ links, ∃ k, Solves A (gap p.1 p.2.2 k) := by
  refine (Encoding.inherit_page _ h).imp_right fun ⟨p, hp, hc⟩ => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
  exact ⟨u, hu, clash_short (ho u hu) hc⟩

/-- Names are equal exactly for equal contents, or the two lists name a solution, or a link does. -/
theorem names_short {A : Matrix (Fin 5) (Fin 2048) Rq} (links : Links)
    (ho : ∀ p ∈ links, Opens p.1 p.2.1) {ty s s' m m' c c' t t'}
    (a : Acc enc 8192 (commit A) (Linked (links.map (·.2))) fl 1 (.name ty s m c t))
    (b : Acc enc 8192 (commit A) (Linked (links.map (·.2))) fl 1 (.name ty s' m' c' t')) :
    ((m = m' ∧ c = c') ↔ (if ty = .seq then t = t' else t.Perm t')) ∨
      (∃ k, Solves A (gap (exact (canon ty t)) (canon ty t') k)) ∨
      ∃ p ∈ links, ∃ k, Solves A (gap p.1 p.2.2 k) := by
  refine (names_or_clash Encoding.enc_injective Encoding.one_ne Encoding.fl_enc _ a b).imp_right
    (Or.imp (clash_short (exact_opens _)) fun ⟨p, hp, hc⟩ => ?_)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
  exact ⟨u, hu, clash_short (ho u hu) hc⟩

/-- The merge of two named sorted lists is accepted with honest links, which have openings and name no solution. -/
theorem union_opened (A : Matrix (Fin 5) (Fin 2048) Rq) {a b l : List (Fin (2^256))} (ha : a.Pairwise (· ≤ ·))
    (hb : b.Pairwise (· ≤ ·)) (hl : l.Pairwise (· ≤ ·)) (p : l.Perm (a ++ b)) (hn : l.length ≤ 8192) :
    let links : Links := [(exact a, vw enc a, a), (exact b, vw enc b, b)]
    (∀ p ∈ links, Opens p.1 p.2.1) ∧ (¬ ∃ p ∈ links, ∃ k, Solves A (gap p.1 p.2.2 k)) ∧
      Acc enc 8192 (commit A) (Linked (links.map (·.2))) fl 1
        (.slot .srt false (a.length + b.length) (vw enc l) (a ++ b)) := by
  have no : ∀ l k, ¬ Solves A (gap (exact l) l k) := fun l k h => h.1 (funext fun j => by
    rw [gap, lift_sub, lift_mul, lift_colZ, (exact_opens l k).2.2.2 j, sub_self, Pi.zero_apply])
  obtain ⟨-, σ, h1, h2, h3, h4⟩ := union_honest (A := commit A) (fl := fl) (one := 1) Encoding.enc_injective
    (fun y h => Encoding.one_ne (by rw [← Encoding.fl_enc y, h, map_zero])) ha hb hl p hn false (by simp)
  refine ⟨?_, ?_, .unionSrt σ false h1 h2 h3 h4⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨exact_opens a, exact_opens b⟩
  · rintro ⟨u, hu, k, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact no _ _ h

/-- A view whose only nonzero cell is 2^20 has no opening. -/
theorem no_opening (o : Opening) : ¬ Opens o fun t m => if t = 0 ∧ m = 0 then 2 ^ 20 else 0 := fun h => by
  obtain ⟨hz, hc, hu, he⟩ := h 0
  have e := he 0
  have r : col 0 (fun t m => if t = 0 ∧ m = 0 then 2 ^ 20 else 0) 0 = ((2 ^ 20 : ℤ) : Rq) := by
    rw [col, row, sum_eq_single 0 (fun m _ hm => by simp [hm]) (by simp)]
    simp [map_ofNat]
    norm_num
  have d : liftD (o.c 0) * ((2 ^ 20 : ℤ) : Rq) = lift fun m => (o.c 0 (m, 0) * 2 ^ 20, o.c 0 (m, 1) * 2 ^ 20) := by
    rw [lift_eq, liftD, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    simp only [Fin.sum_univ_two, pair, AddMonoidHom.mk'_apply, Int.cast_mul, Fin.val_zero, Fin.val_one]
    ring
  rw [r, d, ← sub_eq_zero, lift, lift, ← row_sub] at e
  obtain ⟨e1, e2⟩ := row_eq_zero e
  have key : ∀ z c : ℤ, |z| ≤ 1023 → |c| ≤ 64 → (z : ZMod q) - ((c * 2 ^ 20 : ℤ) : ZMod q) = 0 → c = 0 := by
    intro z c h1 h2 h3
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    obtain ⟨u, hu⟩ := h3
    rw [abs_le] at h1 h2
    norm_num at hu
    have : u = 0 := by omega
    omega
  have le : ∀ t, |o.c 0 t| ≤ 64 := fun t =>
    (single_le_sum (f := fun t => |o.c 0 t|) (fun _ _ => abs_nonneg _) (mem_univ t)).trans hc
  have z : liftD (o.c 0) = 0 := sum_eq_zero fun t _ => by
    obtain ⟨m, b⟩ := t
    have : o.c 0 (m, b) = 0 := by
      fin_cases b
      · exact key _ _ (hz 0 m).1 (le _) (congrFun e1 m)
      · exact key _ _ (hz 0 m).2 (le _) (congrFun e2 m)
    simp [this]
  rw [z, isUnit_zero_iff] at hu
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt monic one_ne_zero (by rw [natDegree_f, natDegree_one]; norm_num)
    ((map_one _).trans hu.symm)

/-- Every matrix has two lists of 300 elements with one commitment, so that a link whose view has an opening
derives a false fact. -/
theorem link_false (A : Matrix (Fin 5) (Fin 2048) Rq) : ∃ (l l' : List (Fin (2^256))) (y : Fin (2^256)),
    l.length = 300 ∧ l'.length = 300 ∧ commit A (vw enc l') = commit A (vw enc l) ∧ Opens (exact l') (vw enc l') ∧
    Acc enc 8192 (commit A) (Linked (([(exact l', vw enc l', l)] : Links).map (·.2))) fl 1 (.fact (y ∈ l)) ∧ y ∉ l := by
  let b := (AdjoinRoot.powerBasis' monic).basis
  haveI : Finite Rq := Finite.of_equiv _ b.equivFun.toEquiv.symm
  have c : Nat.card Rq = q ^ 162 := by
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin,
      AdjoinRoot.powerBasis'_dim, natDegree_f]
  have le : 300 * 2 ^ 200 ≤ 2 ^ 256 := by norm_num
  have big : ∀ a b : ℕ, a ≤ b ^ 36 → 1 < b → ((a ^ 162) ^ 5) ^ 2 < (b ^ 200) ^ 300 := fun a b h hb => by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    refine (Nat.pow_le_pow_left h _).trans_lt ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right hb (by norm_num)
  obtain ⟨l, l', y, h, h', e, hy, hn⟩ := exists_collision (m := 300) (β := Fin (2 ^ 200))
    (fun l => commit A (vw enc l)) (Fin.castLE le ∘ finProdFinEquiv)
    ((Fin.castLE_injective le).comp finProdFinEquiv.injective) (by
      rw [Nat.card_fun, Nat.card_fun, c, Nat.card_fin, Nat.card_fin, Nat.card_fin]
      exact big q 2 (by norm_num) (by norm_num))
  exact ⟨l, l', y, h, h', e, exact_opens l', link_needs_binding (by omega) (by omega) e hy hn⟩

end InheritedNames.ShortOpenings
#print axioms InheritedNames.ShortOpenings.bound_lt
#print axioms InheritedNames.ShortOpenings.lift_mul
#print axioms InheritedNames.ShortOpenings.clash_short
#print axioms InheritedNames.ShortOpenings.exact_opens
#print axioms InheritedNames.ShortOpenings.inherit_short
#print axioms InheritedNames.ShortOpenings.names_short
#print axioms InheritedNames.ShortOpenings.union_opened
#print axioms InheritedNames.ShortOpenings.no_opening
#print axioms InheritedNames.ShortOpenings.link_false
