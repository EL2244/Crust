import NistP.Protocol.SignTables
import NistP.Protocol.SchnorrBatch

/-!
# The three functions for batches

A model of a design, not of a text: `batchStart`, `batchAdd` and `batchFinish` on field elements, written by hand.
The state is one affine point for each of 390 or 521 columns. A call of `batchAdd`
merges equal keys, deals the points out to tables of signs (`NistP.Protocol.SignTables`) and adds one
entry to each column for each table of keys, and one for all tables of the points `R_j`, whose short weights
lie side by side. A round whose shared inverse does not exist makes the answer "undecided". The model
meets the specification of `NistP.Protocol.ApiMoreExec`, and the loop of the example scheme over groups of
signatures decides the batch equation or leaves it inconclusive. The status `infinity`, with code 1, is
"undecided".

The routines for sums, tables and Horner's rule are known by their contracts (`Routines`). Those on
words are modelled in `plainRoutines`, sums and tables in vector lanes in
`laneRoutines`; there, columns and groups of lanes that get nothing are left out, where the method multiplies by 1
and keeps the point. The method groups products differently and clamps counts, which is idle by
`allJobs_length` and `plan_ok`. Other forms of sums and of Horner's rule are not modelled
here. Points are decoded as the specification does, and the packing of signs and places into words is left out.
All results here are soundness, and routines that are always inconclusive meet the contracts;
`NistP.Protocol.BatchDecides` and `NistP.Protocol.BatchUndecided` say when and how often the answer is inconclusive.
-/
namespace NistP.Vartime
open Finset Api Curve
variable {C : Curve}

/-- The sums, the making of tables, and Horner's rule over the columns above the lowest, which gives
`Z = 0` or Jacobian coordinates; any conversion of the columns for it counts as part of it. -/
structure Routines (C : Curve) extends AffOps C where
  tables : (ℕ → ℕ) → (ℕ → Aff C) → Rows C
  tables_exact : MakesSignTables (groupSize C.toParams) tables
  horner : (ℕ → Aff C) → C.F × C.F × C.F
  horner_exact : ∀ {col st X Y Z}, AllAff (columns C.toParams) col st → horner st = (X, Y, Z) → Z ≠ 0 →
    IsAff (columnsValue 1 (columns C.toParams) col - col 0) (X / Z ^ 2) (Y / Z ^ 3)

private theorem columns_large : 2 ≤ columns C.toParams ∧ C.n < 2 ^ columns C.toParams := by
  have := C.bits_large
  have h : C.bits ≤ columns C.toParams := le_max_right _ _
  exact ⟨by omega, (C.n_lt_p.trans C.p_upper).trans_le (Nat.pow_le_pow_right two_pos h)⟩

/-- STATUS: Given an inversion that is right on non-zero elements, sums with a shared inversion, tables made
`64 q` sums at a time, and Horner's rule by Jacobian doublings and mixed additions without tests
meet the contracts of the routines for batches. -/
def plainRoutines (inv : C.F → C.F) (h : ∀ x ≠ 0, inv x = x⁻¹) : Routines C where
  toAffOps := sharedOps inv h
  tables := makeTables (runList (sharedOps inv h) (64 * groupSize C.toParams)) _
  tables_exact := makeTables_ok _ le_rfl
  horner st :=
    let m := columns C.toParams - 2
    let J := jacobianOps (-3) (C.b : C.F)
    J.dbl (J.runDown (fun _ => 1) (fun i => st (i + 1)) m ((st (m + 1)).1, (st (m + 1)).2, 1))
  horner_exact := by
    intro col st X Y Z h hr hZ
    obtain ⟨m, hm⟩ : ∃ m, columns C.toParams = m + 2 := ⟨_, (Nat.sub_add_cancel columns_large.1).symm⟩
    simp only [hm, Nat.add_sub_cancel] at h hr ⊢
    have := (jacobianOps (-3) (C.b : C.F)).runDown_ending (fun _ => 1) (q := st) (col := col) m
      (fun i hi => h (i + 1) (by omega)) (s := ((st (m + 1)).1, (st (m + 1)).2, 1)) (P := col (m + 1))
      (by
        change IsAff _ (_ / 1 ^ 2) (_ / 1 ^ 3)
        rw [one_pow, one_pow, div_one, div_one]
        exact h _ (by omega))
    rw [Function.iterate_one, hr] at this
    have e := hornerDown_top (fun _ => 1) col (m + 1)
    simp only [position_const] at e
    rw [columnsValue, ← e, hornerDown_succ, add_sub_cancel_right]
    exact this hZ

/-- STATUS: Given an inversion that is right on non-zero elements, sums and tables in `2^k ≤ 8` vector lanes,
with Horner's rule from any other routines, meet the contracts of the routines for batches. -/
def laneRoutines {k : ℕ} (hk : k ≤ 3) (inv : C.F → C.F) (h : ∀ x ≠ 0, inv x = x⁻¹) (o : Routines C) :
    Routines C :=
  { o with
    toAffOps := chordOps (laneInv k inv) (laneInv_exact k h)
    tables := makeTables (runLanes (laneInv k inv) (2 ^ k)) _
    tables_exact := laneTables_ok (laneInv_exact k h) (pow_dvd_pow 2 hk) _ }

variable (o : Routines C)

/-! ## The functions -/

/-- The state holds finite points, and `V` is the sum of `2^i` times point `i`. -/
def HasValue (st : ℕ → Aff C) (V : C.Point) : Prop :=
  ∃ col, AllAff (columns C.toParams) col st ∧ columnsValue 1 (columns C.toParams) col = V

/-- `G` or `-G` in every column. -/
def batchStart (C : Curve) (s : Bytes) (i : ℕ) : Aff C :=
  signed (C.gx, C.gy) (plusSignMod (columns C.toParams) C.n (beNat s % C.n) i)

/-- The coordinates of a compressed point. -/
def lift (C : Curve) (b : Bytes) : Aff C :=
  let A := (Exec.decodeC C.toParams b).getD (0, 0)
  (A.1, A.2)

/-- The different keys among the first `count`, each with the sum of its factors. The method compares first bytes
and the limbs of `x`, which is the same for keys that decode. -/
def mergedKeys (c : Params) (count : ℕ) (e A : Bytes) : List (Bytes × ℕ) :=
  ((List.range count).map fun j => (lane (c.bytes + 1) j A, beNat (lane c.bytes j e) % c.n)).foldl
    (mergeKey c.n) []

/-- The keys in lists of at most eight, one for each table. -/
def dealtKeys (c : Params) (count : ℕ) (e A : Bytes) : List (List (Bytes × ℕ)) :=
  let merged := mergedKeys c count e A
  deal ((merged.length + 7) / 8) merged

/-- The number of points of table `t`. Table `t < q` is for the `R_j` with `j = t + q m`, the others are for
keys. -/
def tableCount (q count : ℕ) (keys : List (List (Bytes × ℕ))) (t : ℕ) : ℕ :=
  if t < q then (count + q - 1 - t) / q else (keys.getD (t - q) []).length

/-- Point `m` of table `t`. -/
def tablePoint (c : Params) (R : Bytes) (keys : List (List (Bytes × ℕ))) (t m : ℕ) : Bytes :=
  let q := groupSize c
  if t < q then lane (c.bytes + 1) (t + q * m) R else ((keys.getD (t - q) []).getD m default).1

/-- The rows with the points in their places, zeros in the places of points that are not there, and
`room` elsewhere. -/
def withPoints (q : ℕ) (sizes : ℕ → ℕ) (point : ℕ → ℕ → Aff C) (room : ℕ → Aff C) (r : ℕ) : Aff C :=
  if 256 * q ≤ r ∧ r < 272 * q then
    let t := (r - 256 * q) / 8
    let m := (r - 256 * q) % 8
    if m < sizes t then point t m else (0, 0)
  else room r

/-- What the weights add to column `i`: table `t` serves the columns from `130 t` on. -/
def weightPick (T : ℕ → Aff C) (sizes : ℕ → ℕ) (z : Bytes) (i : ℕ) : Aff C :=
  pick (fun e => T (128 * (i / 130) + e)) (sizes (i / 130)) fun m =>
    plusSign 130 (beNat (lane 16 (i / 130 + groupSize C.toParams * m) z)) (i % 130)

/-- What list `g` of keys adds to column `i`. -/
def keyPick (T : ℕ → Aff C) (keys : List (List (Bytes × ℕ))) (g i : ℕ) : Aff C :=
  let l := keys.getD g []
  pick (fun e => T (128 * (groupSize C.toParams + g) + e)) l.length fun m =>
    plusSignMod (columns C.toParams) C.n (l.getD m default).2 i

/-- The rounds for the first `g` lists of keys. -/
def keyRounds (T : ℕ → Aff C) (keys : List (List (Bytes × ℕ))) (s : Rows C) : (g : ℕ) → Rows C
  | 0 => s
  | g + 1 =>
    let s := keyRounds T keys s g
    let r := o.sums (columns C.toParams) s.1 (keyPick T keys g)
    (r.1, s.2 || r.2)

/-- The status and the columns; `room` is what the rows held before. -/
def batchAdd (st room : ℕ → Aff C) (count : ℕ) (e A z R : Bytes) : Status × (ℕ → Aff C) :=
  let q := groupSize C.toParams
  if (1 ≤ count ∧ count ≤ 8 * q) ∧ (∀ j < count, (Exec.decodeC C.toParams (lane (C.bytes + 1) j R)).isSome) ∧
      ∀ x ∈ mergedKeys C.toParams count e A, (Exec.decodeC C.toParams x.1).isSome then
    let keys := dealtKeys C.toParams count e A
    let sizes := tableCount q count keys
    let T := o.tables sizes
      (withPoints q sizes (fun t m => lift C (tablePoint C.toParams R keys t m)) room)
    let r := o.sums (min count q * 130) st (weightPick T.1 sizes z)
    let s := keyRounds o T.1 keys (r.1, T.2 || r.2) keys.length
    (if s.2 then .infinity else .ok, s.1)
  else (.invalid, st)

/-- Horner's rule over the columns above the lowest, compared with minus the lowest. -/
def batchFinish (st : ℕ → Aff C) : Status :=
  let R := o.horner st
  if R.2.2 = 0 then .infinity
  else if R.1 = (st 0).1 * R.2.2 ^ 2 ∧ R.2.1 = -(st 0).2 * R.2.2 ^ 3 then .ok else .invalid

/-- Rows fit into the fields of a job (`word_fields`), of which a design in lanes keeps ten or eleven bits, and rows
of tables into the ten bits of a pick. -/
example : 304 * groupSize params384 + 8 ≤ 2 ^ 10 ∧ 304 * groupSize params521 + 8 ≤ 2 ^ 11 ∧
    ∀ c ∈ [params384, params521], 128 * (2 * groupSize c) ≤ 2 ^ 10 := by decide

private theorem n_odd : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left C.two_lt_n.ne'

private theorem value_signs {k : ℕ} (hk : k < C.n) (P : C.Point) : columnsValue 1 (columns C.toParams)
    (fun i => sgn (!plusSignMod (columns C.toParams) C.n k i) • P) = k • P := by
  have h := columns_large (C := C)
  rw [← natCast_zsmul, ← columnsValue_longPoints (w := 1) (N := columns C.toParams) C.primeExponent n_odd hk
    (by omega)]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [longPoints, digitPoints, ite_eq_left (by omega), Nat.sub_zero,
    columnDigit_one ((makeOdd_spec n_odd hk).2.1.trans_lt h.2) this]
  simp only [plusSignMod, makeOdd]
  split <;> simp only [Bool.not_not]
  · simp [sgn]
  · cases plusSign _ _ _ <;> simp [sgn]

theorem start_ok (s : Bytes) : HasValue (batchStart C s) (-(C.scalar s • C.G)) := by
  have hk : beNat s % C.n < C.n := Nat.mod_lt _ C.n_prime.pos
  refine ⟨_, fun i _ => ?_, (value_signs hk (-C.G)).trans ?_⟩
  · unfold batchStart
    convert signed_ok (p := (C.gx, C.gy)) C.G_isAff (plusSignMod _ _ _ i) using 1
    cases plusSignMod _ _ _ _ <;> simp [sgn]
  · rw [mod_n_smul, scalar, natCast_smul, neg_nsmul]

private theorem HasValue.add {st q st' : ℕ → Aff C} {V W : C.Point} (h : HasValue st V) (h' : HasValue q W)
    (ha : Adds (columns C.toParams) st q st') : HasValue st' (V + W) := by
  obtain ⟨c, h1, rfl⟩ := h
  obtain ⟨d, h2, rfl⟩ := h'
  exact ⟨_, ha.1 _ _ h1 h2, columnsValue_add _ _ _ _⟩

/-- STATUS: The state after the model of `batchStart` has the value that the specification names. -/
theorem batchStart_spec (s : Bytes) :
    ∃ V, HasValue (batchStart C s) V ∧ C.toExec V = Api.batchStart C.toParams s :=
  ⟨_, start_ok s, by rw [Api.batchStart, ← toExec_G, exec_mul_scalar, toExec_neg]⟩

/-- STATUS: If `(X, Y, Z)`, `Z ≠ 0`, are Jacobian coordinates of the value of a state less its lowest column, the
value is the point at infinity exactly if they are those of minus that column. -/
theorem finish_rel {col : ℕ → C.Point} {st : ℕ → Aff C} (h : AllAff (columns C.toParams) col st)
    {X Y Z : C.F} (hZ : Z ≠ 0)
    (hR : IsAff (columnsValue 1 (columns C.toParams) col - col 0) (X / Z ^ 2) (Y / Z ^ 3)) :
    (X = (st 0).1 * Z ^ 2 ∧ Y = -(st 0).2 * Z ^ 3) ↔ columnsValue 1 (columns C.toParams) col = 0 := by
  rw [← jacobian_eq_neg_iff hZ hR (h 0 (by have := columns_large (C := C); omega)), sub_eq_neg_self]

/-- STATUS: If the state has the value `V` and Horner's rule meets its contract, the model of
`batchFinish` is inconclusive or returns what the specification names: OK if `V` is the point at infinity,
else invalid. -/
theorem batchFinish_spec {st : ℕ → Aff C} {V : C.Point} (h : HasValue st V) :
    batchFinish o st = .infinity ∨ batchFinish o st = Api.batchFinish (C.toExec V) := by
  obtain ⟨col, h1, rfl⟩ := h
  simp only [batchFinish, Api.batchFinish, toExec_eq_none_iff]
  generalize hR : o.horner st = R
  obtain ⟨X, Y, Z⟩ := R
  split
  · exact .inl rfl
  · rename_i hZ
    exact .inr (by simp only [finish_rel h1 hZ (o.horner_exact h1 hR hZ)])

/-- The point of a compressed string, or infinity. -/
noncomputable def pointC (C : Curve) (b : Bytes) : C.Point := (C.decodeC b).getD 0

theorem lift_ok {b : Bytes} (h : (Exec.decodeC C.toParams b).isSome) :
    IsAff (pointC C b) (lift C b).1 (lift C b).2 ∧
      Exec.decodeC C.toParams b = C.toExec (pointC C b) := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 h
  have := decodeC_refines (C := C) b
  cases hP : C.decodeC b <;> simp only [hP, hA, Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at this
  simp only [pointC, lift, hP, hA, Option.getD_some, this, and_true]
  exact (toExec_eq_some_iff.1 this).2.2

/-- What `batchAdd` adds for signature `j`. -/
noncomputable def termC (C : Curve) (e A z R : Bytes) (j : ℕ) : C.Point :=
  C.scalar (lane C.bytes j e) • pointC C (lane (C.bytes + 1) j A) +
    ((beNat (lane 16 j z) ||| 1) * 2 ^ (130 * (j % groupSize C.toParams))) •
      pointC C (lane (C.bytes + 1) j R)

/-- Both points of signature `j` decode. -/
def Decodes (C : Curve) (A R : Bytes) (j : ℕ) : Prop :=
  (Exec.decodeC C.toParams (lane (C.bytes + 1) j A)).isSome ∧
    (Exec.decodeC C.toParams (lane (C.bytes + 1) j R)).isSome

private theorem batchSum_eq (V : C.Point) (e A z R : Bytes) (m : ℕ) :
    ((∀ j < m, Decodes C A R j) → batchSum C.toParams (C.toExec V) e A z R m =
      some (C.toExec (V + ∑ j ∈ range m, termC C e A z R j))) ∧
    ((¬ ∀ j < m, Decodes C A R j) → batchSum C.toParams (C.toExec V) e A z R m = none) := by
  induction m with
  | zero => simp [batchSum]
  | succ m ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := h m (by omega)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h2
      simp only [batchSum, ih.1 fun j hj => h j (by omega), batchTerm, ha, hr]
      rw [← ha, ← hr, (lift_ok h1).2, (lift_ok h2).2, exec_mul_scalar, toExec_mul, toExec_add,
        toExec_add, sum_range_succ, add_assoc, termC]
    · by_cases h' : ∀ j < m, Decodes C A R j
      · have : ¬ Decodes C A R m := fun hm =>
          h fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h' j) (· ▸ hm)
        have : batchTerm C.toParams e A z R m = none := by
          unfold batchTerm; split
          · rename_i h1 h2; exact absurd ⟨by simp [h1], by simp [h2]⟩ this
          · rfl
        simp [batchSum, this]
      · simp [batchSum, ih.2 h']

/-- STATUS: The specification of `batchAdd` in the group: it adds `e_j A_j + (z_j | 1) 2^(130 (j mod q)) R_j`
for `j < count` if `1 ≤ count ≤ 8 q` and all points decode, and refuses otherwise. -/
theorem api_batchAdd (V : C.Point) (m : ℕ) (e A z R : Bytes)
    [Decidable (∀ j < m, Decodes C A R j)] :
    Api.batchAdd C.toParams (C.toExec V) m e A z R =
      if (1 ≤ m ∧ m ≤ 8 * groupSize C.toParams) ∧ ∀ j < m, Decodes C A R j then
        some (C.toExec (V + ∑ j ∈ range m, termC C e A z R j)) else none := by
  unfold Api.batchAdd
  by_cases h : 1 ≤ m ∧ m ≤ 8 * groupSize C.toParams <;> by_cases h' : ∀ j < m, Decodes C A R j
  · rw [ite_eq_left h, ite_eq_left ⟨h, h'⟩, (batchSum_eq V e A z R m).1 h']
  · rw [ite_eq_left h, ite_eq_right (h' ·.2), (batchSum_eq V e A z R m).2 h']
  all_goals rw [ite_eq_right h, ite_eq_right (h ·.1)]

/-! ### Keys -/

private theorem mergeKey_ok (P : Bytes → C.Point) {l : List (Bytes × ℕ)} {x : Bytes × ℕ}
    (h : (l.map (·.1)).Nodup) (hl : ∀ y ∈ l, y.2 < C.n) (hx : x.2 < C.n) :
    let l' := mergeKey C.n l x
    (l'.map (·.1)).Nodup ∧ (∀ y ∈ l', y.2 < C.n) ∧ l'.length ≤ l.length + 1 ∧
      (∀ a, a ∈ l'.map (·.1) ↔ a ∈ l.map (·.1) ∨ a = x.1) ∧
      (l'.map fun y => y.2 • P y.1).sum = (l.map fun y => y.2 • P y.1).sum + x.2 • P x.1 := by
  have hany : l.any (·.1 == x.1) = true ↔ x.1 ∈ l.map (·.1) := by simp
  simp only [mergeKey, hany]
  split
  swap
  · rename_i hm
    refine ⟨?_, ?_, by simp, by simp, by simp⟩
    · rw [List.map_append]
      exact List.Nodup.append h (by simp) (by simpa using hm)
    · simpa [or_imp, forall_and, hx] using hl
  rename_i hm
  have e : (l.map fun y => if y.1 = x.1 then (y.1, (y.2 + x.2) % C.n) else y).map (·.1) = l.map (·.1) := by
    rw [List.map_map]
    exact List.map_congr_left fun y _ => by simp only [Function.comp]; split <;> rfl
  refine ⟨e ▸ h, fun y hy => ?_, by simp, fun a => by rw [e]; exact ⟨.inl, (·.elim id (· ▸ hm))⟩, ?_⟩
  · obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    split
    exacts [Nat.mod_lt _ C.n_prime.pos, hl y hy']
  clear e hany hl
  induction l with
  | nil => cases hm
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, List.nodup_cons, List.mem_cons] at h hm ⊢
    split
    · rename_i e
      have : (l.map fun y => if y.1 = x.1 then (y.1, (y.2 + x.2) % C.n) else y) = l.map id :=
        List.map_congr_left fun y' hy' => ite_eq_right fun e' =>
          h.1 (List.mem_map.2 ⟨y', hy', e'.trans e.symm⟩)
      rw [this, List.map_id, mod_n_smul, add_nsmul, e]
      abel
    · rename_i e
      rw [ih h.2 (hm.resolve_left (Ne.symm e)), add_assoc]

theorem mergedKeys_ok (m : ℕ) (e A : Bytes) :
    let l := mergedKeys C.toParams m e A
    (l.map (·.1)).Nodup ∧ (∀ y ∈ l, y.2 < C.n) ∧ l.length ≤ m ∧
      (∀ a, a ∈ l.map (·.1) ↔ ∃ j < m, a = lane (C.bytes + 1) j A) ∧
      (l.map fun y => y.2 • pointC C y.1).sum =
        ∑ j ∈ range m, C.scalar (lane C.bytes j e) • pointC C (lane (C.bytes + 1) j A) := by
  induction m with
  | zero => simp [mergedKeys]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨k1, k2, k3, k4, k5⟩ := mergeKey_ok (pointC C)
      (x := (lane (C.bytes + 1) m A, beNat (lane C.bytes m e) % C.n)) h1 h2 (Nat.mod_lt _ C.n_prime.pos)
    simp only [mergedKeys, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil] at *
    refine ⟨k1, k2, by omega, fun a => ?_, ?_⟩
    · rw [k4, h4, Nat.exists_lt_succ_right]
    · rw [k5, h5, sum_range_succ, mod_n_smul, ← natCast_smul]; rfl

private theorem nextSize_ok {t k : ℕ} (h1 : t + 1 ≤ k) (h8 : k ≤ 8 * (t + 1)) :
    let s := nextSize (t + 1) k
    1 ≤ s ∧ s ≤ 8 ∧ s + t ≤ k ∧ k ≤ s + 8 * t := by
  have key (i : ℕ) : let s := Nat.repeat (fun s => if s * (t + 1) < k then s + 1 else s) i 1
      1 ≤ s ∧ s ≤ i + 1 ∧ (s = i + 1 ∨ k ≤ s * (t + 1)) ∧ (s - 1) * (t + 1) < k := by
    induction i with
    | zero => simp [Nat.repeat]; omega
    | succ i ih =>
      simp only [Nat.repeat] at ih ⊢
      generalize Nat.repeat _ i 1 = s at ih ⊢
      split
      · rw [Nat.add_sub_cancel]; omega
      · omega
  have := key 7
  simp only [nextSize] at this ⊢
  generalize Nat.repeat _ 7 1 = s at this ⊢
  obtain ⟨a, b, c, d⟩ := this
  interval_cases s <;> omega

/-- STATUS: A list of at least `t` and at most `8 t` keys is dealt out whole, in order, to `t` tables of one
to eight keys. -/
theorem deal_ok {α : Type} {t : ℕ} {l : List α} (h1 : t ≤ l.length) (h8 : l.length ≤ 8 * t) :
    (deal t l).flatten = l ∧ (deal t l).length = t ∧ ∀ g ∈ deal t l, 0 < g.length ∧ g.length ≤ 8 := by
  induction t generalizing l with
  | zero => simpa [deal, eq_comm] using h8
  | succ t ih =>
    have := nextSize_ok h1 h8
    obtain ⟨a, b, c⟩ := ih (l := l.drop (nextSize (t + 1) l.length)) (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega)
    simp only [deal, List.flatten_cons, a, List.take_append_drop, List.length_cons, b,
      List.forall_mem_cons, List.length_take, true_and]
    exact ⟨by omega, c⟩

private theorem sum_getD {α M : Type} [AddCommMonoid M] (l : List α) (d : α) (f : α → M) :
    ∑ i ∈ range l.length, f (l.getD i d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', add_comm]; simpa using congrArg (f a + ·) ih

private theorem getD_mem {α : Type} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) : l.getD i d ∈ l := by
  simp [hi]

private theorem keyRounds_ok {T : ℕ → Aff C} {keys : List (List (Bytes × ℕ))} {s : ℕ → ℕ → Aff C}
    {V : C.Point} (h : HasValue (s 0) V) (m : ℕ)
    (ha : ∀ g < m, Adds (columns C.toParams) (s g) (keyPick T keys g) (s (g + 1)))
    (hT : ∀ g < m, let l := keys.getD g []
      (0 < l.length ∧ l.length ≤ 8) ∧ (∀ y ∈ l, y.2 < C.n) ∧ IsSignTable l.length
        (fun i => pointC C (l.getD i default).1) fun e => T (128 * (groupSize C.toParams + g) + e)) :
    HasValue (s m) (V + ∑ g ∈ range m, ((keys.getD g []).map fun y => y.2 • pointC C y.1).sum) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := hT m (by omega)
    rw [sum_range_succ, ← add_assoc]
    refine (ih (fun j hj => ha j (by omega)) fun j hj => hT j (by omega)).add
      ⟨_, fun i _ => pick_ok h1.1 h1.2 h3 _, ?_⟩ (ha m (by omega))
    rw [columnsValue_sum, ← sum_getD _ default]
    exact sum_congr rfl fun i hi => value_signs (h2 _ (getD_mem (mem_range.1 hi) _)) _

private theorem keyRounds_adds {T : ℕ → Aff C} {keys : List (List (Bytes × ℕ))} {s : Rows C} (m : ℕ)
    (hz : (keyRounds o T keys s m).2 = false) : s.2 = false ∧ ∀ g < m, Adds (columns C.toParams)
      (keyRounds o T keys s g).1 (keyPick T keys g) (keyRounds o T keys s (g + 1)).1 := by
  induction m with
  | zero => exact ⟨hz, nofun⟩
  | succ m ih =>
    simp only [keyRounds, Bool.or_eq_false_iff] at hz
    exact ⟨(ih hz.1).1, fun g hg => (Nat.lt_succ_iff_lt_or_eq.1 hg).elim ((ih hz.1).2 g)
      (· ▸ o.adds hz.2)⟩

/-! ### Weights -/

private theorem lt_size {q m t i : ℕ} (ht : t < q) : i < (m + q - 1 - t) / q ↔ t + q * i < m := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm i q]
  omega

private theorem weightRound_ok {T : ℕ → ℕ → Aff C} {P : ℕ → C.Point} {z : ℕ → ℕ} {q m : ℕ} {sizes : ℕ → ℕ}
    (hq : q = groupSize C.toParams) (hm : m ≤ 8 * q) (hs : ∀ t < q, sizes t = (m + q - 1 - t) / q)
    (hT : ∀ t < q, 0 < sizes t → IsSignTable (sizes t) (fun i => P (t + q * i)) (T t))
    (hz : ∀ j, z j < 2 ^ 128) {st st' : ℕ → Aff C} {V : C.Point} (h : HasValue st V)
    (ha : Adds (min m q * 130) st (fun i => pick (T (i / 130)) (sizes (i / 130)) fun k =>
      plusSign 130 (z (i / 130 + q * k)) (i % 130)) st') :
    HasValue st' (V + ∑ j ∈ range m, ((z j ||| 1) * 2 ^ (130 * (j % q))) • P j) := by
  obtain ⟨col, h1, rfl⟩ := h
  have hq0 : 0 < q := by have := C.bits_large; unfold groupSize at hq; omega
  have hN : q * 130 ≤ columns C.toParams := hq ▸ le_max_left _ _
  have h2 := ha.1 col _ (fun i hi => h1 i (by omega)) (fun i hi => by
    have ht : i / 130 < q := by omega
    have h0 : 0 < sizes (i / 130) := by rw [hs _ ht, lt_size ht]; omega
    exact pick_ok h0 (by rw [hs _ ht, ← not_lt, lt_size ht]; omega) (hT _ ht h0) _)
  have hd (i) : ∑ j ∈ range m, digitPoints 1 (130 * (j % q)) 129 (z j ||| 1) (P j) i =
      if i < min m q * 130 then ∑ k ∈ range (sizes (i / 130)),
        sgn (!plusSign 130 (z (i / 130 + q * k)) (i % 130)) • P (i / 130 + q * k) else 0 := by
    split
    · have ht : i / 130 < q := by omega
      symm
      refine sum_of_injOn (fun k => i / 130 + q * k) (fun a _ b _ e => ?_) (fun k hk => ?_)
        (fun j hj hj' => ite_eq_right fun hc => hj' ?_) fun k hk => ?_
      · exact Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_left_cancel e)
      · rwa [mem_coe, mem_range, hs _ ht, lt_size ht, ← mem_range] at hk
      · have e : i / 130 + q * (j / q) = j := by have := Nat.mod_add_div j q; omega
        exact ⟨j / q, by rw [mem_coe, mem_range, hs _ ht, lt_size ht, e]; exact mem_range.1 hj, e⟩
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, digitPoints, ite_eq_left (by omega),
          show i - 130 * (i / 130) = i % 130 by omega, columnDigit_one (b := 130)
            (Nat.or_lt_two_pow ((hz _).trans (by decide)) (by decide)) (by omega)]
        simp [plusSign, Nat.shiftRight_or_distrib]
    · refine sum_eq_zero fun j hj => ite_eq_right ?_
      have := mem_range.1 hj
      have := Nat.mod_lt j hq0
      have := Nat.mod_le j q
      omega
  refine ⟨fun i => col i + ∑ j ∈ range m, digitPoints 1 (130 * (j % q)) 129 (z j ||| 1) (P j) i,
    fun i hi => ?_, ?_⟩
  · simp only [hd]
    split
    · exact h2 i ‹_›
    · rw [ha.2 i (by omega) hi, add_zero]; exact h1 i hi
  · rw [columnsValue_add, columnsValue_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have := Nat.mod_lt j hq0
    rw [columnsValue_digitPoints (by simp [Nat.or_mod_two_eq_one]) (by omega), ← natCast_zsmul, one_mul]
    push_cast; rfl

/-! ### One call -/

/-- STATUS: It is the same to decode all points and to decode the `R_j` and the different keys. -/
theorem decodes_iff (m : ℕ) (e A R : Bytes) :
    ((∀ j < m, (Exec.decodeC C.toParams (lane (C.bytes + 1) j R)).isSome) ∧
      ∀ x ∈ mergedKeys C.toParams m e A, (Exec.decodeC C.toParams x.1).isSome) ↔
      ∀ j < m, Decodes C A R j := by
  obtain ⟨-, -, -, k4, -⟩ := mergedKeys_ok (C := C) m e A
  refine ⟨fun H j hj => ⟨?_, H.1 j hj⟩, fun H => ⟨fun j hj => (H j hj).2, fun x hx => ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 ((k4 _).2 ⟨j, hj, rfl⟩)
    exact e ▸ H.2 x hx
  · obtain ⟨j, hj, e⟩ := (k4 _).1 (List.mem_map_of_mem hx)
    exact e ▸ (H j hj).1

/-- STATUS: For at most `8 q` signatures the plan has at most `q` lists of one to eight keys, which together are
the merged keys, with factors below `n`, and no table has more than eight points; if all points decode,
`lift` gives the coordinates of the points of the tables. -/
theorem plan_ok {m : ℕ} (hm : m ≤ 8 * groupSize C.toParams) (e A R : Bytes) :
    let q := groupSize C.toParams
    let keys := dealtKeys C.toParams m e A
    keys.length ≤ q ∧ keys.flatten = mergedKeys C.toParams m e A ∧
      (∀ l ∈ keys, (0 < l.length ∧ l.length ≤ 8) ∧ ∀ y ∈ l, y.2 < C.n) ∧ (∀ t, tableCount q m keys t ≤ 8) ∧
      ((∀ j < m, Decodes C A R j) → ∀ t, AllAff (tableCount q m keys t)
        (fun i => pointC C (tablePoint C.toParams R keys t i))
        fun i => lift C (tablePoint C.toParams R keys t i)) := by
  intro q keys
  obtain ⟨-, k2, k3, -, -⟩ := mergedKeys_ok (C := C) m e A
  obtain ⟨d1, d2, d3⟩ : keys.flatten = _ ∧ keys.length = _ ∧ ∀ g ∈ keys, _ :=
    deal_ok (by omega) (by omega)
  have hsub {l} (hl : l ∈ keys) : ∀ y ∈ l, y ∈ mergedKeys C.toParams m e A :=
    fun y hy => d1 ▸ List.mem_flatten.2 ⟨_, hl, hy⟩
  refine ⟨by omega, d1, fun l hl => ⟨d3 l hl, fun y hy => k2 y (hsub hl y hy)⟩, fun t => ?_,
    fun H t i hi => (lift_ok ?_).1⟩
  · unfold tableCount
    split
    · rw [← not_lt, lt_size ‹_›]; omega
    · by_cases hg : t - q < keys.length
      exacts [(d3 _ (getD_mem hg _)).2, by simp [not_lt.1 hg]]
  · simp only [tableCount, tablePoint] at hi ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at hi
      exact (H _ ((lt_size h).1 hi)).2
    · rename_i h
      rw [ite_eq_right h] at hi
      by_cases hg : t - q < keys.length
      exacts [((decodes_iff m e A R).2 H).2 _ (hsub (getD_mem hg _) _ (getD_mem hi _)),
        by simp [not_lt.1 hg] at hi]

private theorem withPoints_ok {q t : ℕ} {sizes : ℕ → ℕ} {point : ℕ → ℕ → Aff C} {room : ℕ → Aff C}
    {P : ℕ → C.Point} (h8 : sizes t ≤ 8) (ht : t < 2 * q) (h : AllAff (sizes t) P (point t)) :
    AllAff (sizes t) P fun i => withPoints q sizes point room (256 * q + 8 * t + i) := fun i hi => by
  simp only [withPoints]
  rw [ite_eq_left (by omega), show (256 * q + 8 * t + i - 256 * q) / 8 = t by omega,
    show (256 * q + 8 * t + i - 256 * q) % 8 = i by omega, ite_eq_left hi]
  exact h i hi

/-- STATUS: With right tables of signs, any rounds that add the picks of the weights and then those of each list
of keys add `Σ (e_j A_j + (z_j | 1) 2^(130 (j mod q)) R_j)` to the value of the state. -/
theorem add_rel {V : C.Point} {m : ℕ} (hm : m ≤ 8 * groupSize C.toParams) (e A z R : Bytes) {T : ℕ → Aff C}
    {s : ℕ → ℕ → Aff C} (h : HasValue (s 0) V) :
    let q := groupSize C.toParams
    let keys := dealtKeys C.toParams m e A
    let sizes := tableCount q m keys
    (∀ t < 2 * q, 0 < sizes t → IsSignTable (sizes t) (fun i => pointC C (tablePoint C.toParams R keys t i))
      fun e => T (128 * t + e)) →
    Adds (min m q * 130) (s 0) (weightPick T sizes z) (s 1) →
    (∀ g < keys.length, Adds (columns C.toParams) (s (g + 1)) (keyPick T keys g) (s (g + 2))) →
    HasValue (s (keys.length + 1)) (V + ∑ j ∈ range m, termC C e A z R j) := by
  intro q keys sizes hT h1 h2
  obtain ⟨d1, d2, d3, -⟩ : keys.length ≤ q ∧ keys.flatten = _ ∧ (∀ l ∈ keys, _) ∧ _ := plan_ok hm e A R
  have k5 := (mergedKeys_ok (C := C) m e A).2.2.2.2
  rw [← d2, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def] at k5
  have hp1 (t i) (ht : t < q) : tablePoint C.toParams R keys t i = lane (C.bytes + 1) (t + q * i) R :=
    ite_eq_left ht
  have hp2 (g i) : tablePoint C.toParams R keys (q + g) i = ((keys.getD g []).getD i default).1 := by
    simp [tablePoint, q]
  have hs2 (g) : sizes (q + g) = (keys.getD g []).length := by simp [sizes, tableCount]
  have h0 := weightRound_ok (T := fun t e => T (128 * t + e)) (z := fun j => beNat (lane 16 j z))
    (P := fun j => pointC C (lane (C.bytes + 1) j R)) (q := q) (sizes := sizes) rfl hm
    (fun t ht => ite_eq_left ht) (fun t ht h0 => by simpa only [hp1 _ _ ht] using hT t (by omega) h0)
    (fun j => (beNat_lt _).trans_le
      ((Nat.pow_le_pow_right (by decide) (List.length_take_le 16 _)).trans (by decide))) h h1
  have := keyRounds_ok (T := T) (keys := keys) (s := fun g => s (g + 1)) h0 _ h2 fun g hg =>
    ⟨(d3 _ (getD_mem hg _)).1, (d3 _ (getD_mem hg _)).2, by
      simpa only [hs2, hp2] using hT (q + g) (by omega) (hs2 g ▸ (d3 _ (getD_mem hg _)).1.1)⟩
  rw [sum_getD keys [] fun l => (l.map fun y => y.2 • pointC C y.1).sum, k5] at this
  simp only [termC, sum_add_distrib]
  convert this using 1
  abel

/-- STATUS: Given routines that meet their contracts and a state with the value `V`, the model of
`batchAdd` refuses exactly what the specification refuses; and if it returns OK, the new state has the
value that the specification names, whatever the memory for tables held before. -/
theorem batchAdd_spec {st : ℕ → Aff C} {V : C.Point} (h : HasValue st V) (room : ℕ → Aff C) (m : ℕ)
    (e A z R : Bytes) :
    let r := batchAdd o st room m e A z R
    let s := Api.batchAdd C.toParams (C.toExec V) m e A z R
    (r.1 = .invalid ↔ s = none) ∧ (r.1 = .ok → ∃ W, HasValue r.2 W ∧ s = some (C.toExec W)) := by
  classical
  simp only [batchAdd, api_batchAdd, decodes_iff]
  split
  swap; · simp
  rename_i hv
  refine ⟨by split <;> simp, fun hok => ⟨_, ?_, rfl⟩⟩
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false, Bool.not_eq_true] at hok
  obtain ⟨-, -, -, h8, hp⟩ := plan_ok hv.1.2 e A R
  obtain ⟨h1, h2⟩ := keyRounds_adds o _ hok
  obtain ⟨h3, h4⟩ := Bool.or_eq_false_iff.1 h1
  have hT := o.tables_exact (fun t _ => h8 t) (fun t ht => withPoints_ok (h8 t) ht (hp hv.2 t)) h3
  generalize o.tables _ _ = T at *
  generalize hs : ((o.sums _ st _).1, _) = s at *
  exact add_rel hv.1.2 e A z R (T := T.1)
    (s := fun g => g.casesOn st fun g => (keyRounds o T.1 (dealtKeys C.toParams m e A) s g).1) h hT
    (hs ▸ o.adds h4) h2

/-! ## The loop over groups of signatures -/

/-- The size of the calls for `m` signatures: a multiple of `q`, nearly the same for all calls. -/
def callSize (q m : ℕ) : ℕ :=
  let calls := (m + 8 * q - 1) / (8 * q)
  ((m + q - 1) / q + calls - 1) / calls * q

example : callSize 3 24 = 24 ∧ callSize 3 25 = 15 ∧ callSize 4 64 = 32 ∧ callSize 4 5 = 8 := by decide

private theorem callSize_ok {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    ∃ r, callSize q m = q * r ∧ 1 ≤ r ∧ r ≤ 8 := by
  refine ⟨_, mul_comm _ _, ?_⟩
  have h1 : 1 ≤ (m + q - 1) / q := (Nat.le_div_iff_mul_le hq).2 (by omega)
  have h2 : 1 ≤ (m + 8 * q - 1) / (8 * q) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h3 : (m + q - 1) / q < 8 * ((m + 8 * q - 1) / (8 * q)) + 1 := by
    have := Nat.div_add_mod (m + 8 * q - 1) (8 * q)
    have := Nat.mod_lt (m + 8 * q - 1) (show 0 < 8 * q by omega)
    rw [Nat.div_lt_iff_lt_mul hq, add_mul, mul_right_comm]
    omega
  generalize (m + q - 1) / q = g at *
  generalize (m + 8 * q - 1) / (8 * q) = c at *
  exact ⟨(Nat.le_div_iff_mul_le h2).2 (by omega), Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2).2 (by omega))⟩

/-- The first `k` turns of the loop over `m` signatures, `most` at a time; it stops at a status other than
OK. At turn `k` the rows hold `room k`. -/
def batchLoop (st : ℕ → Aff C) (room : ℕ → ℕ → Aff C) (most m : ℕ) (e A z R : Bytes) :
    (k : ℕ) → Status × (ℕ → Aff C)
  | 0 => (.ok, st)
  | k + 1 =>
    let r := batchLoop st room most m e A z R k
    let i := most * k
    if r.1 = .ok ∧ i < m then
      batchAdd o r.2 (room k) (min most (m - i)) (e.drop (C.bytes * i))
        (A.drop ((C.bytes + 1) * i)) (z.drop (16 * i)) (R.drop ((C.bytes + 1) * i))
    else r

/-- Start, all turns (`m` are enough), and finish. -/
def batchRun (room : ℕ → ℕ → Aff C) (s : Bytes) (m : ℕ) (e A z R : Bytes) : Status :=
  let r := batchLoop o (batchStart C s) room (callSize (groupSize C.toParams) m) m e A z R m
  if r.1 = .ok then batchFinish o r.2 else r.1

private theorem lane_drop (len i j : ℕ) (b : Bytes) :
    lane len j (b.drop (len * i)) = lane len (i + j) b := by
  rw [lane, lane, List.drop_drop, Nat.mul_add]

private theorem batchLoop_ok {st : ℕ → Aff C} {V : C.Point} (h : HasValue st V) (room : ℕ → ℕ → Aff C)
    {most t : ℕ} (hm : most = groupSize C.toParams * t) (ht : 1 ≤ t ∧ t ≤ 8) (m : ℕ) (e A z R : Bytes) (k : ℕ) :
    let r := batchLoop o st room most m e A z R k
    let n := min (most * k) m
    (r.1 = .invalid → ¬ ∀ i < m, Decodes C A R i) ∧ (r.1 = .ok → (∀ i < n, Decodes C A R i) ∧
      HasValue r.2 (V + ∑ i ∈ range n, termC C e A z R i)) := by
  classical
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  have h1 : 1 ≤ most := hm ▸ Nat.mul_pos hq ht.1
  have h8 : most ≤ 8 * groupSize C.toParams := by rw [hm, mul_comm]; exact Nat.mul_le_mul_right _ ht.2
  induction k with
  | zero => simpa [batchLoop] using h
  | succ k ih =>
    simp only [batchLoop] at ih ⊢
    generalize hi : most * k = i at ih ⊢
    rw [Nat.mul_succ, hi]
    split
    · rename_i hc
      obtain ⟨h1, h2⟩ := ih.2 hc.1
      rw [min_eq_left hc.2.le] at h1 h2
      generalize hn : min most (m - i) = n
      have hd (j) : Decodes C (A.drop ((C.bytes + 1) * i)) (R.drop ((C.bytes + 1) * i)) j ↔
          Decodes C A R (i + j) := by simp only [Decodes, lane_drop]
      have := batchAdd_spec o h2 (room k) n (e.drop (C.bytes * i)) (A.drop ((C.bytes + 1) * i))
        (z.drop (16 * i)) (R.drop ((C.bytes + 1) * i))
      simp only [api_batchAdd, hd, show 1 ≤ n ∧ n ≤ 8 * groupSize C.toParams by omega, true_and] at this
      rw [show min (i + most) m = i + n by omega]
      refine ⟨fun hr H => ?_, fun hr => ?_⟩
      · have := this.1.1 hr
        rw [ite_eq_left fun j hj => H (i + j) (by omega)] at this
        cases this
      obtain ⟨W, hW, hs⟩ := this.2 hr
      split at hs
      swap; · cases hs
      rename_i H
      refine ⟨fun j hj => if hj' : j < i then h1 j hj' else
        Nat.add_sub_cancel' (not_lt.1 hj') ▸ H (j - i) (by omega), ?_⟩
      rw [← toExec_injective (Option.some.inj hs), add_assoc] at hW
      rw [sum_range_add]
      convert hW using 3
      refine sum_congr rfl fun j hj => ?_
      simp only [termC, lane_drop]
      rw [← hi, hm, mul_assoc, Nat.mul_add_mod]
    · rename_i hc
      refine ⟨ih.1, fun hr => ?_⟩
      have : m ≤ i := by by_contra hm; exact hc ⟨hr, by omega⟩
      rw [min_eq_right (by omega)]
      simpa only [min_eq_right this] using ih.2 hr

/-- STATUS: Given routines that meet their contracts, the run of the three models over `m ≥ 1` signatures is
inconclusive, or returns OK exactly if all points decode and
`s G = Σ (e_i A_i + (z_i | 1) 2^(130 (i mod q)) R_i)`. -/
theorem batchRun_spec (room : ℕ → ℕ → Aff C) (s : Bytes) {m : ℕ} (hm : 1 ≤ m) (e A z R : Bytes)
    (h : batchRun o room s m e A z R ≠ .infinity) : batchRun o room s m e A z R = .ok ↔
      (∀ i < m, Decodes C A R i) ∧ C.scalar s • C.G = ∑ i ∈ range m, termC C e A z R i := by
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  obtain ⟨t, ht, ht'⟩ := callSize_ok hq hm
  obtain ⟨h1, h2⟩ := batchLoop_ok o (start_ok s) room ht ht' m e A z R m
  rw [min_eq_right (Nat.le_mul_of_pos_left _ (ht ▸ Nat.mul_pos hq ht'.1))] at h2
  simp only [batchRun] at h ⊢
  by_cases hr : (batchLoop o (batchStart C s) room (callSize (groupSize C.toParams) m) m e A z R m).1 = .ok
  · rw [ite_eq_left hr] at h ⊢
    obtain ⟨h3, h4⟩ := h2 hr
    rw [(batchFinish_spec o h4).resolve_left h, and_iff_right h3, Api.batchFinish]
    simp [toExec_eq_none_iff, neg_add_eq_zero]
  · rw [ite_eq_right hr] at h ⊢
    refine iff_of_false hr fun H => h1 ?_ H.1
    revert h hr
    cases (batchLoop o _ _ _ m e A z R m).1 <;> simp

end NistP.Vartime

namespace NistP.Curve.Schnorr
open Finset Api Vartime Exec.Schnorr
variable {C : Curve} {S : Suite} (o : Routines C)

variable (S) in
/-- The model of the batch verifier of the example scheme: one by one for lists shorter than `least` (the method
does the same if it is given too little room) and where the columns leave the question inconclusive. In the
second case the method checks the equation with the challenge that it has kept (`verify_iff_schnorrCheck`). It
also reduces the sum after each term and passes `z` with the lowest bits set. The test `s < n`, the weights
and the challenges are those of the specification; shorter ways to them are
not modelled here. -/
def verifyByColumns (room : ℕ → ℕ → Aff C) (least : ℕ) (rnd ctx : Bytes) (items : List Item) : Bool :=
  let m := items.length
  let single := items.all fun i => verify C.toParams S i.pk ctx i.m i.sig
  let s := fun i : Item => beNat (i.sig.drop (C.bytes + 1))
  let c := fun i : Item => challenge C.toParams S (i.sig.take (C.bytes + 1)) i.pk ctx i.m
  if m < least ∨ m = 0 then single
  else if items.all fun i => s i < C.n then
    let u := Exec.Schnorr.hash S 3 []
      (rnd ++ beBytes 8 m ++ items.flatMap fun i => i.pk ++ i.sig ++ beBytes C.bytes (c i)) (16 * m)
    let w := fun i : Fin m => weight S i (beNat (lane 16 i u))
    match batchRun o room (beBytes C.bytes ((∑ i, w i * s items[i]) % C.n)) m
      (List.ofFn fun i => beBytes C.bytes (w i * c items[i] % C.n)).flatten
      (items.map (·.pk)).flatten u (items.map (·.sig.take (C.bytes + 1))).flatten with
    | .ok => true
    | .invalid => false
    | .infinity => single
  else false

private theorem parse_iff {pk ctx m sig : Bytes} {t : Statement} :
    parse C.toParams S pk ctx m sig = some t ↔ (sig.length = 2 * C.bytes + 1 ∧ t.s < C.n) ∧
      t.s = beNat (sig.drop (C.bytes + 1)) ∧
      t.c = challenge C.toParams S (sig.take (C.bytes + 1)) pk ctx m ∧
      Exec.decodeC C.toParams pk = some t.A ∧
      Exec.decodeC C.toParams (sig.take (C.bytes + 1)) = some t.R := by
  obtain ⟨s, c, A, R⟩ := t
  simp only [parse]
  constructor
  · intro h
    split at h
    swap; · cases h
    split at h
    swap; · cases h
    cases h
    simp [*]
  · rintro ⟨h, rfl, rfl, hA, hR⟩
    simp only [h, hA, hR, and_self, ite_true]

private theorem pieces_eq (size m : ℕ) (u : Bytes) :
    Hash.pieces size m u = List.ofFn fun i : Fin m => lane size i u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => simp [Hash.pieces, ih, List.ofFn_succ, lane, Nat.mul_succ, Nat.add_comm]

private theorem exists_parseAll {ctx : Bytes} {items : List Item}
    (h : ∀ i ∈ items, ∃ t, parse C.toParams S i.pk ctx i.m i.sig = some t) :
    ∃ ts, parseAll C.toParams S ctx items = some ts := by
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons i is ih =>
    obtain ⟨⟨t, ht⟩, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨ts, hts⟩ := ih h
    exact ⟨t :: ts, by simp only [parseAll, ht, hts]⟩

/-- STATUS: Given routines that meet their contracts, shifts of `130 (i mod q)`, `q` = 3 or 4 by the curve, and keys
and signatures of the right lengths, the model of the batch verifier by columns, with its fallback to single checks, accepts every
list of valid signatures, and accepts only what the specified batch verifier accepts. -/
theorem verifyByColumns_spec (room : ℕ → ℕ → Aff C)
    (hS : ∀ i, S.shift i = 130 * (i % groupSize C.toParams)) (least : ℕ) (rnd ctx : Bytes)
    {items : List Item} (hl : ∀ i ∈ items, i.pk.length = C.bytes + 1 ∧ i.sig.length = 2 * C.bytes + 1) :
    let accept := verifyByColumns S o room least rnd ctx items
    ((∀ i ∈ items, Valid C S i.pk ctx i.m i.sig) → accept = true) ∧
      (accept = true → verifyBatch C.toParams S rnd ctx items = true) := by
  have hA (i : Fin items.length) : lane (C.bytes + 1) i (items.map (·.pk)).flatten = items[i].pk :=
    (lane_flatten _ (by simpa using fun i hi => (hl i hi).1) (by simp)).trans (by simp)
  have hR (i : Fin items.length) : lane (C.bytes + 1) i (items.map (·.sig.take (C.bytes + 1))).flatten =
      items[i].sig.take (C.bytes + 1) :=
    (lane_flatten _ (fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
      rw [List.length_take, (hl i hi).2]; omega) (by simp)).trans (by simp)
  have hall : (items.all fun i => verify C.toParams S i.pk ctx i.m i.sig) = true ↔
      ∀ i ∈ items, Valid C S i.pk ctx i.m i.sig := by simp only [List.all_eq_true, verify_iff]
  cases h : parseAll C.toParams S ctx items with
  | none =>
    have no (H : ∀ i ∈ items, ∃ t, parse C.toParams S i.pk ctx i.m i.sig = some t) : False := by
      obtain ⟨ts, hts⟩ := exists_parseAll H
      rw [h] at hts; cases hts
    have hv : ¬ ∀ i ∈ items, Valid C S i.pk ctx i.m i.sig := fun H =>
      no fun i hi => (valid_iff_defect.1 (H i hi)).imp fun _ => And.left
    refine ⟨fun H => absurd H hv, fun H => False.elim ?_⟩
    simp only [verifyByColumns] at H
    split_ifs at H with h1 h2
    · exact hv (hall.1 H)
    have hpos : 1 ≤ items.length := by omega
    split at H
    · rename_i hr
      have hd := ((batchRun_spec o room _ hpos _ _ _ _ (by rw [hr]; nofun)).1 hr).1
      refine no fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨a, b⟩ := hd i hi
      rw [hA ⟨i, hi⟩] at a
      rw [hR ⟨i, hi⟩] at b
      obtain ⟨A, a⟩ := Option.isSome_iff_exists.1 a
      obtain ⟨R, b⟩ := Option.isSome_iff_exists.1 b
      exact ⟨⟨_, _, A, R⟩, parse_iff.2 ⟨⟨(hl _ hx).2, of_decide_eq_true (List.all_eq_true.1 h2 _ hx)⟩,
        rfl, rfl, a, b⟩⟩
    · cases H
    · exact hv (hall.1 H)
  | some ts =>
    have hf := parseAll_iff.1 h
    have hm : items.length = ts.length := hf.length_eq
    have hp (i : Fin items.length) := parse_iff.1 (hf.get i.2 (hm ▸ i.2))
    simp only [List.get_eq_getElem] at hp
    have hdata : ((items.zip ts).flatMap fun x => x.1.pk ++ x.1.sig ++ beBytes C.bytes x.2.c) =
        items.flatMap fun i => i.pk ++ i.sig ++
          beBytes C.bytes (challenge C.toParams S (i.sig.take (C.bytes + 1)) i.pk ctx i.m) := by
      clear hp hm hall hA hR hl h
      induction hf with
      | nil => rfl
      | cons h _ ih => simp only [List.zip_cons_cons, List.flatMap_cons, ih, (parse_iff.1 h).2.2.1]
    have one := decided_or_single h (weights C.toParams S rnd items ts) (fast := none) nofun
    simp only [verifyBatch, h, verifyByColumns]
    split_ifs with h1 h2
    · exact one
    swap
    · refine ⟨fun _ => absurd (List.all_eq_true.2 fun x hx => ?_) h2, nofun⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simpa [(hp ⟨i, hi⟩).2.1] using (hp ⟨i, hi⟩).1.2
    have hpos : 1 ≤ items.length := by omega
    generalize hr : batchRun o room _ _ _ _ _ _ = r
    have key (hne : r ≠ .infinity) :
        r = .ok ↔ batchEquation C.toParams (weights C.toParams S rnd items ts) ts = true := by
      subst hr
      rw [batchRun_spec o room _ hpos _ _ _ _ hne, weights, hdata, pieces_eq]
      generalize Exec.Schnorr.hash S 3 [] _ _ = u
      rw [and_iff_right fun i hi => ⟨by rw [hA ⟨i, hi⟩]; simp [(hp ⟨i, hi⟩).2.2.2.1],
        by rw [hR ⟨i, hi⟩]; simp [(hp ⟨i, hi⟩).2.2.2.2]⟩,
        show List.mapIdx _ _ = List.ofFn fun i : Fin ts.length => weight S i (beNat (lane 16 i u)) from
          List.ext_getElem (by simp [hm]) fun i _ _ => by simp,
        batchEquation_iff_sum h, ← sub_eq_zero, sum_range, ← Fin.sum_congr' _ hm, scalar,
        beNat_beBytes ((Nat.mod_lt _ C.n_prime.pos).trans C.n_lt_bytes), ZMod.natCast_mod,
        Nat.cast_sum, sum_smul, ← sum_sub_distrib]
      apply iff_of_eq
      congr 2
      funext i
      obtain ⟨-, e1, e2, e3, e4⟩ := hp i
      rw [termC, hA, hR, lane_flatten _ (by simp) (by simp), ← hS, List.getElem_ofFn, scalar,
        beNat_beBytes ((Nat.mod_lt _ C.n_prime.pos).trans C.n_lt_bytes), ZMod.natCast_mod,
        ← natCast_smul]
      simp only [defect, pointC, decodeC, Fin.getElem_fin, Fin.val_cast, e1, e2, e3, e4, weight,
        Option.bind_some, Nat.cast_mul]
      module
    cases r with
    | ok => exact ⟨fun _ => rfl, fun _ => (key nofun).1 rfl⟩
    | invalid => exact ⟨fun H => absurd ((key nofun).2 (one.2 (one.1 H))) nofun, nofun⟩
    | infinity => exact one

/-- STATUS: Given routines that meet their contracts, shifts of `130 (i mod q)`, `q` = 3 or 4 by the curve, and keys
and signatures of the right lengths, a list with a signature that is not valid passes the model of the batch verifier by columns
for at most a share `2^-127` of the values of the hash for the weights, whatever the memory for tables holds
at each call. The bound is for one batch and a uniform hash value, as from fresh and secret random bytes
(see `NistP.Protocol.SchnorrBatch`). -/
theorem verifyByColumns_sound
    (hS : ∀ i, S.shift i = 130 * (i % groupSize C.toParams)) (least : ℕ) (rnd ctx : Bytes)
    {items : List Item} (hl : ∀ i ∈ items, i.pk.length = C.bytes + 1 ∧ i.sig.length = 2 * C.bytes + 1)
    (hbad : ∃ i ∈ items, ¬ Valid C S i.pk ctx i.m i.sig)
    (room : (Fin items.length → Fin (2 ^ 128)) → ℕ → ℕ → Aff C) :
    share (fun z : Fin items.length → Fin (2 ^ 128) =>
      verifyByColumns (withWeightHash S (List.ofFn fun i => beBytes 16 (z i)).flatten) o (room z) least
        rnd ctx items = true) ≤ 1 / 2 ^ 127 := by
  classical
  refine le_trans ?_ (verifyBatch_sound hbad rnd)
  unfold share
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (by positivity)
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  exact (verifyByColumns_spec (S := withWeightHash S _) o _ hS least rnd ctx hl).2 hz

/-- The shifts of the suite are those that the theorems ask for. -/
example : ∀ i, suite521.shift i = 130 * (i % groupSize params521) := fun _ => rfl

end NistP.Curve.Schnorr
