import NistP.Protocol.BatchDecidesDefs
import NistP.Protocol.Decides

/-!
# Where the routines for batches give up

The sums of `NistP.Protocol.SignTables` give up only for a pair of equal or opposite points, the tables only if a
sum of some of the points of one table with signs vanishes, and the plain Horner's rule only at an exceptional
addition. So `plainRoutines`, and `laneRoutines` over decisive routines, are decisive. Other routines
are not shown decisive here. So only the plain routines are covered in full.
-/
namespace NistP.Vartime
open Finset Api Curve
variable {C : Curve}

open private held jobs_fit Holds list_ok runTurn_ok two_turns turns_fit rowOf_inj rowOf_lt mem_allJobs store_ok
  lanes_do Turn.keep from NistP.Protocol.SignTables

/-! ## Sums -/

theorem x_ne_of {P Q : C.Point} {p q : Aff C} (hP : IsAff P p.1 p.2) (hQ : IsAff Q q.1 q.2) (h1 : P ≠ Q)
    (h2 : P ≠ -Q) : q.1 - p.1 ≠ 0 :=
  sub_ne_zero.2 fun e => ((hP.x_eq_iff hQ).1 e.symm).elim h1 h2

/-- A routine for many inverses that gives up only where an element is zero. -/
def InvertsAll (many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool) : Prop :=
  ∀ {m d}, (∀ i < m, d i ≠ 0) → (many m d).2 = false

theorem sharedInv_all (inv : C.F → C.F) : InvertsAll (sharedInv inv) := by
  intro m d h
  simp only [sharedInv, decide_eq_false_iff_not]
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨i, hi, e⟩ := List.mem_map.1 h0
  exact h i (List.mem_range.1 hi) e

theorem laneInv_all (k : ℕ) (inv : C.F → C.F) : InvertsAll (laneInv k inv) := fun h => laneInv_flag k inv h

theorem chordOps_sums {many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool} (hm : InvertsMany many) (ha : InvertsAll many)
    {m : ℕ} {P Q : ℕ → C.Point} {p q : ℕ → Aff C} (hP : AllAff m P p) (hQ : AllAff m Q q)
    (h : ∀ i < m, P i ≠ Q i ∧ P i ≠ -Q i) :
    ((chordOps many hm).sums m p q).2 = false ∧ ((chordOps many hm).both m p q).2.2 = false :=
  ⟨ha fun i hi => x_ne_of (hP i hi) (hQ i hi) (h i hi).1 (h i hi).2,
    ha fun i hi => x_ne_of (hP i hi) (hQ i hi) (h i hi).1 (h i hi).2⟩

/-! ## Horner's rule -/

theorem two_le_columns : 2 ≤ columns C.toParams := by
  have := C.bits_large
  have h : C.bits ≤ columns C.toParams := le_max_right _ _
  omega

/-- STATUS: On columns that hold finite points, the model of Horner's rule by Jacobian doublings and mixed additions gives
`Z ≠ 0` if none of its additions meets equal or opposite points. -/
theorem plain_horner (inv : C.F → C.F) (h : ∀ x ≠ 0, inv x = x⁻¹) {col : ℕ → C.Point} {st : ℕ → Aff C}
    (hc : AllAff (columns C.toParams) col st) (ho : HornerOrdinary (columns C.toParams) col) :
    ((plainRoutines inv h).horner st).2.2 ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, columns C.toParams = m + 2 := ⟨_, (Nat.sub_add_cancel two_le_columns).symm⟩
  simp only [plainRoutines, hm, Nat.add_sub_cancel] at hc ho ⊢
  let J := jacobianOps (-3) (C.b : C.F)
  have d : J.Decisive ⊤ := jacobianOps_decisive fun P _ e => Curve.eq_zero_of_add_self e
  let acc := fun i => ∑ j ∈ Ioo (i + 1) (m + 2), (2 : ℤ) ^ (j - (i + 1)) • col j
  have ord : Ordinary (fun _ => 1) (fun i => col (i + 1)) acc m := by
    refine ⟨fun i hi => ?_, fun i hi => ho (i + 1) (by omega) (by omega)⟩
    have e : Ioo (i + 1) (m + 2) = insert (i + 2) (Ioo (i + 2) (m + 2)) := by
      ext j; simp only [mem_Ioo, mem_insert]; omega
    show ∑ j ∈ Ioo (i + 1) (m + 2), (2 : ℤ) ^ (j - (i + 1)) • col j =
      (2 : ℤ) ^ 1 • (∑ j ∈ Ioo (i + 2) (m + 2), (2 : ℤ) ^ (j - (i + 2)) • col j + col (i + 2))
    have key : ∀ x ∈ Ioo (i + 2) (m + 2),
        (2 : ℤ) ^ (x - (i + 1)) • col x = (2 : ℤ) ^ 1 • ((2 : ℤ) ^ (x - (i + 2)) • col x) := fun x hx => by
      have := (mem_Ioo.1 hx).1
      rw [smul_smul, ← pow_add]; congr 2; omega
    rw [e, sum_insert (by simp), sum_congr rfl key, ← smul_sum, zsmul_add, add_comm,
      show i + 2 - (i + 1) = 1 by omega]
  have e0 : Ioo (m + 1) (m + 2) = ∅ := by ext j; simp only [mem_Ioo, notMem_empty, iff_false]; omega
  obtain ⟨z, r⟩ := d.runDown ord (fun _ _ => AddSubgroup.mem_top _) (fun i hi => hc (i + 1) (by omega))
    (s := ((st (m + 1)).1, (st (m + 1)).2, 1)) (by
      change IsAff _ (_ / 1 ^ 2) (_ / 1 ^ 3)
      simp only [acc, e0, sum_empty, zero_add, one_pow, div_one]
      exact hc (m + 1) (by omega)) one_ne_zero
  exact d.dbl (AddSubgroup.mem_top _) r z

/-! ## Tables -/

private theorem operands_apart : ∀ size < 9, ∀ l < 4, ∀ j ∈ tableJobs size l,
    (held size l j.s).any (fun a => (held size l j.t).any fun b => decide ((∀ i : Fin 8, (a i = 0 ∨ b i = 0) ∧
      (a i = -1 ∨ a i = 0 ∨ a i = 1) ∧ (b i = -1 ∨ b i = 0 ∨ b i = 1) ∧ (size ≤ i → b i = 0 ∧ a i = 0)) ∧
        ∃ i : Fin 8, b i ≠ 0)) = true := by
  decide +kernel

/-- A sum over eight places that vanish from `k` on is one over the first `k`. -/
private theorem sum_fin_eight {k : ℕ} (hk : k ≤ 8) (v : Fin 8 → ℤ) (hv : ∀ i : Fin 8, k ≤ i → v i = 0)
    (P : ℕ → C.Point) :
    ∑ i : Fin 8, v i • P i = ∑ i ∈ range k, (fun j => if h : j < 8 then v ⟨j, h⟩ else 0) i • P i := by
  have e1 : ∑ i : Fin 8, v i • P i = ∑ i : Fin 8, (fun j => (if h : j < 8 then v ⟨j, h⟩ else 0) • P j) (i : ℕ) :=
    sum_congr rfl fun i _ => by simp only [dite_eq_left i.2, Fin.eta]
  rw [e1, Fin.sum_univ_eq_sum_range (fun j => (if h : j < 8 then v ⟨j, h⟩ else 0) • P j) 8,
    ← sum_range_add_sum_Ico _ hk, add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  have := mem_Ico.1 hi
  rw [dite_eq_left (by omega), hv ⟨i, by omega⟩ (by simpa using this.1), zero_zsmul]

/-- The operands of a job of list `l` are points, and neither is equal or opposite to the other if the tables are
free. -/
private theorem job_operands {q l : ℕ} (hl : l < 4) {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8)
    {P : ℕ → ℕ → C.Point} {mem : ℕ → Aff C} (hh : Holds q sizes P l mem) (hf : ∀ t < 2 * q, Free (sizes t) (P t))
    {k : Job} (hk : k ∈ allJobs q sizes l) : ∃ A B : C.Point, IsAff A (mem k.s).1 (mem k.s).2 ∧ IsAff B (mem k.t).1 (mem k.t).2 ∧
      A ≠ B ∧ A ≠ -B := by
  obtain ⟨t, ht, j, hj, e⟩ := mem_allJobs hk
  have h8 := hs t ht
  have fit := jobs_fit _ (Nat.lt_succ_of_le h8) l hl j hj
  have ap := operands_apart _ (Nat.lt_succ_of_le h8) l hl j hj
  obtain ⟨a, ha, ap⟩ := (Option.any_eq_true _ _).1 ap
  obtain ⟨b, hb, ap⟩ := (Option.any_eq_true _ _).1 ap
  obtain ⟨hab, i₀, hi₀⟩ := of_decide_eq_true ap
  have hA := hh t ht _ fit.1.1 a ha
  have hB := hh t ht _ fit.1.2.1 b hb
  have es : k.s = rowOf q t j.s := by rcases e with rfl | ⟨_, _, rfl⟩ <;> rfl
  have et : k.t = rowOf q t j.t := by rcases e with rfl | ⟨_, _, rfl⟩ <;> rfl
  rw [es, et]
  refine ⟨_, _, hA, hB, fun h0 => ?_, fun h0 => ?_⟩
  · have key := hf t ht (fun x => if h : x < 8 then (a - b) ⟨x, h⟩ else 0) (fun x hx => by
      rw [dite_eq_left (by omega)]
      obtain ⟨h1, h2, h3, -⟩ := hab ⟨x, by omega⟩
      simp only [Pi.sub_apply]
      rcases h1 with h1 | h1 <;> rw [h1] <;> omega) ⟨i₀, by
        by_contra hc; exact hi₀ ((hab i₀).2.2.2 (by omega)).1, by
        rw [dite_eq_left i₀.2]; simp only [Fin.eta, Pi.sub_apply]
        rcases (hab i₀).1 with h1 | h1
        · rw [h1]; simpa using hi₀
        · exact absurd h1 hi₀⟩
    refine key ?_
    rw [← sum_fin_eight h8 _ fun i hi => by simp [(hab i).2.2.2 hi]]
    rw [sum_congr rfl fun i _ => (by rw [Pi.sub_apply, sub_zsmul, sub_eq_add_neg] : (a - b) i • P t i = a i • P t i - b i • P t i),
      sum_sub_distrib]
    exact sub_eq_zero.2 h0
  · have key := hf t ht (fun x => if h : x < 8 then (a + b) ⟨x, h⟩ else 0) (fun x hx => by
      rw [dite_eq_left (by omega)]
      obtain ⟨h1, h2, h3, -⟩ := hab ⟨x, by omega⟩
      simp only [Pi.add_apply]
      rcases h1 with h1 | h1 <;> rw [h1] <;> omega) ⟨i₀, by
        by_contra hc; exact hi₀ ((hab i₀).2.2.2 (by omega)).1, by
        rw [dite_eq_left i₀.2]; simp only [Fin.eta, Pi.add_apply]
        rcases (hab i₀).1 with h1 | h1
        · rw [h1]; simpa using hi₀
        · exact absurd h1 hi₀⟩
    refine key ?_
    rw [← sum_fin_eight h8 _ fun i hi => by simp [(hab i).2.2.2 hi]]
    rw [sum_congr rfl fun i _ => (by rw [Pi.add_apply, add_zsmul] : (a + b) i • P t i = a i • P t i + b i • P t i),
      sum_add_distrib]
    exact (congrArg (· + _) h0).trans (neg_add_cancel _)

private theorem holds_start {q : ℕ} {sizes : ℕ → ℕ} (hs : ∀ t < 2 * q, sizes t ≤ 8) {P : ℕ → ℕ → C.Point}
    {mem : ℕ → Aff C} (h : ∀ t < 2 * q, AllAff (sizes t) (P t) fun i => mem (256 * q + 8 * t + i)) :
    Holds q sizes P 0 (store mem ((List.range (2 * q)).map fun t => (128 * t, mem (256 * q + 8 * t)))) := by
  intro t ht r hr v hv
  have := hs t ht
  refine store_ok (Q := fun p => IsAff _ p.1 p.2) (fun x hx e => ?_) ?_
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hx
    obtain ⟨rfl, rfl⟩ := rowOf_inj (r := 0) (List.mem_range.1 ht') ht (by omega) hr e
    simp only [held, true_and] at hv
    split_ifs at hv with h1 h2
    · cases hv
      simpa [Pi.single_apply] using h t' ht 0 h1
    · omega
  · simp only [held] at hv
    split_ifs at hv with h1 h2
    · exact .inl ⟨_, List.mem_map_of_mem (List.mem_range.2 ht), by simp [h1.1, rowOf]⟩
    · cases hv
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2.1
      have := h t ht i (by omega)
      right
      rw [rowOf, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
        sum_eq_single ⟨i, by omega⟩ (fun b _ hb => by
          beta_reduce
          rw [ite_eq_right fun e => hb (Fin.ext (by simpa using e)), zero_zsmul]) (by simp)]
      simpa using this

/-- Tables made list by list give up only if a table is not free. -/
private theorem makeTables_flag {q : ℕ} {run : Rows C → List Job → Rows C}
    (hrun : ∀ {l sizes} {s : Rows C} {P : ℕ → ℕ → C.Point}, l < 4 → (∀ t < 2 * q, sizes t ≤ 8) →
      Holds q sizes P l s.1 → (∀ t < 2 * q, Free (sizes t) (P t)) → s.2 = false →
      (run s (allJobs q sizes l)).2 = false ∧ DoesJobs (304 * q) (allJobs q sizes l) s.1 (run s (allJobs q sizes l)).1)
    {sizes : ℕ → ℕ} {P : ℕ → ℕ → C.Point} {mem : ℕ → Aff C} (hs : ∀ t < 2 * q, sizes t ≤ 8)
    (h : ∀ t < 2 * q, AllAff (sizes t) (P t) fun i => mem (256 * q + 8 * t + i)) (hf : ∀ t < 2 * q, Free (sizes t) (P t)) :
    (makeTables run q sizes mem).2 = false := by
  have step (l) (hl : l < 4) {s : Rows C} (hh : Holds q sizes P l s.1) (hz : s.2 = false) :
      (run s (allJobs q sizes l)).2 = false ∧ Holds q sizes P (l + 1) (run s (allJobs q sizes l)).1 :=
    have r := hrun hl hs hh hf hz
    ⟨r.1, list_ok hl hs r.2 hh⟩
  have h0 := step 0 (by decide) (s := (_, false)) (holds_start hs h) rfl
  have h1 := step 1 (by decide) h0.2 h0.1
  have h2 := step 2 (by decide) h1.2 h1.1
  exact (step 3 (by decide) h2.2 h2.1).1

/-- STATUS: Given a routine for many inverses that is right and gives up only for a zero, and `2 q` lists of at most eight
points in their rows, the four lists of jobs, each run in two turns of at most `c ≥ 64 q` jobs or in 1, 2, 4 or 8 vector lanes,
set no flag unless a sum of the points of one table with coefficients `-1`, `0` or `1`, not all zero, is the point at infinity. -/
theorem tables_decisive {many : ℕ → (ℕ → C.F) → (ℕ → C.F) × Bool} (hm : InvertsMany many) (ha : InvertsAll many)
    {q c N : ℕ} (hc : 64 * q ≤ c) (hN : N ∣ 8) {sizes : ℕ → ℕ} {P : ℕ → ℕ → C.Point} {mem : ℕ → Aff C}
    (hs : ∀ t < 2 * q, sizes t ≤ 8) (h : ∀ t < 2 * q, AllAff (sizes t) (P t) fun i => mem (256 * q + 8 * t + i))
    (hf : ∀ t < 2 * q, Free (sizes t) (P t)) :
    (makeTables (runList (chordOps many hm) c) q sizes mem).2 = false ∧
      (makeTables (runLanes many N) q sizes mem).2 = false := by
  refine ⟨makeTables_flag (fun {l sizes s P} hl hs hh hf hz => ?_) hs h hf,
    makeTables_flag (fun {l sizes s P} hl hs hh hf hz => ?_) hs h hf⟩
  · set L := allJobs q sizes l
    have turn {L' : List Job} {s' : Rows C} (hsub : ∀ k ∈ L', k ∈ L) (same : ∀ k ∈ L', s'.1 k.s = s.1 k.s ∧
        s'.1 k.t = s.1 k.t) (hz' : s'.2 = false) : (runTurn (chordOps many hm) L' s').2 = false := by
      unfold runTurn
      split
      · exact hz'
      · dsimp only
        rw [hz', Bool.false_or]
        choose A B hA hB h1 h2 using fun k (hk : k ∈ L') => job_operands hl hs hh hf (hsub k hk)
        refine (chordOps_sums hm ha (P := fun i => if hi : i < L'.length then A _ (List.getElem_mem hi) else 0)
          (Q := fun i => if hi : i < L'.length then B _ (List.getElem_mem hi) else 0) (fun i hi => ?_) (fun i hi => ?_)
          fun i hi => ?_).2
        all_goals
          have e : L'.getD i default = L'[i] := by simp [hi]
          simp only [dite_eq_left hi, e]
        · rw [(same _ (List.getElem_mem hi)).1]; exact hA _ _
        · rw [(same _ (List.getElem_mem hi)).2]; exact hB _ _
        · exact ⟨h1 _ _, h2 _ _⟩
    have t1 := turn (L' := L.take c) (fun k hk => List.mem_of_mem_take hk) (fun _ _ => ⟨rfl, rfl⟩) hz
    have r1 := runTurn_ok (chordOps many hm) t1
    have t2 := turn (L' := (L.drop c).take c) (s' := runTurn (chordOps many hm) (L.take c) s)
      (fun k hk => List.mem_of_mem_drop (List.mem_of_mem_take hk)) (fun k hk => ?_) t1
    · have r2 := runTurn_ok (chordOps many hm) t2
      exact ⟨t2, two_turns r1.2 r2.2 (turns_fit hc hl hs) _⟩
    · rcases turns_fit hc hl hs with hL | ⟨-, hd⟩
      · rw [List.drop_eq_nil_of_le hL] at hk; simp at hk
      · have hk' := List.mem_of_mem_drop (List.mem_of_mem_take hk)
        exact ⟨Turn.keep r1.2 fun j hj => (hd j (List.mem_of_mem_take hj) k hk').1,
          Turn.keep r1.2 fun j hj => (hd j (List.mem_of_mem_take hj) k hk').2⟩
  · have hz' : (runLanes many N s (allJobs q sizes l)).2 = false := by
      unfold runLanes
      split
      · exact hz
      · dsimp only
        rw [hz, Bool.false_or]
        refine ha fun i hi => ?_
        have hk : (allJobs q sizes l).getD i default ∈ allJobs q sizes l := by simp [hi]
        obtain ⟨A, B, hA, hB, h1, h2⟩ := job_operands hl hs hh hf hk
        exact x_ne_of hA hB h1 h2
    exact ⟨hz', (lanes_do hm hN hl hs hz').2⟩

/-! ## The routines -/

/-- STATUS: Given an inversion that is right on non-zero elements, the models of the plain routines for batches, on finite
points of the curve and at most eight a table, give up only at equal or opposite points of a sum, at a vanishing sum of some points of one table with coefficients `-1`, `0` or `1`,
not all zero, and at an addition of Horner's rule that meets equal or opposite points. -/
theorem plainRoutines_decisive (inv : C.F → C.F) (h : ∀ x ≠ 0, inv x = x⁻¹) : (plainRoutines inv h).Decisive where
  sums hP hQ hne := (chordOps_sums (fun hz _ hi => sharedInv_exact h hz hi) (sharedInv_all inv) hP hQ hne).1
  tables hs hP hf :=
    (tables_decisive (fun hz _ hi => sharedInv_exact h hz hi) (sharedInv_all inv) le_rfl (dvd_refl 8) hs hP hf).1
  horner hc ho := plain_horner inv h hc ho

/-- STATUS: What `plainRoutines_decisive` says holds for sums and tables in 1, 2, 4 or 8 vector lanes, with Horner's rule from
routines that meet `Routines.Decisive`. -/
theorem laneRoutines_decisive {k : ℕ} (hk : k ≤ 3) (inv : C.F → C.F) (h : ∀ x ≠ 0, inv x = x⁻¹) {o : Routines C}
    (ho : o.Decisive) : (laneRoutines hk inv h o).Decisive where
  sums hP hQ hne := (chordOps_sums (laneInv_exact k h) (laneInv_all k inv) hP hQ hne).1
  tables hs hP hf := (tables_decisive (laneInv_exact k h) (laneInv_all k inv) le_rfl (pow_dvd_pow 2 hk) hs hP hf).2
  horner hc ho' := ho.horner hc ho'

end NistP.Vartime
