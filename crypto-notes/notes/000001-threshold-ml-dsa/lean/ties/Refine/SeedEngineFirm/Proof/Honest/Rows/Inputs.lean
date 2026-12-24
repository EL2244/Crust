import Refine.SeedEngineFirm.Proof.Honest.Rows.Bits
/-! # Rows with inputs, and the rows after the levels -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Finset (range)
open Prove (Rows at')
variable {R T : Type} [CommRing R] {r : Rows R} {e : List R} {i : ℕ}

theorem lin_not (l : List ((ℕ × ℕ) × ℕ)) (h : i ∉ l.map (·.1.1)) : (l.foldl (ent e) r).lin.getD i 0 = r.lin.getD i 0 := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih h.2]; simp [ent, Ne.symm h.1]
theorem right_not (l : List ((ℕ × ℕ) × ℕ)) (h : i ∉ l.map (·.1.2)) : (l.foldl (ent e) r).right.getD i 0 = r.right.getD i 0 := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih h.2]; simp [ent, Ne.symm h.1]
theorem lin_mem (l : List ((ℕ × ℕ) × ℕ)) (n : (l.map (·.1.1)).Nodup) {a} (ha : a ∈ l) (lt : a.1.1 < r.lin.length) :
    (l.foldl (ent e) r).lin.getD a.1.1 0 = r.lin.getD a.1.1 0 - e.getD a.2 0 := by
  induction l generalizing r with
  | nil => cases ha
  | cons b l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.foldl_cons, lin_not _ n1]; simp [ent, lt]
    · rw [List.foldl_cons, ih n2 ha (by simpa [ent] using lt)]
      simp [ent, show b.1.1 ≠ a.1.1 from fun c => n1 (List.mem_map.2 ⟨a, ha, c.symm⟩)]
theorem right_mem (l : List ((ℕ × ℕ) × ℕ)) (n : (l.map (·.1.2)).Nodup) {a} (ha : a ∈ l) (lt : a.1.2 < r.right.length) :
    (l.foldl (ent e) r).right.getD a.1.2 0 = e.getD a.2 0 := by
  induction l generalizing r with
  | nil => cases ha
  | cons b l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.foldl_cons, right_not _ n1]; simp [ent, lt]
    · exact ih n2 ha (by simpa [ent] using lt)
/-- The value of a row. -/
def worth (y : List (R × R) × R) : R := (y.1.map fun p => p.1 * p.2).sum + y.2
/-- Rows whose values enter the products of a last row. -/
theorem nil_last (L : List (List (R × R) × R)) (y : List (R × R) × R) (J : List (ℕ × ℕ)) (n1 : (J.map (·.1)).Nodup) (n2 : (J.map (·.2)).Nodup)
    (hJ : ∀ a ∈ J, a.1 < L.length ∧ a.2 < y.1.length) (h : ∀ i (hi : i < L.length), i ∈ J.map (·.1) ∨ worth L[i] = 0) (φ : ℕ → R)
    (h1 : ∀ a ∈ J, φ a.2 = worth (L.getD a.1 ([], 0))) (h2 : ∀ k < y.1.length, k ∉ J.map (·.2) → φ k = (y.1.getD k 0).2)
    (z : ∑ k ∈ range y.1.length, (y.1.getD k 0).1 * φ k + y.2 = 0) :
    Nil (block (L ++ [y]) (J.map fun a => (a.1, (L.flatMap (·.1)).length + a.2))) [] := by
  obtain ⟨E, -, f1, f2, -⟩ := rows_facts L
  have E' : Ended ((nothing : Rows R).append y) := (rows_facts [y]).1
  have off : (L.foldl Rows.append nothing).left.length = (L.flatMap (·.1)).length := by simp [f2]
  have len : (L.foldl Rows.append nothing).lin.length = L.length := by simp [f1]
  generalize hA : L.foldl Rows.append nothing = A at *
  have eq : (L ++ [y]).foldl Rows.append nothing = cat A (nothing.append y) := by rw [List.foldl_append, hA, ← append_cat, cat_nothing]; rfl
  rw [← off, Nil, block, eq, enter_eq]
  generalize hS : Rows.mk _ _ _ _ _ = S
  have s : S.lin = (cat A (nothing.append y)).lin ∧ S.left = (cat A (nothing.append y)).left ∧ S.right = (cat A (nothing.append y)).right ∧
    S.ends = (cat A (nothing.append y)).ends ∧ S.inputs = J.map fun a => (a.1, A.left.length + a.2) := hS ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩
  have val (i) : S.value i = (cat A (nothing.append y)).value i := by simp only [Rows.value, Rows.start, s]
  have old {i} (hi : i < L.length) : S.value i = worth L[i] := by rw [val, value_left E (len ▸ hi), ← hA, rows_value _ hi, worth]
  change (List.foldl (ent S.inner) S S.inputs.zipIdx).Zero
  obtain ⟨k1, -, k3, k4, -⟩ := ent_keeps (r := S) S.inner S.inputs.zipIdx
  have m1 : S.inputs.zipIdx.map (·.1.1) = J.map (·.1) := by
    refine (List.map_map (f := Prod.fst) (g := Prod.fst)).symm.trans ?_
    rw [List.zipIdx_map_fst, s.2.2.2.2]; simp
  have m2 : S.inputs.zipIdx.map (·.1.2) = (J.map (·.2)).map (A.left.length + ·) := by
    refine (List.map_map (f := Prod.fst) (g := Prod.snd)).symm.trans ?_
    rw [List.zipIdx_map_fst, s.2.2.2.2]; simp
  have at' {a} (ha : a ∈ J) : ∃ n, ((a.1, A.left.length + a.2), n) ∈ S.inputs.zipIdx ∧ S.inner.getD n 0 = S.value a.1 := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
    exact ⟨n, List.mem_zipIdx_iff_getElem?.2 (by simp [s.2.2.2.2, hn]), by simp [Rows.inner, s.2.2.2.2, hn]⟩
  have ll : S.lin.length = L.length + 1 := by simp [s.1, cat, len, append_one]
  intro i hi
  rw [k1, ll] at hi
  rw [Rows.value, Rows.start, Rows.start, k3, k4, s.2.2.2.1, ← Rows.start, ← Rows.start]
  by_cases c : i < L.length
  · rw [Finset.sum_congr rfl fun k hk => by rw [right_not _ (m2 ▸ fun m => by
      obtain ⟨_, -, q⟩ := List.mem_map.1 m
      have := (Finset.mem_Ico.1 hk).2.trans_le ((start_left E (len ▸ c)).trans_le (start_le E (len ▸ c)))
      omega)]]
    have v := Rows.value.eq_1 S i
    rw [Rows.start, Rows.start, s.2.2.2.1, ← Rows.start, ← Rows.start] at v
    by_cases m : i ∈ J.map (·.1)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
      obtain ⟨n, q1, q2⟩ := at' ha
      rw [lin_mem _ (m1 ▸ n1) q1 (by dsimp only; omega), q2, ← add_sub_assoc, ← v, sub_self]
    · rw [lin_not _ (m1 ▸ m), ← v, old c]; exact (h i c).resolve_left m
  obtain rfl : i = A.lin.length + 0 := by omega
  rw [Nat.add_assoc, start_right E (Nat.zero_le _), start_right E (by simp [append_one]), lin_not _ (m1 ▸ fun m => by
    obtain ⟨a, ha, q⟩ := List.mem_map.1 m
    have := hJ a ha; omega), Nat.add_comm _ (Rows.start ..), Nat.add_comm _ (Rows.start ..), ← Finset.sum_Ico_add']
  refine Eq.trans ?_ z
  simp only [append_one, Rows.start, List.getD_cons_zero, List.getD_cons_succ, ← Finset.range_eq_Ico, Nat.zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    congr 1
    · simp [s.2.1, cat, append_one, hk, List.getElem?_append_right]
    by_cases m : k ∈ J.map (·.2)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
      obtain ⟨n, q1, q2⟩ := at' ha
      rw [Nat.add_comm, right_mem _ (m2 ▸ n2.map fun _ _ => Nat.add_left_cancel) q1 (by simp [s.2.2.1, cat, append_one, E.2.1, hk]), q2, h1 a ha, old (hJ a ha).1,
        List.getD_eq_getElem _ _ (hJ a ha).1]
    · rw [right_not _ (by rw [m2]; intro c; obtain ⟨b, hb, q⟩ := List.mem_map.1 c; exact m (by rwa [show k = b by omega])), h2 k hk m]
      simp [s.2.2.1, cat, append_one, E.2.1, hk, List.getElem?_append_right]
  · simp [s.1, cat, append_one]
theorem good_inputs {L L' : List (List (R × R) × R)} {J} (h : List.Forall₂ (fun y z => y.1.length = z.1.length) L L')
    (hJ : ∀ a ∈ J, a.1 < L.length ∧ a.2 < (L.flatMap (·.1)).length) (z : Nil (block (List.zipWith plus L L') J) []) : Good (block L J) (block L' J) [] := by
  have len : (L.flatMap (·.1)).length = (L'.flatMap (·.1)).length := by rw [List.length_flatMap, List.length_flatMap, map_of_rel h fun _ _ c => c]
  have F {L : List (List (R × R) × R)} (hJ : ∀ a ∈ J, a.1 < L.length ∧ a.2 < (L.flatMap (·.1)).length) : Fine (block L J) :=
    ⟨(rows_facts L).1, by simpa [block, (rows_facts L).2.2.1, (rows_facts L).2.2.2.1] using hJ⟩
  exact ⟨⟨F hJ, F (h.length_eq ▸ len ▸ hJ)⟩, ⟨rows_ends h, rfl⟩, nofun, by rw [block, ← rows_add h] at z; exact z⟩

/-! ## The rows after the levels, in closed form -/
variable (C : Field R T) (P : Plan) (t : Test) (x : Mem) (j : ℕ) (rest : ℕ → List R) (cs : List (Check.Parts R)) (o : ℕ → R) (shadow : Bool)
/-- The first entry of a side in a slot, the claims with products that no place opens, and the part of a slot in the tally. -/
def firstIn (f : Check.Parts R → List R) (s : ℕ) : R := cs[s]?.elim 0 fun p => (f p).getD 0 0
def formedIn : List (Check.Parts R × ℕ) := if t.lasts.val = [] then cs.zipIdx.filter (·.1.xw ≠ []) else []
def partIn (s : ℕ) : R := ((t.lasts.val.zipIdx.filter (·.1.slot.val = s)).map fun a => o a.2 * firstIn cs (·.yw) s).sum - cs[s]?.elim 0 (·.z)
/-- The blinds of the sum of the rows, with their slots. -/
def blindsIn (l : List (Option Wire × ℕ)) : List (Wire × ℕ) := l.filterMap fun b => b.1.map (·, b.2)
/-- The rows of inner forms and of Open, the last row, and its inputs. -/
def earlyRows : List (List (R × R) × R) := (formedIn t cs).map (fun p => (p.1.xw.zip p.1.yw, -p.1.z)) ++ t.lasts.val.zipIdx.map fun a =>
  ([], at' C P j a.1.slot.val * firstIn cs (·.xw) a.1.slot.val + (rest (t.levels.val.length + a.2)).getD 0 0)
def lastRow : List (R × R) × R := (t.lasts.val.zipIdx.map (fun a => (at' C P j a.1.slot.val * head C x a.1.blind,
    firstIn cs (·.xw) a.1.slot.val - if shadow then o a.2 else 0)) ++
  (blindsIn t.rows.val.zipIdx).map fun b => (at' C P j b.2 * head C x b.1, partIn t cs o b.2), (rest (t.levels.val.length + t.lasts.val.length)).getD 0 0)
def inputsIn (a : ℕ) (l : List (Wire × ℕ)) : List (ℕ × ℕ) := (l.zipIdx a).filterMap fun b => ((formedIn t cs).findIdx? (·.2 = b.1.2)).map (·, b.2)
theorem tally_eq (r : Rows R) : Prove.tally C P t x j rest cs o shadow r = cat r (block (earlyRows C P t j rest cs ++ [lastRow C P t x j rest cs o shadow])
    ((inputsIn t cs t.lasts.val.length (blindsIn t.rows.val.zipIdx)).map fun a => (a.1, ((earlyRows C P t j rest cs).flatMap (·.1)).length + a.2))) := by
  have three {α : Type} (f g : α → R) (l : List α) (u : Rows R) :
      l.foldl (fun r a => r.product (f a) (g a)) u = { u with left := u.left ++ l.map f, right := u.right ++ l.map g } := by
    induction l generalizing u with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih]; simp [Rows.product]
  have four (l : List (Option Wire × ℕ)) (u : Rows R) (a b : ℕ) (e : u.left.length = b + a) : (l.foldl (init := u) fun u b => b.1.elim u fun a =>
      let u' := u.product (at' C P j b.2 * head C x a) (partIn t cs o b.2)
      ((formedIn t cs).findIdx? (·.2 = b.2)).elim u' fun n => u'.input (r.lin.length + n) u.left.length) = { u with
        left := u.left ++ (blindsIn l).map fun b => at' C P j b.2 * head C x b.1
        right := u.right ++ (blindsIn l).map fun b => partIn t cs o b.2
        inputs := u.inputs ++ (inputsIn t cs a (blindsIn l)).map fun c => (r.lin.length + c.1, b + c.2) } := by
    induction l generalizing u a with
    | nil => simp [blindsIn, inputsIn]
    | cons c l ih =>
      obtain ⟨_ | w, s⟩ := c
      · exact ih u a e
      rw [List.foldl_cons, ih _ (a + 1) (by dsimp only [Option.elim]; cases List.findIdx? _ _ <;> simp [Rows.product, Rows.input, e, Nat.add_assoc])]
      simp only [blindsIn, inputsIn, List.filterMap_cons, Option.map_some, List.zipIdx_cons, Option.elim]
      cases List.findIdx? _ _ <;> simp [Rows.product, Rows.input, e]
  obtain ⟨-, f0, f1, f2, f3⟩ := rows_facts (earlyRows C P t j rest cs)
  have two : (earlyRows C P t j rest cs).foldl Rows.append r = cat r ((earlyRows C P t j rest cs).foldl Rows.append nothing) := by rw [← foldl_cat, cat_nothing]
  have e : Prove.tally C P t x j rest cs o shadow r = ((t.rows.val.zipIdx.foldl (init := t.lasts.val.zipIdx.foldl
      (init := (earlyRows C P t j rest cs).foldl Rows.append r) fun r a => r.product (at' C P j a.1.slot.val * head C x a.1.blind)
        (firstIn cs (·.xw) a.1.slot.val - if shadow then o a.2 else 0)) fun u b => b.1.elim u fun a =>
      let u' := u.product (at' C P j b.2 * head C x a) (partIn t cs o b.2)
      ((formedIn t cs).findIdx? (·.2 = b.2)).elim u' fun n => u'.input (r.lin.length + n) u.left.length).row
        ((rest (t.levels.val.length + t.lasts.val.length)).getD 0 0)) := by rw [earlyRows, List.foldl_append]; rfl
  rw [e, three, two, four _ _ t.lasts.val.length (r.left.length + ((earlyRows C P t j rest cs).flatMap (·.1)).length) (by simp [cat, f2, Nat.add_assoc]), block,
    List.foldl_append, List.foldl_cons, List.foldl_nil, ← cat_nothing (r := List.foldl _ nothing _), append_cat, append_one]
  simp only [cat, f0, f2]
  simp [Rows.row, lastRow, nothing, Function.comp_def, Nat.add_assoc]

end Refine.SeedEngineFirm.Honest.Rows
