import Refine.LargeEngine.Proof.Rows.Parts
/-! # The rows that a party holds, and the calls that add products, sets and linear terms -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

section
variable {ρ : Ring} (A B D : Rowed ρ)
@[simp] theorem join_groups : (A ++ B).groups = A.groups ++ B.groups := rfl
@[simp] theorem join_sets : (A ++ B).sets = A.sets ++ B.sets := rfl
@[simp] theorem join_terms : (A ++ B).terms = A.terms ++ B.terms := rfl
theorem rowed_ext {A B : Rowed ρ} (a : A.groups = B.groups) (b : A.sets = B.sets) (c : A.terms = B.terms) : A = B := by
  cases A; cases B; simp_all
theorem join_assoc : A ++ B ++ D = A ++ (B ++ D) := rowed_ext (by simp) (by simp) (by simp)
@[simp] theorem join_empty : A ++ {} = A := rowed_ext (by simp) (by simp) (by simp)
@[simp] theorem empty_join : {} ++ A = A := rowed_ext (by simp) (by simp) (by simp)
@[simp] theorem all_nil : Rowed.all ([] : List (Rowed ρ)) = {} := rfl
@[simp] theorem all_cons (l : List (Rowed ρ)) : Rowed.all (A :: l) = A ++ Rowed.all l := rfl
theorem all_append (l m : List (Rowed ρ)) : Rowed.all (l ++ m) = Rowed.all l ++ Rowed.all m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, join_assoc]
theorem all_snoc (l : List (Rowed ρ)) : Rowed.all (l ++ [A]) = Rowed.all l ++ A := by simp [all_append]
/-- The rows with more linear terms. -/
def more (t : List (Read × Ten ρ)) : Rowed ρ := { A with terms := A.terms ++ t }
theorem more_more (t u : List (Read × Ten ρ)) : more (more A t) u = more A (t ++ u) := rowed_ext rfl rfl (List.append_assoc ..)
@[simp] theorem more_nil : more A [] = A := rowed_ext rfl rfl (List.append_nil _)
theorem join_more (t : List (Read × Ten ρ)) : A ++ { terms := t } = more A t := rowed_ext (by simp [more]) (by simp [more]) rfl
/-- The lists of groups and sets fit in memory. -/
def Few : Prop := A.groups.length < 2 ^ 62 ∧ A.sets.length < 2 ^ 62
theorem Few.left {A B : Rowed ρ} (h : Few (A ++ B)) : Few A := by
  simp only [Few, join_groups, join_sets, List.length_append] at h ⊢
  omega
/-- The sum of the linear terms with one way to read. -/
def termSum (t : List (Read × Ten ρ)) (r : Read) : Ten ρ := (t.map fun x => if x.1 = r then x.2 else 0).sum
theorem zip_succ {fam : List (Chk ρ)} {k : ℕ} (h : k < fam.length) :
    (fam.take (k + 1)).zipIdx = (fam.take k).zipIdx ++ [(fam.getD k 0, k)] := by
  rw [List.take_succ_eq_append_getElem h, List.getD_eq_getElem _ _ h, List.zipIdx_append, List.length_take_of_le h.le]
  simp
theorem runs_succ {α : Type} (count chunk : ℕ) {fam : List (Chk ρ)} (f : ℕ → ℕ → Chk ρ → List α) {k : ℕ} (h : k < fam.length) :
    runs count chunk (fam.take (k + 1)) f = runs count chunk (fam.take k) f ++ f (chunk * k) (min chunk (count - chunk * k)) (fam.getD k 0) := by
  simp only [runs, zip_succ h, List.flatMap_append, List.flatMap_singleton]
theorem runs_length {α : Type} (count chunk : ℕ) (fam : List (Chk ρ)) (f : ℕ → ℕ → Chk ρ → α) :
    (runs count chunk fam fun a b y => [f a b y]).length = fam.length := by
  simp [runs]
end

variable {Self L T S G U R : Type} {ty : UScalarTy} {ρ : Ring}
/-- The code holds the rows A, the weights val of coordinates and the stream s. -/
structure IsRows (I : Sight ρ L T S G U R) (val : List (Chk ρ)) (width : ℕ) (x : check.rows.Rows Self L T S G U R (UScalar ty)) (A : Rowed ρ)
    (s : Source) : Prop where
  values : List.Forall₂ I.one x.values.val val
  left : List.Forall₂ I.group x.left.val (A.groups.map (·.1))
  right : List.Forall₂ I.group x.right.val (A.groups.map (·.2.1))
  weights : List.Forall₂ I.one x.weights.val (A.groups.map (·.2.2))
  sets : List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2.1.val = b.2.1 ∧ I.one a.2.2 b.2.2) x.sets.val A.sets
  reads : x.reads.val.Nodup ∧ (∀ r ∈ x.reads.val, ReadOk ρ r) ∧ ∀ t ∈ A.terms, t.1 ∈ x.reads.val
  sums : List.Forall₂ (fun a r => I.sum a (termSum A.terms r)) x.sums.val x.reads.val
  width : x.width.val = width
  coins : From x.coins s

variable (C : check.ring.Check Self L T S G U R (UScalar ty)) {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
  {val : List (Chk ρ)} {width : ℕ} {x : check.rows.Rows Self L T S G U R (UScalar ty)} {A : Rowed ρ} {s : Source}
include K

theorem sum_spec (h : IsRows I val width x A s) (r : Read) (hr : ReadOk ρ r) :
    check.rows.Rows.sum C x r ⦃ k x' => IsRows I val width x' A s ∧ x'.reads.val[k.val]? = some r ⦄ := by
  have W := w64 C
  have small := reads_small h.reads.1 h.reads.2.1
  have := h.sums.length_eq
  unfold check.rows.Rows.sum
  step with place_of_spec x.reads.deref r as ⟨k, hk⟩
  rw [deref_val] at hk
  split
  · have e : k.val = x.reads.val.length := by scalar_tac
    have new : r ∉ x.reads.val := hk.elim (·.2) fun p => by simp [e] at p
    step with push64 x.reads r (by omega) as ⟨v, hv⟩
    step as ⟨t, ht⟩
    step with push64 x.sums t (by omega) as ⟨v1, hv1⟩
    refine ⟨{ h with reads := ⟨?_, ?_, fun t ht => ?_⟩, sums := ?_ }, by simp [hv, e]⟩ <;> simp only [hv, hv1]
    · exact List.nodup_append.2 ⟨h.reads.1, by simp, fun a ha b hb => by rw [List.mem_singleton.1 hb]; rintro rfl; exact new ha⟩
    · exact List.forall_mem_append.2 ⟨h.reads.2.1, by simpa using hr⟩
    · exact List.mem_append_left _ (h.reads.2.2 t ht)
    · refine forall_snoc h.sums ?_
      rwa [termSum, List.sum_eq_zero fun y hy => ?_]
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact if_neg fun (e : z.1 = r) => new (e ▸ h.reads.2.2 z hz)
  · exact (spec_ok _).2 ⟨h, hk.elim (fun p => absurd p.1 (by scalar_tac)) id⟩
omit K in
/-- The sum of a way to read is lent, and comes back with one more term. -/
theorem lend_sum (h : IsRows I val width x A s) {k : Usize} {r : Read} (hk : x.reads.val[k.val]? = some r) :
    x.sums.index_mut_usize k ⦃ a back => I.sum a (termSum A.terms r) ∧
      ∀ b t, I.sum b (termSum A.terms r + t) →
        IsRows I val width ({ x with sums := back b } : check.rows.Rows Self L T S G U R (UScalar ty)) (more A [(r, t)]) s ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hk
  have sums := Are.of_forall h.sums .Out
  have e' : x.reads.val.getD k.val .Out = r := by rw [List.getD_eq_getElem _ _ lt, e]
  refine spec_mono (sums.lend_vec lt) fun ⟨a, back⟩ ⟨ha, hb⟩ => ⟨e' ▸ ha, fun b t p => { h with
    reads := ⟨h.reads.1, h.reads.2.1, List.forall_mem_append.2 ⟨h.reads.2.2, by simpa using List.mem_of_getElem? hk⟩⟩, sums := ?_ }⟩
  have step : ∀ r', termSum (more A [(r, t)]).terms r' = termSum A.terms r' + if r = r' then t else 0 := fun r' => by simp [termSum, more]
  refine Are.forall_getD (d := .Out) ⟨by simp [hb, sums.1], fun i hi => ?_⟩
  have hi' : i < x.sums.val.length := by simpa [hb] using hi
  simp only [hb, step, List.getElem_set]
  split
  · subst i; rwa [e', if_pos rfl]
  · rw [if_neg, add_zero]
    · exact sums.2 i hi'
    · rw [List.getD_eq_getElem _ _ (sums.1 ▸ hi'), ← e]
      exact fun q => ‹¬ _› ((List.Nodup.getElem_inj_iff h.reads.1).1 q)
theorem add_spec (h : IsRows I val width x A s) (r : Read) (a : L) (y : Chk ρ) (p : G) (g : Grid) (m : R) (hr : ReadOk ρ r) (ha : I.one a y)
    (hp : I.group p g) (hm : I.room m) :
    check.rows.Rows.add C x r a p m ⦃ x' m' => IsRows I val width x' (more A [(r, y • tensor ρ g)]) s ∧ I.room m' ⦄ := by
  unfold check.rows.Rows.add
  step with sum_spec C h r hr as ⟨k, x1, h1, hk⟩
  step with lend_sum h1 hk as ⟨t, back, ht, hb⟩
  step with Check.add_group_spec C t a p m _ y g ht ha hp hm as ⟨t1, m1, ht1, hm1⟩
  step with Check.wipe_group_spec C p
  exact ⟨hb _ _ ht1, hm1⟩
theorem family_spec (h : IsRows I val width x A s) (count chunk : Usize) (hc : 0 < chunk.val) (cap : count.val < 2 ^ 62) {fam : List (Chk ρ)}
    {s' : Source} (e : family ρ count.val chunk.val s = some (fam, s')) :
    check.rows.Rows.family C x count chunk ⦃ v x' => List.Forall₂ I.one v.val fam ∧ IsRows I val width x' A s' ⦄ := by
  have W := w64 C
  unfold check.rows.Rows.family check.rows.Rows.family_loop
  step with ceil64 count chunk hc as ⟨i, _⟩
  step with ceil64 count chunk hc as ⟨n, hn⟩
  refine coins_loop _ _ _ (fun old c (y : _ × alloc.vec.Vec L) => List.Forall₂ I.one y.2.val old ∧ IsRows I val width y.1 A c) _ n
    (by simp [hn]) _ e ⟨.nil, h⟩ ?_ ?_
  · rintro j it it' ⟨y, o⟩ old b c₁ c₂ hj nx - hl eb ⟨ho, hy⟩
    have : chunk.val * j.val < count.val := (lt_upTo hc).1 (by simpa using hj)
    have := Nat.le_mul_of_pos_left j.val hc
    have : o.val.length = old.length := ho.length_eq
    simp only [check.rows.Rows.family_loop.body, nx, bind_tc_ok]
    step with Check.draw_one_spec C y.coins c₁ b c₂ hy.coins eb as ⟨t, st, ht, hst⟩
    step with push64 o t (by omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, ho' ▸ forall_snoc ho ht, { hy with coins := hst }⟩
  · rintro it it' ⟨y, o⟩ nx p
    simp only [check.rows.Rows.family_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, p⟩

variable (family : Slice L) {fam : List (Chk ρ)} (hf : List.Forall₂ I.one family.val fam)
include hf
theorem linear_spec (h : IsRows I val width x A s) (r : Read) (y : Planes Self (UScalar ty)) (g : Grid) (m : R) (hr : ReadOk ρ r)
    (hy : Holds ρ y g) (hp : g.planes = coords ρ) (hl : fam.length = upTo g.count (degreeOf ρ)) (hm : I.room m) :
    check.rows.Rows.linear C x r y family m ⦃ x' m' => IsRows I val width x' (A ++ linearRows r g fam) s ∧ I.room m' ⦄ := by
  have W := w64 C
  have F := Are.of_forall hf 0
  have cap := hy.caps.2
  have hc := hy.count
  unfold check.rows.Rows.linear check.rows.Rows.linear_loop
  step with sum_spec C h r hr as ⟨k, x1, h1, hk⟩
  step as ⟨σ, hσ⟩
  subst σ
  step as ⟨n, hn⟩
  refine index_loop _ (fun j (z : _ × R) => IsRows I val width z.1 (more A (linearRows r g (fam.take j)).terms) s ∧
    z.1.reads.val[k.val]? = some r ∧ I.room z.2) _ _ _ _ (by simp) ⟨by simpa [linearRows, runs] using h1, hk, hm⟩ ?_ ?_
  · rintro j it it' ⟨z, m⟩ hj nx ⟨hz, hk, hm⟩
    have lt : j.val < fam.length := F.1 ▸ hj
    have : degreeOf ρ * j.val < g.count := (lt_upTo (degree_pos ρ)).1 (hl ▸ lt)
    simp only [check.rows.Rows.linear_loop.body, nx, bind_tc_ok]
    step with mul64 n j (by rw [hn]; omega) as ⟨i, hi⟩
    rw [hn] at hi
    step as ⟨i1, hi1⟩
    step with min64 n i1 as ⟨len, hlen⟩
    step with mul64 n j (by rw [hn]; omega) as ⟨i2, hi2⟩
    rw [hn] at hi2
    step with lanes_spec C y g i2 len hy hp (by omega) (by omega) as ⟨p, hp'⟩
    step with lend_sum hz hk as ⟨t, back, ht, hb⟩
    step with F.index lt as ⟨a, ha⟩
    step with Check.add_group_spec C t a p m _ _ _ ht ha hp' hm as ⟨t1, m1, ht1, hm1⟩
    step with Check.wipe_group_spec C p
    refine ⟨_, rfl, ?_, hk, hm1⟩
    have := hb _ _ ht1
    rw [more_more, hi2, hlen, hi1, hi, hn, hc] at this
    simpa only [linearRows, runs_succ _ _ _ lt] using this
  · rintro it it' ⟨z, m⟩ nx ⟨hz, _, hm⟩
    simp only [check.rows.Rows.linear_loop.body, nx, bind_tc_ok]
    refine ⟨_, rfl, ?_, hm⟩
    rwa [show (Slice.len family).val = fam.length from F.1, List.take_length, ← join_more] at hz
theorem product_spec (h : IsRows I val width x A s) (y z : Planes Self (UScalar ty)) (g k : Grid) (hy : Holds ρ y g) (hz : Holds ρ z k)
    (hp : g.planes = coords ρ) (hq : k.planes = coords ρ) (hk : k.count = g.count) (hl : fam.length = upTo g.count (degreeOf ρ))
    (hw : min g.count (degreeOf ρ) ≤ width ∧ width ≤ degreeOf ρ) (few : Few (A ++ productRows width g k fam)) :
    check.rows.Rows.product C x y z family ⦃ x' => IsRows I val width x' (A ++ productRows width g k fam) s ⦄ := by
  have W := w64 C
  have F := Are.of_forall hf 0
  have cap := hy.caps.2
  have hc := hy.count
  have most : A.groups.length + fam.length < 2 ^ 62 := by simpa [productRows, runs_length] using few.1
  unfold check.rows.Rows.product check.rows.Rows.product_loop
  step as ⟨σ, hσ⟩
  subst σ
  step as ⟨n, hn⟩
  refine index_loop _ (fun j u => IsRows I val width u (A ++ productRows width g k (fam.take j)) s) _ _ _ _ (by simp)
    (by simpa [productRows, runs] using h) ?_ ?_
  · rintro j it it' u hj nx hu
    have lt : j.val < fam.length := F.1 ▸ hj
    have : degreeOf ρ * j.val < g.count := (lt_upTo (degree_pos ρ)).1 (hl ▸ lt)
    have l1 : u.left.val.length = A.groups.length + j.val := by simpa [productRows, runs_length, lt.le] using hu.left.length_eq
    have l2 : u.right.val.length = A.groups.length + j.val := by simpa [productRows, runs_length, lt.le] using hu.right.length_eq
    have l3 : u.weights.val.length = A.groups.length + j.val := by simpa [productRows, runs_length, lt.le] using hu.weights.length_eq
    have w := hu.width
    simp only [check.rows.Rows.product_loop.body, nx, bind_tc_ok]
    step with mul64 n j (by rw [hn]; omega) as ⟨i, hi⟩
    rw [hn] at hi
    step as ⟨i1, hi1⟩
    step with min64 n i1 as ⟨len, hlen⟩
    step with mul64 n j (by rw [hn]; omega) as ⟨i2, hi2⟩
    rw [hn] at hi2
    step with Check.group_spec C y g i2 len 0#usize 1#usize u.width hy hp (by omega) (by simp) (by omega) (by simp; omega) as ⟨p, hp'⟩
    step with push64 u.left p (by omega) as ⟨v, hv⟩
    step with mul64 n j (by rw [hn]; omega) as ⟨i3, hi3⟩
    rw [hn] at hi3
    step with Check.group_spec C z k i3 len 0#usize 1#usize u.width hz hq (by omega) (by simp) (by omega) (by simp; omega) as ⟨q, hq'⟩
    step with push64 u.right q (by omega) as ⟨v1, hv1⟩
    step with F.index lt as ⟨a, ha⟩
    step with push64 u.weights a (by omega) as ⟨v2, hv2⟩
    rw [hi2, hlen, hi1, hi, hn, hc, w] at hp'
    rw [hi3, hlen, hi1, hi, hn, hc, w] at hq'
    refine ⟨_, rfl, { hu with left := ?_, right := ?_, weights := ?_ }⟩ <;>
      simp only [hv, hv1, hv2, join_groups, productRows, runs_succ _ _ _ lt, ← List.append_assoc, List.map_append (l₂ := [_]), List.map_singleton]
    exacts [forall_snoc hu.left hp', forall_snoc hu.right hq', forall_snoc hu.weights ha]
  · rintro it it' u nx hu
    simp only [check.rows.Rows.product_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, by rwa [show (Slice.len family).val = fam.length from F.1, List.take_length] at hu⟩
omit K in
theorem sets_spec [Fact Words64] (h : IsRows I val width x A s) (o : Option Star)
    (few : Few (A ++ { sets := o.toList.flatMap fun x => fam.zipIdx.map fun y => (x, y.2, y.1) })) :
    check.rows.Rows.form_loop1 ⟨0#usize, family.len⟩ x o family ⦃ x' =>
      IsRows I val width x' (A ++ { sets := o.toList.flatMap fun x => fam.zipIdx.map fun y => (x, y.2, y.1) }) s ⦄ := by
  have F := Are.of_forall hf 0
  unfold check.rows.Rows.form_loop1
  refine index_loop _ (fun j (u : _ × Option Star) => u.2 = o ∧
    IsRows I val width u.1 (A ++ { sets := o.toList.flatMap fun x => (fam.take j).zipIdx.map fun y => (x, y.2, y.1) }) s) _ _ _ _ (by simp)
    ⟨rfl, by cases o <;> simpa using h⟩ ?_ ?_
  · rintro j it it' ⟨u, _⟩ hj nx ⟨rfl, hu⟩
    have lt : j.val < fam.length := F.1 ▸ hj
    simp only [check.rows.Rows.form_loop1.body, nx, bind_tc_ok]
    dsimp only at hu few
    rename Option Star => o
    cases o with
    | none => exact (spec_ok _).2 ⟨_, rfl, rfl, hu⟩
    | some star =>
      have most : A.sets.length + fam.length < 2 ^ 62 := by simpa using few.2
      have l1 : u.sets.val.length = A.sets.length + j.val := by simpa [lt.le] using hu.sets.length_eq
      step with F.index lt as ⟨a, ha⟩
      step with push64 u.sets (star, j, a) (by omega) as ⟨v, hv⟩
      refine ⟨_, rfl, rfl, { hu with sets := ?_ }⟩
      have := forall_snoc (a := (star, j, a)) (b := (star, j.val, fam.getD j.val 0)) hu.sets ⟨rfl, rfl, ha⟩
      rw [hv]
      simpa [zip_succ lt] using this
  · rintro it it' ⟨u, _⟩ nx ⟨_, hu⟩
    simp only [check.rows.Rows.form_loop1.body, nx, bind_tc_ok]
    exact ⟨_, rfl, by rwa [show (Slice.len family).val = fam.length from F.1, List.take_length] at hu⟩

end Refine.LargeEngine.Sides
