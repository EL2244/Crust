import Refine.LargeEngine.Proof.Rows.State
/-! # The rows of forms and of places by values -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

/-- The vector w has this ring and count. -/
def Within (P : Plan) (w : Wire) (ρ : Ring) (count : ℕ) : Prop := w.val < P.nodes.val.length ∧ (nodeAt P w.val).ring = ρ ∧ countAt P w = count
theorem within_of {P : Plan} {w : Wire} {ρ : Ring} {count : ℕ} {s : Shape} (h : Has P w ρ count s) : Within P w ρ count := ⟨h.1, h.2.1, h.2.2.1⟩
/-- The single wires that a place loads, if any. -/
def Loaded {Self : Type} {ty : UScalarTy} (ρ : Ring) (count : ℕ) : Option (Planes Self (UScalar ty)) → Option Grid → Prop
  | none, none => True
  | some y, some k => Holds ρ y k ∧ k.planes = coords ρ ∧ k.count = count
  | _, _ => False
/-- The values that a new wire holds in a slot. -/
def perOf : To → ℕ | .Coordinates p => p.val | .Level => 8 | _ => 1
theorem seat_terms {ρ : Ring} (t : To) (count chunk : ℕ) (x : Grid) (k : Option Grid) (fam : List (Chk ρ)) :
    (seatRows t count chunk x k fam).terms = runs count chunk fam fun a len y =>
      ((List.range (if k.isSome then perOf t else 4 * perOf t)).map fun i =>
        (if k.isSome then .First (word (i % perOf t)) else .Seat (word (i / perOf t)) (if Widens t then some (word (i % perOf t)) else none),
          -y • tensor ρ (spaced x ((i / perOf t * count + a) / perOf t) (len / perOf t) (i % perOf t) (perOf t) len))) ++
        k.toList.map fun z => (.Lane (word 0), y • tensor ρ (z.part a len)) := by
  cases t <;> rfl

variable {Self L T S G U R : Type} {ty : UScalarTy} {ρ : Ring} (C : check.ring.Check Self L T S G U R (UScalar ty)) {I : Sight ρ L T S G U R}
  [K : CheckLaws C ρ I] {val : List (Chk ρ)} {width : ℕ} {x : check.rows.Rows Self L T S G U R (UScalar ty)} {A : Rowed ρ} {s : Source}
include K

theorem held_within {P : Plan} {d : Slice base.Data} {pts : List Vector} (hd : AreData d.val pts) (hs : Stands P pts) {w : Usize} {count : ℕ}
    (h : Within P w ρ count) : check.rows.held C.baseHeldInst d w ⦃ r =>
      Holds ρ r (gridAt pts w.val) ∧ (gridAt pts w.val).planes = coords ρ ∧ (gridAt pts w.val).count = count ⦄ :=
  h.2.2 ▸ held_spec C hd hs w h.1 h.2.1
theorem opposite_spec (a : L) (y : Chk ρ) (ha : I.one a y) (z : L) (hz : I.one z 0) (u : U64) (hu : IsScalar ρ u (-1)) :
    C.add_value z a u ⦃ r => I.one r (-y) ⦄ :=
  spec_mono (Check.add_value_spec C z a _ y u _ hz ha (value_of_scalar K.computes hu)) fun _ h => by simpa using h

theorem form_spec {P : Plan} {d : Slice base.Data} {pts : List Vector} (hd : AreData d.val pts) (hs : Stands P pts)
    (h : IsRows I val width x A s) (f : Form) (family : Slice L) {fam : List (Chk ρ)} (hf : List.Forall₂ I.one family.val fam) (m : R) (hm : I.room m)
    {count : ℕ} (hp : ∀ y ∈ f.products.val, Within P y.1 ρ count ∧ Within P y.2 ρ count ∧ fam.length = upTo count (degreeOf ρ) ∧
      min count (degreeOf ρ) ≤ width ∧ width ≤ degreeOf ρ)
    (hl : ∀ w ∈ f.linear, Within P w ρ count ∧ fam.length = upTo count (degreeOf ρ)) (few : Few (A ++ formRows pts width f fam)) :
    check.rows.Rows.form C x f d family m ⦃ x' m' => IsRows I val width x' (A ++ formRows pts width f fam) s ∧ I.room m' ⦄ := by
  have W := w64 C
  unfold formRows at few ⊢
  rw [← join_assoc, ← join_assoc] at few ⊢
  set F := fun y : Wire × Wire => productRows width (gridAt pts y.1.val) (gridAt pts y.2.val) fam with hF
  have first : check.rows.Rows.form_loop0 C ⟨0#usize, f.products.len⟩ x f.products d family ⦃ x' =>
      IsRows I val width x' (A ++ .all (f.products.val.map F)) s ⦄ := by
    unfold check.rows.Rows.form_loop0
    refine index_loop _ (fun j u => IsRows I val width u (A ++ .all ((f.products.val.take j).map F)) s) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
    · rintro j it it' u hj nx hu
      have lt : j.val < f.products.val.length := hj
      obtain ⟨h1, h2, h3, h4⟩ := hp _ (List.getElem_mem lt)
      have next : A ++ .all ((f.products.val.take (j.val + 1)).map F) = A ++ .all ((f.products.val.take j.val).map F) ++ F f.products.val[j.val] := by
        rw [List.take_succ_eq_append_getElem lt, List.map_append, List.map_singleton, all_snoc, join_assoc]
      have few' : Few (A ++ .all ((f.products.val.take (j.val + 1)).map F)) := by
        have := few.left.left
        rw [← List.take_append_drop (j.val + 1) f.products.val, List.map_append, all_append, ← join_assoc] at this
        exact this.left
      have ix : f.products.index_usize j ⦃ a b => a = f.products.val[j.val].1 ∧ b = f.products.val[j.val].2 ⦄ :=
        spec_mono (alloc.vec.Vec.index_usize_spec _ j lt) fun _ e => e ▸ ⟨rfl, rfl⟩
      simp only [check.rows.Rows.form_loop0.body, nx, bind_tc_ok]
      step with ix as ⟨w, _, hw, _⟩
      subst w
      step with held_within C hd hs h1 as ⟨p, hp1, hp2, hp3⟩
      step with ix as ⟨_, w, _, hw⟩
      subst w
      step with held_within C hd hs h2 as ⟨q, hq1, hq2, hq3⟩
      step with product_spec C family hf hu p q _ _ hp1 hq1 hp2 hq2 (hq3.trans hp3.symm) (hp3 ▸ h3) (hp3 ▸ h4) (next ▸ few') as ⟨u', hu'⟩
      exact ⟨_, rfl, next ▸ hu'⟩
    · rintro it it' u nx hu
      simp only [check.rows.Rows.form_loop0.body, nx, bind_tc_ok]
      exact ⟨_, rfl, by simpa using hu⟩
  unfold check.rows.Rows.form
  step with first as ⟨x1, h1⟩
  cases e : f.linear with
  | none =>
    simp only [e, Option.toList_none, List.map_nil, all_nil, join_empty] at few ⊢
    step with sets_spec family hf h1 f.star few as ⟨x3, h3⟩
    exact ⟨h3, hm⟩
  | some w =>
    simp only [e, Option.toList_some, List.map_singleton, all_cons, all_nil, join_empty] at few ⊢
    obtain ⟨h2, h3⟩ := hl w e
    step with held_within C hd hs h2 as ⟨p, hp1, hp2, hp3⟩
    step with linear_spec C family hf h1 .Out p _ m trivial hp1 hp2 (hp3 ▸ h3) hm as ⟨x2, m1, h2, hm1⟩
    step with sets_spec family hf h2 f.star few as ⟨x3, h3⟩
    exact ⟨h3, hm1⟩

section
variable (t : To) (y : Planes Self (UScalar ty)) (g : Grid) (o : Option (Planes Self (UScalar ty))) (k : Option Grid) (count : Usize)
  (hy : Holds ρ y g) (hp : g.planes = coords ρ) (ho : Loaded ρ count.val o k)
include hy hp ho
section
variable {slots : ℕ} (hg : g.count = (gives t slots ρ count.val).2) (ht : Takes t ρ count.val) (hw : ¬ (t = .Packed ∨ Widens t))
  (hk : k.isSome → t = .Load) (hv : val.length = slots * coords ρ) (pos : 1 ≤ slots ∧ slots ≤ 256)
include hg ht hw hk hv pos
theorem value_spec (h : IsRows I val width x A s) (v a len : Usize) (b : L) (z : Chk ρ) (m : R)
    (lt : v.val < (if t = .Load then 1 else slots) * lanes ρ) (ha : a.val + len.val ≤ count.val) (hl : len.val ≤ degreeOf ρ) (hb : I.one b z)
    (hm : I.room m) : check.rows.Rows.value C x (t, count, v) (y, o) (a, len) b m ⦃ x' m' => IsRows I val width x' (more A
      ((keptParts t g count.val v.val a.val len.val).map (fun p => (.Lane (word p.1), -(z * val.getD v.val 0) • tensor ρ p.2)) ++
        k.toList.map fun u => (.Lane (word v.val), (z * val.getD v.val 0) • tensor ρ (u.part a.val len.val)))) s ∧ I.room m' ⦄ := by
  have W := w64 C
  have inside : v.val < val.length := by
    have : lanes ρ ≤ coords ρ := by cases ρ <;> simp [lanes, coords]
    exact hv ▸ lt.trans_le (Nat.mul_le_mul (by split <;> omega) this)
  set parts := keptParts t g count.val v.val a.val len.val
  have run : ∀ (n : Usize) (w : L), n.val = (if t = .Rows then 4 else 1) → I.one w (-(z * val.getD v.val 0)) →
      check.rows.Rows.value_loop C ⟨0#usize, n⟩ x t count v a len m y w ⦃ x' m' => IsRows I val width x'
        (more A (parts.map fun p => (.Lane (word p.1), -(z * val.getD v.val 0) • tensor ρ p.2))) s ∧ I.room m' ⦄ := fun n w hn hw' => by
    unfold check.rows.Rows.value_loop
    refine index_loop _ (fun j (u : _ × R) => IsRows I val width u.1
      (more A ((parts.take j).map fun p => (.Lane (word p.1), -(z * val.getD v.val 0) • tensor ρ p.2))) s ∧ I.room u.2) _ _ _ _ (by simp)
      ⟨by simpa using h, hm⟩ ?_ ?_
    · rintro j it it' ⟨u, m⟩ hj nx ⟨hu, hm⟩
      simp only [check.rows.Rows.value_loop.body, nx, bind_tc_ok]
      step with kept_spec C t y g count v j a len hy hp hg ht hw lt ha hl (hn ▸ hj) as ⟨lane, p, hlane, q, hq, hp'⟩
      step with add_spec C hu (.Lane lane) w _ p q m hlane hw' hp' hm as ⟨u', m', hu', hm'⟩
      refine ⟨_, rfl, ?_, hm'⟩
      rwa [List.take_add_one, hq, List.map_append, ← more_more, Option.toList_some, List.map_singleton, Build.word_of_val]
    · rintro it it' ⟨u, m⟩ nx ⟨hu, hm⟩
      simp only [check.rows.Rows.value_loop.body, nx, bind_tc_ok]
      refine ⟨_, rfl, ?_, hm⟩
      rwa [List.take_of_length_le (by rw [hn]; cases t <;> simp [parts, keptParts])] at hu
  unfold check.rows.Rows.value
  step as ⟨w0, hw0⟩
  step with (Are.of_forall h.values 0).vec inside as ⟨c, hc⟩
  step with Check.times_spec C b c _ _ hb hc as ⟨e, he⟩
  step with Calls.Base.minus_spec C.baseHeldInst.BaseInst as ⟨u, hu⟩
  step with opposite_spec C e _ he w0 hw0 u hu as ⟨w, hw'⟩
  have four : (if decide (t = .Rows) then ok 4#usize else ok 1#usize : Result Usize) ⦃ n => n.val = if t = .Rows then 4 else 1 ⦄ := by
    by_cases e : t = .Rows <;> simp [e]
  rw [Build.toEq, bind_tc_ok]
  refine spec_bind four fun n hn => ?_
  step with run n w hn hw' as ⟨x1, m1, h1, hm1⟩
  rcases o with _ | o <;> rcases k with _ | k <;> simp only [Loaded] at ho
  · exact (spec_ok _).2 ⟨by simpa using h1, hm1⟩
  · step with (Are.of_forall h1.values 0).vec inside as ⟨c, hc⟩
    step with Check.times_spec C b c _ _ hb hc as ⟨e, he⟩
    step with lanes_spec C o k a len ho.1 ho.2.1 (by omega) hl as ⟨p, hp'⟩
    refine spec_mono (add_spec C h1 (.Lane v) e _ p _ m1 (by simpa [hk rfl, ReadOk] using lt) he hp' hm1) fun ⟨x2, m2⟩ ⟨h2, hm2⟩ => ⟨?_, hm2⟩
    rwa [← more_more, Option.toList_some, List.map_singleton, Build.word_of_val]
theorem values_inner (h : IsRows I val width x A s) (family : Slice L) {fam : List (Chk ρ)} (hf : List.Forall₂ I.one family.val fam)
    (n j a len : Usize) (m : R) (hn : n.val = (if t = .Load then 1 else slots) * lanes ρ) (lt : j.val < fam.length)
    (ha : a.val + len.val ≤ count.val) (hl : len.val ≤ degreeOf ρ) (hm : I.room m) :
    check.rows.Rows.impl.values_loop0_loop0 C ⟨0#usize, n⟩ x count t family m y o j a len ⦃ x' m' =>
      IsRows I val width x' (more A ((List.range n.val).flatMap fun v =>
        (keptParts t g count.val v a.val len.val).map (fun p => (.Lane (word p.1), -(fam.getD j.val 0 * val.getD v 0) • tensor ρ p.2)) ++
          k.toList.map fun u => (.Lane (word v), (fam.getD j.val 0 * val.getD v 0) • tensor ρ (u.part a.val len.val)))) s ∧ I.room m' ⦄ := by
  unfold check.rows.Rows.impl.values_loop0_loop0
  refine index_loop _ (fun v (w : _ × R) => IsRows I val width w.1 (more A ((List.range v).flatMap fun v =>
    (keptParts t g count.val v a.val len.val).map (fun p => (.Lane (word p.1), -(fam.getD j.val 0 * val.getD v 0) • tensor ρ p.2)) ++
      k.toList.map fun u => (.Lane (word v), (fam.getD j.val 0 * val.getD v 0) • tensor ρ (u.part a.val len.val)))) s ∧ I.room w.2)
    _ _ _ _ (by simp) ⟨by simpa using h, hm⟩ ?_ fun it it' ⟨w, m⟩ nx p => ?_
  · rintro v it it' ⟨w, m⟩ hv' nx ⟨hw', hm⟩
    simp only [check.rows.Rows.impl.values_loop0_loop0.body, nx, bind_tc_ok]
    step with (Are.of_forall hf 0).index lt as ⟨b, hb⟩
    step with value_spec C t y g o k count hy hp ho hg ht hw hk hv pos hw' v a len b _ m (hn ▸ hv') ha hl hb hm as ⟨w', m', hw'', hm'⟩
    exact ⟨_, rfl, by rwa [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← more_more], hm'⟩
  · simp only [check.rows.Rows.impl.values_loop0_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, p⟩
theorem values_spec (h : IsRows I val width x A s) (step : Step) (hc : step.count = count) (family : Slice L) {fam : List (Chk ρ)}
    (hf : List.Forall₂ I.one family.val fam) (chunk : Usize) (m : R) (hn : 0 < chunk.val ∧ chunk.val ≤ degreeOf ρ)
    (hl : fam.length = upTo count.val chunk.val) (hm : I.room m) : check.rows.Rows.impl.values C x step t (y, o) family chunk m ⦃ x' m' =>
      IsRows I val width x' (A ++ valueRows (val.getD · 0) slots t count.val chunk.val g k fam) s ∧ I.room m' ⦄ := by
  have W := w64 C
  have F := Are.of_forall hf 0
  have four : lanes ρ ≤ 4 := by cases ρ <;> simp [lanes]
  have run : ∀ n : Usize, n.val = (if t = .Load then 1 else slots) * lanes ρ →
      check.rows.Rows.impl.values_loop0 C ⟨0#usize, family.len⟩ x step t family chunk m y o n ⦃ x' m' =>
        IsRows I val width x' (A ++ valueRows (val.getD · 0) slots t count.val chunk.val g k fam) s ∧ I.room m' ⦄ := fun n hn' => by
    unfold check.rows.Rows.impl.values_loop0
    refine index_loop _ (fun j (u : _ × R) => IsRows I val width u.1
      (more A (valueRows (val.getD · 0) slots t count.val chunk.val g k (fam.take j)).terms) s ∧ I.room u.2) _ _ _ _ (by simp)
      ⟨by simpa [valueRows, runs] using h, hm⟩ ?_ ?_
    · rintro j it it' ⟨u, m⟩ hj nx ⟨hu, hm⟩
      have lt : j.val < fam.length := F.1 ▸ hj
      have : chunk.val * j.val < count.val := (lt_upTo hn.1).1 (hl ▸ lt)
      have : count.val < 2 ^ 64 := by have := @Calls.wide _; scalar_tac
      simp only [check.rows.Rows.impl.values_loop0.body, nx, bind_tc_ok, hc]
      step with mul64 chunk j (by omega) as ⟨a, ha⟩
      step with mul64 chunk j (by omega) as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step with min64 chunk i1 as ⟨len, hlen⟩
      simp only [valueRows, runs_succ _ _ _ lt, ← more_more] at hu ⊢
      rw [← hn', ← ha, show min chunk.val (count.val - a.val) = len.val by omega]
      step with values_inner C t y g o k count hy hp ho hg ht hw hk hv pos hu family hf n j a len m hn' lt (by omega) (by omega) hm as ⟨w, m', hw', hm'⟩
      exact ⟨_, rfl, by rwa [← hn'] at hw', hm'⟩
    · rintro it it' ⟨u, m⟩ nx ⟨hu, hm⟩
      simp only [check.rows.Rows.impl.values_loop0.body, nx, bind_tc_ok]
      refine ⟨_, rfl, ?_, hm⟩
      rwa [show (Slice.len family).val = fam.length from F.1, List.take_length, ← join_more] at hu
  unfold check.rows.Rows.impl.values
  simp only [Build.toEq, bind_tc_ok, decide_eq_true_eq]
  split
  · step as ⟨σ, hσ⟩
    subst σ
    step as ⟨i, hi⟩
    step with mul64 1#usize i (by simp; omega) as ⟨n, hn'⟩
    exact run n (by simp [*])
  · step as ⟨σ, hσ⟩
    subst σ
    have := coords_pos ρ
    step as ⟨w, hw'⟩
    step as ⟨q, hq⟩
    have e : q.val = slots := by
      rw [hq, hw', show x.values.len.val = val.length from h.values.length_eq, hv, Nat.mul_div_cancel _ this]
    step as ⟨σ, hσ⟩
    subst σ
    step as ⟨i, hi⟩
    step with mul64 q i (by have := Nat.mul_le_mul pos.2 four; rw [e, hi]; omega) as ⟨n, hn'⟩
    exact run n (by rw [hn', e, hi, if_neg ‹_›])
end

section
variable (per : Usize) (q : ρ ≠ .Q) (hper : per.val = 1 ∨ per.val = 8) (hg : g.count = (if k.isSome then count.val else 4 * count.val) / per.val)
include q hper hg
theorem seat_spec (h : IsRows I val width x A s) (a len : Usize) (b : L) (z : Chk ρ) (m : R) (ha : a.val + len.val ≤ count.val)
    (hl : len.val ≤ degreeOf ρ) (hb : I.one b z) (hm : I.room m) :
    check.rows.Rows.seat C x (t, count, per) (y, o) (a, len) b m ⦃ x' m' => IsRows I val width x' (more A
      (((List.range (if k.isSome then per.val else 4 * per.val)).map fun i =>
        (if k.isSome then .First (word (i % per.val)) else .Seat (word (i / per.val)) (if Widens t then some (word (i % per.val)) else none),
          -z • tensor ρ (spaced g ((i / per.val * count.val + a.val) / per.val) (len.val / per.val) (i % per.val) per.val len.val))) ++
        k.toList.map fun u => (.Lane (word 0), z • tensor ρ (u.part a.val len.val)))) s ∧ I.room m' ⦄ := by
  have W := w64 C
  have cap := hy.caps.2
  have nz : per.val ≠ 0 := by omega
  have same : o.isSome = k.isSome := by cases o <;> cases k <;> first | rfl | exact ho.elim
  set F := fun i => ((if k.isSome then .First (word (i % per.val)) else
    .Seat (word (i / per.val)) (if Widens t then some (word (i % per.val)) else none) : Read),
      -z • tensor ρ (spaced g ((i / per.val * count.val + a.val) / per.val) (len.val / per.val) (i % per.val) per.val len.val)) with hF
  have run : ∀ (n : Usize) (w : L), n.val = (if k.isSome then per.val else 4 * per.val) → I.one w (-z) →
      check.rows.Rows.seat_loop C ⟨0#usize, n⟩ x t count per a len m y w k.isSome ⦃ x' m' =>
        IsRows I val width x' (more A ((List.range n.val).map F)) s ∧ I.room m' ⦄ := fun n w hn hw => by
    unfold check.rows.Rows.seat_loop
    refine index_loop _ (fun j (u : _ × R) => IsRows I val width u.1 (more A ((List.range j).map F)) s ∧ I.room u.2) _ _ _ _ (by simp)
      ⟨by simpa using h, hm⟩ ?_ fun it it' ⟨u, m⟩ nx p => ?_
    · rintro j it it' ⟨u, m⟩ hj nx ⟨hu, hm⟩
      have most : j.val / per.val + 1 ≤ if k.isSome then 1 else 4 := by
        rcases hper with e | e <;> rw [e] at hn ⊢ <;> split at hn <;> simp only [*, if_true, Bool.false_eq_true, if_false] <;> omega
      have key := Nat.mul_le_mul_right count.val most
      rw [Nat.succ_mul, ite_mul, one_mul] at key
      generalize (if k.isSome then count.val else 4 * count.val) = N at hg key
      simp only [check.rows.Rows.seat_loop.body, nx, bind_tc_ok, seat_eq]
      step as ⟨c, hc⟩
      step as ⟨i, hi⟩
      rw [← hc] at key most
      have small : i.val < per.val ∧ i.val < 8 := by rcases hper with e | e <;> rw [e] at hi ⊢ <;> omega
      step with mul64 c count (by rcases hper with e | e <;> rw [e] at hg <;> omega) as ⟨i1, hi1⟩
      step with add64 i1 a (by rcases hper with e | e <;> rw [e] at hg <;> omega) as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step with Check.group_spec C y g i3 i4 i per len hy hp (by rcases hper with e | e <;> rw [e] at hg hi3 hi4 <;> omega) (by omega) hl
        (by have := Nat.mul_div_le len.val per.val; rw [hi4]; omega) as ⟨p, hp'⟩
      have ok : ReadOk ρ (if k.isSome then .First i else .Seat c (if Widens t then some i else none)) := by
        split
        · exact ⟨q, small.2⟩
        · exact ⟨q, by rwa [if_neg ‹_›] at most, fun e he => by split at he <;> cases he; exact small.2⟩
      step with add_spec C hu _ w _ p _ m ok hw hp' hm as ⟨u', m', hu', hm'⟩
      refine ⟨_, rfl, ?_, hm'⟩
      have : F j.val = (if k.isSome then .First i else .Seat c (if Widens t then some i else none),
          -z • tensor ρ (spaced g i3.val i4.val i.val per.val len.val)) := by
        simp only [hF, ← hc, ← hi, Build.word_of_val, ← hi1, ← hi2, ← hi3, ← hi4]
      rwa [List.range_succ, List.map_append, ← more_more, List.map_singleton, this]
    · simp only [check.rows.Rows.seat_loop.body, nx, bind_tc_ok]
      exact ⟨_, rfl, p⟩
  unfold check.rows.Rows.seat
  simp only [core.option.Option.is_some]
  step as ⟨w0, hw0⟩
  step with Calls.Base.minus_spec C.baseHeldInst.BaseInst as ⟨u, hu⟩
  step with opposite_spec C b _ hb w0 hw0 u hu as ⟨w, hw⟩
  have four : (if k.isSome then ok per else 4#usize * per : Result Usize) ⦃ n => n.val = if k.isSome then per.val else 4 * per.val ⦄ := by
    split
    · simp
    · exact mul64 4#usize per (by simp; omega)
  simp only [same]
  refine spec_bind four fun n hn => ?_
  step with run n w hn hw as ⟨x1, m1, h1, hm1⟩
  rw [hn] at h1
  rcases o with _ | o <;> rcases k with _ | k <;> simp only [Loaded] at ho
  · exact (spec_ok _).2 ⟨by rwa [Option.toList_none, List.map_nil, List.append_nil], hm1⟩
  · step with lanes_spec C o k a len ho.1 ho.2.1 (by omega) hl as ⟨p, hp'⟩
    refine spec_mono (add_spec C h1 (.Lane 0#usize) b _ p _ m1 (by cases ρ <;> simp [ReadOk, lanes]) hb hp' hm1) fun ⟨x2, m2⟩ ⟨h2, hm2⟩ => ⟨?_, hm2⟩
    rwa [← more_more, Option.toList_some, List.map_singleton, Build.word_zero]
theorem seated_loop_spec (h : IsRows I val width x A s) (family : Slice L) {fam : List (Chk ρ)} (hf : List.Forall₂ I.one family.val fam)
    (chunk : Usize) (m : R) (e : per.val = perOf t)
    (hn : 0 < chunk.val ∧ chunk.val ≤ degreeOf ρ) (hl : fam.length = upTo count.val chunk.val) (hm : I.room m) :
    check.rows.Rows.seated_loop C ⟨0#usize, family.len⟩ x count chunk family m t y o per ⦃ x' m' =>
      IsRows I val width x' (A ++ seatRows t count.val chunk.val g k fam) s ∧ I.room m' ⦄ := by
  have W := w64 C
  have F := Are.of_forall hf 0
  unfold check.rows.Rows.seated_loop
  refine index_loop _ (fun j (u : _ × R) => IsRows I val width u.1 (more A (seatRows t count.val chunk.val g k (fam.take j)).terms) s ∧
    I.room u.2) _ _ _ _ (by simp) ⟨by simpa [seatRows, runs] using h, hm⟩ ?_ ?_
  · rintro j it it' ⟨u, m⟩ hj nx ⟨hu, hm⟩
    have lt : j.val < fam.length := F.1 ▸ hj
    have : chunk.val * j.val < count.val := (lt_upTo hn.1).1 (hl ▸ lt)
    have : count.val < 2 ^ 64 := by have := @Calls.wide _; scalar_tac
    simp only [check.rows.Rows.seated_loop.body, nx, bind_tc_ok]
    step with mul64 chunk j (by omega) as ⟨a, ha⟩
    step with mul64 chunk j (by omega) as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with min64 chunk i1 as ⟨len, hlen⟩
    step with F.index lt as ⟨b, hb⟩
    step with seat_spec C t y g o k count hy hp ho per q hper hg hu a len b _ m (by omega) (by omega) hb hm as ⟨u', m', hu', hm'⟩
    refine ⟨_, rfl, ?_, hm'⟩
    rw [more_more, ha, hlen, hi1, hi, e] at hu'
    simpa only [seat_terms, runs_succ _ _ _ lt] using hu'
  · rintro it it' ⟨u, m⟩ nx ⟨hu, hm⟩
    simp only [check.rows.Rows.seated_loop.body, nx, bind_tc_ok]
    refine ⟨_, rfl, ?_, hm⟩
    rwa [show (Slice.len family).val = fam.length from F.1, List.take_length, ← join_more] at hu
end
theorem seated_spec (h : IsRows I val width x A s) {slots : ℕ} (hg : g.count = (gives t slots ρ count.val).2) (ht : Takes t ρ count.val)
    (hw : t = .Packed ∨ Widens t) (hk : k.isSome ↔ t = .Level) (family : Slice L) {fam : List (Chk ρ)} (hf : List.Forall₂ I.one family.val fam)
    (chunk : Usize) (m : R) (hn : 0 < chunk.val ∧ chunk.val ≤ degreeOf ρ) (hl : fam.length = upTo count.val chunk.val) (hm : I.room m) :
    check.rows.Rows.seated C x (t, count, chunk) (y, o) family m ⦃ x' m' =>
      IsRows I val width x' (A ++ seatRows t count.val chunk.val g k fam) s ∧ I.room m' ⦄ := by
  have q : (wider ρ).isSome → ρ ≠ .Q := by rintro e rfl; cases e
  unfold check.rows.Rows.seated
  rcases hw with rfl | ⟨p, rfl⟩ | rfl <;> simp only [gives, Takes, reduceCtorEq, iff_false, iff_true] at hg ht hk <;>
    simp only [Std.uncurry_apply_pair, To.wide, bind_tc_ok]
  · step as ⟨i, hi⟩
    step as ⟨per, hper⟩
    have e : per.val = 1 := by simp [hper, hi]
    exact seated_loop_spec C _ y g o k count hy hp ho per ht (.inl e) (by simp [e, hg, hk]) h family hf chunk m e hn hl hm
  · exact seated_loop_spec C (.Coordinates p) y g o k count hy hp ho p (q ht.1) ht.2.1 (by rw [hg, if_neg hk, max_eq_left (by omega)]) h family hf
      chunk m rfl hn hl hm
  · step as ⟨i, hi⟩
    step as ⟨per, hper⟩
    have e : per.val = 8 := by simp [hper, hi]
    exact seated_loop_spec C _ y g o k count hy hp ho per (q ht.1) (.inr e) (by simp [e, hg, hk]) h family hf chunk m e hn hl hm
end

end Refine.LargeEngine.Sides
